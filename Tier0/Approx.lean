import Tier0.SiblingBound
import Tier0.Close

/-!
# Approximate invariance

The group `𝒞` of Def. 5.1 demands that a shuffling preserve the prior *exactly*.  A symmetry that
holds only nearly — two theories with prior weights `0.5001` and `0.4999` — is therefore not in
the group, and Req. 5.4 says nothing about it.  This file replaces the all-or-nothing notion by
a quantitative one.

* `World.priorShift σ` — the total variation distance between `P₀` and `P₀ ∘ σ`.  It is `0`
  exactly for prior-preserving permutations.
* `World.posterior_approx` — **Prop. 5.3 with an error term**: for a permutation that fixes the
  past, the posterior answers to `q` and `σq` differ by at most `2 · priorShift σ / P₀(σx ∩ D)`.
* `Trainer.ApproxParamSymmetry`, `Trainer.approxJointInvariant_of_paramSymmetry` — the lifting
  lemma with errors: if the initial law is `ε₀`-invariant and each step `ε`-equivariant, the
  joint law of answers along a trajectory of `n` steps is `(ε₀ + n ε)`-invariant.
* `sgdTrainer_approxJointInvariant` — minibatch SGD from prior samples, for *any* permutation
  that fixes the past: the error after `n` steps with batch size `m` is at most
  `n · m · priorShift σ`.  The bound is the number of samples seen times the per-sample shift.
* `Trainer.sibling_bound_approx` — the sibling-counting bound with errors: `N` near-siblings
  give `ν_t(E) ≤ 1/N + δ`.
* `sgdTrainerR_theory_bound` — two theories with prior weight `r` for `T₁`: the probability
  that the trained predictor leans towards `T₁` is at most `½ + t · m · |1 − 2r|`.

The error grows linearly with the amount of data seen, and it should: with enough samples a
trainer learns a true asymmetry of the prior, as the posterior itself does.
-/

open scoped Pointwise

namespace Tier0

open FinDist

namespace FinDist

variable {α : Type*}

/-- If one draw is `ε`-close to its push-forward under `f`, then `n` independent draws are
`n · ε`-close to theirs. -/
theorem iid_map_close {ρ : FinDist α} (hρ : ρ.IsProb) {f : α → α} {ε : ℚ} (hε : 0 ≤ ε)
    (h : Close (ρ.map f) ρ ε) (n : ℕ) :
    Close ((iid ρ n).map (List.map f)) (iid ρ n) (n * ε) := by
  have hprob : ∀ n, (iid ρ n).IsProb := by
    intro n
    induction n with
    | zero => exact isProb_pure _
    | succ n ih => exact hρ.bind fun _ _ => ih.map _
  induction n with
  | zero =>
    have e0 : (iid ρ 0).map (List.map f) = iid ρ 0 := rfl
    rw [e0]
    exact (Close.refl _).mono (by simp)
  | succ n ih =>
    have e1 : (iid ρ (n + 1)).map (List.map f) =
        ρ.bind fun a => ((iid ρ n).map (List.map f)).map fun l => f a :: l := by
      simp only [iid, map_bind, map_map]; rfl
    have e2 : (ρ.map f).bind (fun b => (iid ρ n).map fun l => b :: l) =
        ρ.bind fun a => (iid ρ n).map fun l => f a :: l := by
      rw [bind_map]
    have s1 : Close (ρ.bind fun a => ((iid ρ n).map (List.map f)).map fun l => f a :: l)
        (ρ.bind fun a => (iid ρ n).map fun l => f a :: l) (n * ε) :=
      Close.bind_right hρ.isSubProb (mul_nonneg (Nat.cast_nonneg n) hε) fun a => ih.map _
    have s2 : Close ((ρ.map f).bind fun b => (iid ρ n).map fun l => b :: l)
        (ρ.bind fun b => (iid ρ n).map fun l => b :: l) ε :=
      h.bind_left fun b => ((hprob n).map _).isSubProb
    rw [e1]
    rw [e2] at s2
    have := s1.trans s2
    refine this.mono ?_
    push_cast
    linarith

theorem IsSubProb.bind {β : Type*} {d : FinDist α} (hd : d.IsSubProb) {k : α → FinDist β}
    (hk : ∀ a, (k a).IsSubProb) : (d.bind k).IsSubProb := by
  refine ⟨fun r hr => ?_, ?_⟩
  · simp only [FinDist.bind, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨p, hp, r', hr', rfl⟩ := hr
    exact mul_nonneg (hd.1 p hp) ((hk p.2).1 r' hr')
  · rw [← expect_const_one, expect_bind]
    have ht : IsTest fun a => (k a).expect fun _ => 1 := fun a => by
      show 0 ≤ (k a).expect (fun _ => 1) ∧ (k a).expect (fun _ => 1) ≤ 1
      rw [expect_const_one]
      exact ⟨by
        have := expect_nonneg (hk a).1 (g := fun _ => (1 : ℚ)) fun _ => zero_le_one
        rwa [expect_const_one] at this, (hk a).2⟩
    exact (hd.expect_mem ht).2

end FinDist

/-! ## How far a permutation is from preserving the prior -/

/-- A sum of products with a `[0, 1]`-valued factor, where the other factors sum to zero, is at
most half the `ℓ¹` norm of the other factor. -/
theorem abs_sum_mul_le {ι : Type*} [Fintype ι] (c g : ι → ℚ) (hc : ∑ i, c i = 0)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) : |∑ i, c i * g i| ≤ (∑ i, |c i|) / 2 := by
  have hup : ∑ i, c i * g i ≤ ∑ i, (|c i| + c i) / 2 := Finset.sum_le_sum fun i _ => by
    rcases le_total 0 (c i) with h | h
    · rw [abs_of_nonneg h]; nlinarith [hg i]
    · rw [abs_of_nonpos h]; nlinarith [hg i]
  have hlo : -(∑ i, c i * g i) ≤ ∑ i, (|c i| - c i) / 2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rcases le_total 0 (c i) with h | h
      · rw [abs_of_nonneg h]; nlinarith [hg i]
      · rw [abs_of_nonpos h]; nlinarith [hg i]
  have e1 : ∑ i, (|c i| + c i) / 2 = (∑ i, |c i|) / 2 := by
    rw [← Finset.sum_div, Finset.sum_add_distrib, hc, add_zero]
  have e2 : ∑ i, (|c i| - c i) / 2 = (∑ i, |c i|) / 2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, hc, sub_zero]
  rw [abs_le]
  constructor <;> linarith

section World

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- **The prior shift of a permutation:** the total variation distance between `P₀` and
`P₀ ∘ σ`. -/
def World.priorShift (σ : Equiv.Perm Ω) : ℚ :=
  (∑ ω, |𝔚.prior.mass (σ ω) - 𝔚.prior.mass ω|) / 2

omit [DecidableEq Ω] in
theorem World.priorShift_nonneg (σ : Equiv.Perm Ω) : 0 ≤ 𝔚.priorShift σ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-- The prior shift vanishes exactly for the prior-preserving permutations. -/
theorem World.priorShift_eq_zero_iff (σ : Equiv.Perm Ω) :
    𝔚.priorShift σ = 0 ↔ 𝔚.PreservesPrior σ := by
  rw [𝔚.preservesPrior_iff_mass, World.priorShift, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp [sub_eq_zero]

omit [DecidableEq Ω] in
theorem World.sum_mass_shift (σ : Equiv.Perm Ω) :
    ∑ ω, (𝔚.prior.mass (σ ω) - 𝔚.prior.mass ω) = 0 := by
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ 𝔚.prior.mass, sub_self]

/-- The probability of an event changes by at most the prior shift. -/
theorem World.prob_smul_sub_le (σ : Equiv.Perm Ω) (E : Finset Ω) :
    |𝔚.prior.prob (σ • E) - 𝔚.prior.prob E| ≤ 𝔚.priorShift σ := by
  have e : 𝔚.prior.prob (σ • E) - 𝔚.prior.prob E =
      ∑ ω, (𝔚.prior.mass (σ ω) - 𝔚.prior.mass ω) * (if ω ∈ E then 1 else 0) := by
    rw [World.prob_smul_eq_sum, FinPrior.prob, ← Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e]
  exact abs_sum_mul_le _ _ (𝔚.sum_mass_shift σ) fun ω => by
    by_cases h : ω ∈ E <;> simp [h]

omit [DecidableEq Ω] in
theorem World.fixesPast_mem {σ : Equiv.Perm Ω} (hσ : 𝔚.FixesPast σ) {D : Finset Ω}
    (hD : 𝔚.PastDetermined D) (ω : Ω) : σ ω ∈ D ↔ ω ∈ D := hD _ _ (hσ ω)

/-- A permutation that fixes the past fixes every past-determined event. -/
theorem World.smul_eq_of_fixesPast {σ : Equiv.Perm Ω} (hσ : 𝔚.FixesPast σ) {D : Finset Ω}
    (hD : 𝔚.PastDetermined D) : σ • D = D := by
  ext ω
  rw [← Finset.inv_smul_mem_iff]
  have := 𝔚.fixesPast_mem hσ hD ((σ⁻¹ : Equiv.Perm Ω) ω)
  simpa using this.symm

/-- The law of a prior sample moves by at most the prior shift under `σ⁻¹`. -/
theorem priorSampler_map_close {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)
    (σ : Equiv.Perm Ω) :
    Close ((priorSampler 𝔚 worlds).map (σ⁻¹ : Equiv.Perm Ω)) (priorSampler 𝔚 worlds)
      (𝔚.priorShift σ) := by
  intro g hg
  rw [expect_map', priorSampler_expect 𝔚 hnd hall, priorSampler_expect 𝔚 hnd hall]
  have e : ∑ ω, 𝔚.prior.mass ω * (g ∘ (σ⁻¹ : Equiv.Perm Ω)) ω =
      ∑ ω, 𝔚.prior.mass (σ ω) * g ω := by
    rw [← Equiv.sum_comp σ]
    simp
  rw [e, ← Finset.sum_sub_distrib]
  have e' : ∑ ω, (𝔚.prior.mass (σ ω) * g ω - 𝔚.prior.mass ω * g ω) =
      ∑ ω, (𝔚.prior.mass (σ ω) - 𝔚.prior.mass ω) * g ω :=
    Finset.sum_congr rfl fun ω _ => by ring
  rw [e']
  exact abs_sum_mul_le _ _ (𝔚.sum_mass_shift σ) hg

/-! ## Prop. 5.3 with an error term -/

theorem ratio_shift {a b a' b' ε : ℚ} (ha : 0 ≤ a) (hab : a ≤ b) (ha' : 0 ≤ a')
    (hab' : a' ≤ b') (h1 : |a' - a| ≤ ε) (h2 : |b' - b| ≤ ε) :
    |a' / b' - a / b| * b' ≤ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have hb' : 0 ≤ b' := ha'.trans hab'
  rcases eq_or_lt_of_le hb' with hb0 | hbpos
  · rw [← hb0]; simp; linarith
  · have hr0 : 0 ≤ a / b := div_nonneg ha (ha.trans hab)
    have hr1 : a / b ≤ 1 := by
      rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
      · rw [← hb]; simp
      · exact (div_le_one hb).mpr hab
    have hrb : a / b * b = a := by
      rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
      · have : a = 0 := le_antisymm (hb ▸ hab) ha
        rw [← hb, this]; simp
      · exact div_mul_cancel₀ a hb.ne'
    have e : (a' / b' - a / b) * b' = (a' - a) + a / b * (b - b') := by
      have : a' / b' * b' = a' := div_mul_cancel₀ a' hbpos.ne'
      linear_combination this - hrb
    rw [← abs_of_pos hbpos, ← abs_mul, abs_of_pos hbpos, e]
    calc |(a' - a) + a / b * (b - b')| ≤ |a' - a| + |a / b * (b - b')| := abs_add_le _ _
      _ = |a' - a| + a / b * |b - b'| := by rw [abs_mul, abs_of_nonneg hr0]
      _ ≤ ε + 1 * ε := by
          have h2' : |b - b'| ≤ ε := by rwa [abs_sub_comm]
          have := mul_le_mul hr1 h2' (abs_nonneg _) zero_le_one
          linarith
      _ = 2 * ε := by ring

/-- **Prop. 5.3 with an error term.**  For a permutation `σ` that fixes the past, the posterior
answers to a query `q = (x, y)` and to its image `σq` differ by at most
`2 · priorShift σ / P₀(σx ∩ D)`. -/
theorem World.posterior_approx {D : Finset Ω} (hD : 𝔚.PastDetermined D) {σ : Equiv.Perm Ω}
    (hσ : 𝔚.FixesPast σ) (𝔔 : QueryFamily Ω) (q : Query Ω) (hq : q ∈ 𝔔.queries)
    (hσq : σ • q ∈ 𝔔.queries) :
    |𝔚.posterior D 𝔔 ⟨σ • q, hσq⟩ - 𝔚.posterior D 𝔔 ⟨q, hq⟩| *
        𝔚.prior.prob ((σ • q).1 ∩ D) ≤ 2 * 𝔚.priorShift σ := by
  have hD' : σ • D = D := 𝔚.smul_eq_of_fixesPast hσ hD
  have e1 : (σ • q).2 ∩ (σ • q).1 ∩ D = σ • (q.2 ∩ q.1 ∩ D) := by
    rw [Finset.smul_finset_inter, Finset.smul_finset_inter, hD']; rfl
  have e2 : (σ • q).1 ∩ D = σ • (q.1 ∩ D) := by
    rw [Finset.smul_finset_inter, hD']; rfl
  have hsub : q.2 ∩ q.1 ∩ D ⊆ q.1 ∩ D :=
    Finset.inter_subset_inter_right Finset.inter_subset_right
  show |𝔚.prior.prob ((σ • q).2 ∩ (σ • q).1 ∩ D) / 𝔚.prior.prob ((σ • q).1 ∩ D) -
      𝔚.prior.prob (q.2 ∩ q.1 ∩ D) / 𝔚.prior.prob (q.1 ∩ D)| *
      𝔚.prior.prob ((σ • q).1 ∩ D) ≤ _
  rw [e1, e2]
  exact ratio_shift (𝔚.prior.prob_nonneg _) (𝔚.prior.prob_mono hsub) (𝔚.prior.prob_nonneg _)
    (𝔚.prior.prob_mono (Finset.smul_finset_subset_smul_finset hsub))
    (𝔚.prob_smul_sub_le σ _) (𝔚.prob_smul_sub_le σ _)

end World

/-! ## Approximate symmetries of training processes -/

namespace Trainer

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ : Type*} (T : Trainer 𝔔 Θ)

/-- An approximate symmetry on parameter level: the initial law is `ε₀`-invariant under `act`
and every step is `ε`-equivariant. -/
structure ApproxParamSymmetry (act : Θ → Θ) (ε₀ ε : ℚ) : Prop where
  init_act : Close (T.init.map act) T.init ε₀
  step_act : ∀ θ, Close ((T.step θ).map act) (T.step (act θ)) ε

theorem IsStochastic.extend_isSubProb {T : Trainer 𝔔 Θ} (hT : T.IsStochastic) (l : List Θ) :
    (T.extend l).IsSubProb := by
  cases l with
  | nil => exact isSubProb_nil
  | cons θ r => exact ((hT.step θ).map _).isSubProb

theorem IsStochastic.paramTraj_isSubProb {T : Trainer 𝔔 Θ} (hT : T.IsStochastic) (n : ℕ) :
    (T.paramTraj n).IsSubProb := by
  induction n with
  | zero => exact (hT.init.map _).isSubProb
  | succ n ih => exact ih.bind fun l => hT.extend_isSubProb l

/-- **Induction lemma with errors.**  The law of the parameter trajectory after `n` steps is
`(ε₀ + n ε)`-invariant. -/
theorem ApproxParamSymmetry.paramTraj {T : Trainer 𝔔 Θ} (hT : T.IsStochastic) {act : Θ → Θ}
    {ε₀ ε : ℚ} (h : T.ApproxParamSymmetry act ε₀ ε) (hε : 0 ≤ ε) (n : ℕ) :
    Close ((T.paramTraj n).map (List.map act)) (T.paramTraj n) (ε₀ + n * ε) := by
  have hext : ∀ l : List Θ, Close ((T.extend l).map (List.map act)) (T.extend (l.map act)) ε := by
    intro l
    cases l with
    | nil => exact (Close.refl _).mono hε
    | cons θ r =>
      have e : ((T.extend (θ :: r)).map (List.map act)) =
          ((T.step θ).map act).map fun θ' => θ' :: act θ :: r.map act := by
        simp only [extend, FinDist.map_map]; rfl
      rw [e]
      exact (h.step_act θ).map _
  induction n with
  | zero =>
    have e : (T.paramTraj 0).map (List.map act) = (T.init.map act).map fun θ => [θ] := by
      simp only [Trainer.paramTraj, FinDist.map_map]; rfl
    rw [e]
    exact (h.init_act.map fun θ => [θ]).mono (by simp)
  | succ n ih =>
    have e : (T.paramTraj (n + 1)).map (List.map act) =
        (T.paramTraj n).bind fun l => (T.extend l).map (List.map act) := by
      simp only [Trainer.paramTraj, FinDist.map_bind]
    have e' : ((T.paramTraj n).map (List.map act)).bind T.extend =
        (T.paramTraj n).bind fun l => T.extend (l.map act) := by
      rw [FinDist.bind_map]
    have s1 : Close ((T.paramTraj n).bind fun l => (T.extend l).map (List.map act))
        ((T.paramTraj n).bind fun l => T.extend (l.map act)) ε :=
      Close.bind_right (hT.paramTraj_isSubProb n) hε hext
    have s2 : Close (((T.paramTraj n).map (List.map act)).bind T.extend)
        ((T.paramTraj n).bind T.extend) (ε₀ + n * ε) :=
      ih.bind_left fun l => hT.extend_isSubProb l
    rw [e]
    rw [e'] at s2
    refine (s1.trans s2).mono ?_
    push_cast
    linarith

/-- **Approximate form of Req. 5.4 (b)** for a single permutation `σ`: along a trajectory of `n`
steps, the joint law of the answers to a list of queries and to its `σ`-image differ by at most
`δ n` in total variation. -/
def ApproxJointInvariant (σ : Equiv.Perm Ω) (δ : ℕ → ℚ) : Prop :=
  ∀ (qs qs' : List {q // q ∈ 𝔔.queries}), qs'.map Subtype.val = qs.map (fun q => σ • q.1) →
    ∀ n : ℕ, Close ((T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q))
      ((T.trajLaw n).map (List.map fun Q => qs.map fun q => Q q)) (δ n)

/-- **Lifting lemma with errors.** -/
theorem approxJointInvariant_of_paramSymmetry {T : Trainer 𝔔 Θ} (hT : T.IsStochastic)
    {σ : Equiv.Perm Ω} {act : Θ → Θ} {ε₀ ε : ℚ} (h : T.ApproxParamSymmetry act ε₀ ε)
    (hε : 0 ≤ ε)
    (hread : ∀ θ (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries),
      T.readout (act θ) ⟨q, hq⟩ = T.readout θ ⟨σ • q, hσq⟩) :
    T.ApproxJointInvariant σ fun n => ε₀ + n * ε := by
  intro qs qs' hqs n
  have key : ∀ θ, (qs'.map fun q => T.readout θ q) = qs.map fun q => T.readout (act θ) q :=
    fun θ => List.map_eq_map_of_rel (fun a b hab => by
      have h2 : a = ⟨σ • b.1, hab ▸ a.2⟩ := Subtype.ext hab
      rw [h2]
      exact (hread θ b.1 b.2 _).symm) hqs
  have e : (T.trajLaw n).map (List.map fun Q => qs'.map fun q => Q q) =
      ((T.paramTraj n).map (List.map act)).map
        (List.map fun θ => qs.map fun q => T.readout θ q) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map]
    exact List.map_congr_left fun θ _ => key θ
  have e' : (T.trajLaw n).map (List.map fun Q => qs.map fun q => Q q) =
      (T.paramTraj n).map (List.map fun θ => qs.map fun q => T.readout θ q) := by
    simp only [trajLaw, FinDist.map_map]
    congr 1; funext l
    simp only [Function.comp, List.map_map]
    rfl
  rw [e, e']
  exact (h.paramTraj hT hε n).map _

/-- The identity is an exact symmetry. -/
theorem approxJointInvariant_one : T.ApproxJointInvariant 1 fun _ => 0 := by
  intro qs qs' hqs n
  have : qs'.map id = qs.map id :=
    List.map_eq_map_of_rel (fun a b hab => Subtype.ext (by simpa using hab)) hqs
  simp only [List.map_id] at this
  rw [this]
  exact Close.refl _

/-- At a single step, the answers to a list of queries and to its `σ`-image have laws within
`δ t`. -/
theorem ApproxJointInvariant.answers_close {T : Trainer 𝔔 Θ} {σ : Equiv.Perm Ω} {δ : ℕ → ℚ}
    (h : T.ApproxJointInvariant σ δ) (qs qs' : List {q // q ∈ 𝔔.queries})
    (hqs : qs'.map Subtype.val = qs.map fun q => σ • q.1) (t : ℕ) :
    Close ((T.law t).map fun Q => qs'.map fun q => Q q)
      ((T.law t).map fun Q => qs.map fun q => Q q) (δ t) := by
  have h0 := (h qs qs' hqs t).map List.head?
  have e : ∀ F : Predictor 𝔔 → List ℚ, ((T.trajLaw t).map (List.map F)).map List.head? =
      ((T.trajLaw t).map List.head?).map (Option.map F) := by
    intro F
    simp only [FinDist.map_map]
    congr 1; funext l; simp [List.head?_map]
  have e' : ∀ F : Predictor 𝔔 → List ℚ, ((T.law t).map some).map (Option.map F) =
      ((T.law t).map F).map some := by
    intro F
    rw [FinDist.map_map, FinDist.map_map]; rfl
  rw [e, e] at h0
  have a1 := Close.of_eqv ((T.trajLaw_head t).map (Option.map fun Q => qs'.map fun q => Q q))
  have a2 := Close.of_eqv ((T.trajLaw_head t).map (Option.map fun Q => qs.map fun q => Q q))
  have h1 := (a1.symm.trans h0).trans a2
  rw [e', e'] at h1
  exact (Close.of_map_some h1).mono (by linarith)

/-- A lower bound on a sum from a lower bound on each term. -/
theorem length_mul_le_sum {β : Type*} (l : List β) (f : β → ℚ) (c : ℚ)
    (h : ∀ x ∈ l, c ≤ f x) : (l.length : ℚ) * c ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    push_cast
    linarith

/-- **Sibling-counting bound with errors.**  If the `N` sibling events are pairwise disjoint and
each sibling query list is the image of `qs` under a permutation whose approximate invariance
error at step `t` is at most `δ`, then `N · ν_t(E) ≤ 1 + N · δ`. -/
theorem sibling_bound_approx (hT : T.IsStochastic) (t : ℕ) (P : Predictor 𝔔 → Prop)
    (hP : ∀ p ∈ (T.law t).outcomes, P p.2) (qs : List {q // q ∈ 𝔔.queries}) (B : Set (List ℚ))
    (sib : List (List {q // q ∈ 𝔔.queries})) (δ : ℚ)
    (hsib : ∀ qs' ∈ sib, ∃ (σ : Equiv.Perm Ω) (δ' : ℕ → ℚ), T.ApproxJointInvariant σ δ' ∧
      δ' t ≤ δ ∧ qs'.map Subtype.val = qs.map fun q => σ • q.1)
    (hdisj : sib.Pairwise fun a b => ∀ Q : Predictor 𝔔, P Q →
      ¬ ((a.map fun q => Q q) ∈ B ∧ (b.map fun q => Q q) ∈ B)) :
    (sib.length : ℚ) * T.probAt t {Q | (qs.map fun q => Q q) ∈ B} ≤ 1 + sib.length * δ := by
  classical
  let ind : List {q // q ∈ 𝔔.queries} → Predictor 𝔔 → Bool :=
    fun qs' Q => decide ((qs'.map fun q => Q q) ∈ B)
  have hp : T.probAt t {Q | (qs.map fun q => Q q) ∈ B} = (T.law t).probB (ind qs) := by
    unfold probAt; congr 1
  have hge : ∀ qs' ∈ sib, (T.law t).probB (ind qs) - δ ≤ (T.law t).probB (ind qs') := by
    intro qs' hqs'
    obtain ⟨σ, δ', hinv, hδ, hmap⟩ := hsib qs' hqs'
    have := (hinv.answers_close qs qs' hmap t).probB (fun l => decide (l ∈ B))
    rw [probB_map, probB_map] at this
    have h2 := (abs_le.mp this).1
    have : (T.law t).probB ((fun l => decide (l ∈ B)) ∘ fun Q => qs'.map fun q => Q q) =
        (T.law t).probB (ind qs') := rfl
    have h3 : (T.law t).probB ((fun l => decide (l ∈ B)) ∘ fun Q => qs.map fun q => Q q) =
        (T.law t).probB (ind qs) := rfl
    linarith
  have hsum := length_mul_le_sum sib (fun qs' => (T.law t).probB (ind qs')) _ hge
  have hle : (sib.map fun qs' => (T.law t).probB (ind qs')).sum ≤ 1 := by
    have h1 : (sib.map fun qs' => (T.law t).probB (ind qs')) =
        (sib.map ind).map (T.law t).probB := by rw [List.map_map]; rfl
    rw [h1]
    refine sum_probB_le_one (hT.law_isProb t) _ ?_
    rw [List.pairwise_map]
    refine hdisj.imp fun {a b} hab p hp' hboth => ?_
    exact hab p.2 (hP p hp') ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩
  rw [hp]
  nlinarith [hsum, hle]

end Trainer

/-! ## Minibatch SGD under permutations that only nearly preserve the prior -/

section SGD

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- **Approximate invariance of minibatch SGD.**  In any finite world, for *any* permutation `σ`
that fixes the past: after `n` steps with batch size `m`, the joint law of answers changes by at
most `n · m · priorShift σ` when queries are replaced by their `σ`-images.  For a consequence
shuffling the shift is `0` and this is exact invariance. -/
theorem sgdTrainer_approxJointInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) (m : ℕ) {σ : Equiv.Perm Ω} (hσ : 𝔚.FixesPast σ) :
    (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
      (FinDist.pure (Weights.uniformOn D))).ApproxJointInvariant σ
      fun n => n * (m * 𝔚.priorShift σ) := by
  have hρ := priorSampler_isProb 𝔚 hnd hall
  have hT : (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
      (FinDist.pure (Weights.uniformOn D))).IsStochastic :=
    sgdTrainer_isStochastic _ _ _ hρ m (FinDist.isProb_pure _)
  have hmem : ∀ ω, σ ω ∈ D ↔ ω ∈ D := 𝔚.fixesPast_mem hσ hD
  have hs := FinDist.iid_map_close hρ (𝔚.priorShift_nonneg σ)
    (priorSampler_map_close 𝔚 hnd hall σ) m
  have hsym : (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
      (FinDist.pure (Weights.uniformOn D))).ApproxParamSymmetry (Weights.shuffle σ) 0
      (m * 𝔚.priorShift σ) := by
    refine ⟨?_, fun w => ?_⟩
    · show Close ((FinDist.pure (Weights.uniformOn D)).map (Weights.shuffle σ)) _ 0
      rw [FinDist.pure_map, uniformOn_shuffle hmem]
      exact Close.refl _
    · have e : ((FinDist.iid (priorSampler 𝔚 worlds) m).map fun b => batchStep D κ b w).map
            (Weights.shuffle σ) =
          ((FinDist.iid (priorSampler 𝔚 worlds) m).map (List.map (σ⁻¹ : Equiv.Perm Ω))).map
            fun b => batchStep D κ b (w.shuffle σ) := by
        rw [FinDist.map_map, FinDist.map_map]
        congr 1
        funext b
        exact (batchStep_shuffle hmem κ b w).symm
      show Close (((FinDist.iid (priorSampler 𝔚 worlds) m).map
        fun b => batchStep D κ b w).map (Weights.shuffle σ)) _ _
      rw [e]
      exact hs.map _
  have := Trainer.approxJointInvariant_of_paramSymmetry hT hsym
    (mul_nonneg (Nat.cast_nonneg m) (𝔚.priorShift_nonneg σ))
    fun w q hq hσq => Weights.toPredictor_shuffle_apply 𝔔 σ w q hq hσq
  intro qs qs' hqs n
  exact (this qs qs' hqs n).mono (by simp)

end SGD

/-! ## Two theories with unequal prior weights -/

namespace Two

/-- With `W` counted as future, the swap fixes the past for every prior weight `r`. -/
theorem swap_fixesPast (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (twoWorld r hr).forgetModel.FixesPast swap := by
  intro ω v hv
  rcases hv with ⟨hv, hv'⟩
  cases v <;> simp_all [twoWorld, World.forgetModel, val₂, Ω₂.p]

theorem D₂_pastDetermined_r (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (twoWorld r hr).forgetModel.PastDetermined D₂ := by
  intro ω ω' h
  have hp : val₂ .p ω = val₂ .p ω' := h .p ⟨by simp [twoWorld], by simp [twoWorld]⟩
  rw [mem_D₂, mem_D₂]
  simp only [val₂] at hp
  rw [hp]

/-- **The swap is an `|1 − 2r|`-shuffling:** its prior shift is `|1 − 2r|`, which is `0` exactly
at `r = ½`. -/
theorem swap_priorShift (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (twoWorld r hr).forgetModel.priorShift swap = |1 - 2 * r| := by
  have hterm : ∀ ω : Ω₂, |(twoWorld r hr).forgetModel.prior.mass (swap ω) -
      (twoWorld r hr).forgetModel.prior.mass ω| = |1 - 2 * r| / 8 := by
    rintro ⟨W, a, b, c⟩
    cases W
    · show |(1 - r) / 8 - r / 8| = _
      rw [show (1 - r) / 8 - r / 8 = (1 - 2 * r) / 8 by ring, abs_div]
      norm_num
    · show |r / 8 - (1 - r) / 8| = _
      rw [show r / 8 - (1 - r) / 8 = -((1 - 2 * r) / 8) by ring, abs_neg, abs_div]
      norm_num
  have hcard : Fintype.card Ω₂ = 16 := by decide
  unfold World.priorShift
  rw [Finset.sum_congr rfl fun ω _ => hterm ω, Finset.sum_const, Finset.card_univ, hcard]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- Minibatch SGD on the two-theory world in which `T₁` has prior weight `r`. -/
def sgdTrainerR (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) (𝔔 : QueryFamily Ω₂) (κ : ℚ) (m : ℕ) :
    Trainer 𝔔 (Weights Ω₂) :=
  sgdTrainer 𝔔 D₂ κ (priorSampler (twoWorld r hr) worlds₂) m
    (FinDist.pure (Weights.uniformOn D₂))

/-- **Approximate invariance under the theory swap, for every prior weight.**  After `n` steps
with batch size `m`, replacing queries by their swap images changes the joint law of answers by
at most `n · m · |1 − 2r|`. -/
theorem sgdTrainerR_approxJointInvariant (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) (𝔔 : QueryFamily Ω₂)
    (κ : ℚ) (m : ℕ) :
    (sgdTrainerR r hr 𝔔 κ m).ApproxJointInvariant swap fun n => n * (m * |1 - 2 * r|) := by
  have h := sgdTrainer_approxJointInvariant (twoWorld r hr).forgetModel (D₂_pastDetermined_r r hr)
    𝔔 κ worlds₂_nodup mem_worlds₂ m (swap_fixesPast r hr)
  rw [swap_priorShift] at h
  exact h

/-- **Near-symmetric theories.**  If `T₁` has prior weight `r`, then after `t` steps of minibatch
SGD with batch size `m` the probability that the trained predictor leans towards `T₁` is at most
`½ + t · m · |1 − 2r|`.  At `r = ½` this is the exact bound `½`. -/
theorem sgdTrainerR_theory_bound (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1)
    (m t : ℕ) :
    (sgdTrainerR r hr 𝔔₂ κ m).probAt t {Q | 1 / 2 < Q qW₁} ≤
      1 / 2 + t * (m * |1 - 2 * r|) := by
  have hT : (sgdTrainerR r hr 𝔔₂ κ m).IsStochastic :=
    sgdTrainer_isStochastic _ _ _ (priorSampler_isProb (twoWorld r hr) worlds₂_nodup mem_worlds₂)
      m (FinDist.isProb_pure _)
  have hcoh : ∀ p ∈ ((sgdTrainerR r hr 𝔔₂ κ m).law t).outcomes, p.2.Coherent :=
    sgdTrainer_coherent 𝔔₂ ctx_subset_D₂ hκ _ m
      (fun p hp => by
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]; exact uniformOn_posOn D₂) t
  have hδ : (0 : ℚ) ≤ t * (m * |1 - 2 * r|) :=
    mul_nonneg (Nat.cast_nonneg t) (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _))
  have hsib : ∀ qs' ∈ [[qW₁], [qW₂]], ∃ (σ : Equiv.Perm Ω₂) (δ' : ℕ → ℚ),
      (sgdTrainerR r hr 𝔔₂ κ m).ApproxJointInvariant σ δ' ∧
        δ' t ≤ t * (m * |1 - 2 * r|) ∧
        qs'.map Subtype.val = [qW₁].map fun q => σ • q.1 := by
    intro qs' hqs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs'
    rcases hqs' with rfl | rfl
    · exact ⟨1, fun _ => 0, Trainer.approxJointInvariant_one _, hδ, by simp⟩
    · refine ⟨swap, _, sgdTrainerR_approxJointInvariant r hr 𝔔₂ κ m, le_rfl, ?_⟩
      show [(D₂, two.stmt .W₂ ∩ D₂)] = [swap • ((D₂, two.stmt .W₁ ∩ D₂) : Query Ω₂)]
      rw [swap_smul_qW₁]
  have hdisj : [[qW₁], [qW₂]].Pairwise fun a b => ∀ Q : Predictor 𝔔₂, Q.Coherent →
      ¬ ((a.map fun q => Q q) ∈ {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b} ∧
        (b.map fun q => Q q) ∈ {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b}) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    rintro Q hQ ⟨⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩⟩
    have h1 : Q qW₁ = b := by simpa using hb
    have h2 : Q qW₂ = c := by simpa using hc
    have := qW_add hQ
    linarith
  have hb := (sgdTrainerR r hr 𝔔₂ κ m).sibling_bound_approx hT t Predictor.Coherent hcoh [qW₁]
    {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b} [[qW₁], [qW₂]] _ hsib hdisj
  have hset : {Q : Predictor 𝔔₂ | ([qW₁].map fun q => Q q) ∈
      {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b}} = {Q | 1 / 2 < Q qW₁} := by
    ext Q
    simp
  rw [hset] at hb
  norm_num at hb
  linarith

end Two

end Tier0
