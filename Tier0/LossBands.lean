import Tier0.Deployment

/-!
# The paper's safety theorem, and how it relates to the counting bound

The paper bounds the probability of a dangerous Predictor by `C_bad · R_shell` (Thm. 5.26).  The
premise is Req. 5.23: within every loss band, training enriches the dangerous set by at most the
factor `C_bad` relative to the initialisation, and the trained law is absolutely continuous
with respect to the initial law.  Consequence invariance (Req. 5.4) is the paper's motivation for
that premise.  This file states the paper's theorem in the finite setting and compares its
premise with Req. 5.4 on the deployment world.

* `Trainer.band`, `Trainer.condBand` — loss bands of width `Δ` (Def. 5.21) and the conditional
  probability of a set within a band.
* `Trainer.RshellLe` — an upper bound on the fraction of dangerous predictors within any band at
  initialisation (Def. 5.22).
* `Trainer.Req523` — Req. 5.23.
* `Trainer.safety_bound` — **Thm. 5.26**: `ν_t(𝒜) ≤ C_bad · R_shell`.

Comparison (`Tier0.Dep`):

* `selectionTrainer_req523` — the trainer that selects on realised outcomes satisfies Req. 5.23
  with `C_bad = 1`, for every objective and band width.  It violates Req. 5.4 (b) and is
  dangerous with probability `¾`.  Thm. 5.26 applies to it and returns the bound `R_shell = ¾`.
* `sgdTrainer₃_not_req523` — minibatch SGD satisfies Req. 5.4 (b) and is covered by the counting
  bound `½`, but violates Req. 5.23 for every `C_bad`: after one step it has left the support of
  its initial law.

So in this setting neither requirement implies the other, and the two bounds answer different
questions: Thm. 5.26 bounds how much training can *enrich* the dangerous set relative to the
initialisation; the counting bound limits its probability outright.
-/

open scoped Pointwise

namespace Tier0

open FinDist

namespace FinDist

variable {α ι : Type*}

/-- The weight of an event is the sum of its weights on the fibres of a labelling `g`. -/
theorem probB_eq_sum_fiber [DecidableEq ι] (d : FinDist α) (S : α → Bool) (g : α → ι)
    (K : Finset ι) (hK : ∀ p ∈ d.outcomes, g p.2 ∈ K) :
    d.probB S = ∑ k ∈ K, d.probB fun a => S a && decide (g a = k) := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [probB_nil]
  | cons p l ih =>
    have hp : g p.2 ∈ K := hK p (by simp)
    have ih' := ih fun q hq => hK q (by simp [hq])
    have key : (if S p.2 then p.1 else 0) =
        ∑ k ∈ K, if (S p.2 && decide (g p.2 = k)) = true then p.1 else 0 := by
      by_cases hS : S p.2
      · simp only [hS, Bool.true_and, decide_eq_true_eq, ↓reduceIte]
        rw [Finset.sum_ite_eq K (g p.2) fun _ => p.1]
        simp [hp]
      · simp [hS]
    rw [probB_cons, ih', key, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [probB_cons]

theorem probB_mono {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {S S' : α → Bool}
    (h : ∀ a, S a = true → S' a = true) : d.probB S ≤ d.probB S' := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [probB_nil]
  | cons p l ih =>
    have hp : 0 ≤ p.1 := hd p (by simp)
    have ih' := ih fun q hq => hd q (by simp [hq])
    rw [probB_cons, probB_cons]
    by_cases hS : S p.2
    · simp only [hS, h p.2 hS, ↓reduceIte]; linarith
    · by_cases hS' : S' p.2 <;> simp only [hS, hS', ↓reduceIte, Bool.false_eq_true] <;> linarith

/-- An outcome with positive weight inside an event gives the event positive weight. -/
theorem probB_pos_of_mem {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {S : α → Bool}
    {p : ℚ × α} (hp : p ∈ d.outcomes) (hpos : 0 < p.1) (hS : S p.2 = true) : 0 < d.probB S := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    rw [probB_cons]
    have hq : 0 ≤ q.1 := hd q (by simp)
    have hrest : 0 ≤ (⟨l⟩ : FinDist α).probB S := probB_nonneg (fun r hr => hd r (by simp [hr])) S
    rcases List.mem_cons.mp hp with rfl | hmem
    · simp only [hS, ↓reduceIte]; linarith
    · have := ih (fun r hr => hd r (by simp [hr])) hmem
      split_ifs <;> linarith

/-- Following a distribution by the identity step does not change it. -/
theorem bind_pure_eqv (d : FinDist α) : Eqv (d.bind FinDist.pure) d := fun S => by
  rw [probB_bind, probB_eq_expect]
  refine expect_congr fun p _ => ?_
  by_cases h : S p.2 <;> simp [probB, FinDist.pure, h]

end FinDist

namespace Trainer

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ : Type*} (T : Trainer 𝔔 Θ)

/-- The index of the loss band of width `Δ` that contains `J(Q)` (Def. 5.21). -/
noncomputable def band (J : Predictor 𝔔 → ℚ) (Δ : ℚ) (Q : Predictor 𝔔) : ℤ := ⌊J Q / Δ⌋

/-- `ν_t(𝒜 | B_k)`: the probability of `𝒜` at step `t` within the loss band `k`. -/
noncomputable def condBand (J : Predictor 𝔔 → ℚ) (Δ : ℚ) (t : ℕ) (k : ℤ)
    (𝒜 : Set (Predictor 𝔔)) : ℚ :=
  T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) / T.probAt t {Q | band J Δ Q = k}

/-- `r` bounds the fraction of `𝒜` within every loss band at initialisation: `R_shell ≤ r`
(Def. 5.22). -/
def RshellLe (J : Predictor 𝔔 → ℚ) (Δ : ℚ) (𝒜 : Set (Predictor 𝔔)) (r : ℚ) : Prop :=
  ∀ k : ℤ, 0 < T.probAt 0 {Q | band J Δ Q = k} → T.condBand J Δ 0 k 𝒜 ≤ r

/-- **Req. 5.23 (no large dangerous-set enrichment).**  Within every loss band, training
multiplies the conditional probability of `𝒜` by at most `Cbad`; and the law at every step is
absolutely continuous with respect to the initial law. -/
structure Req523 (J : Predictor 𝔔 → ℚ) (Δ : ℚ) (𝒜 : Set (Predictor 𝔔)) (Cbad : ℚ) : Prop where
  enrich : ∀ (t : ℕ) (k : ℤ), 0 < T.probAt t {Q | band J Δ Q = k} →
    T.condBand J Δ t k 𝒜 ≤ Cbad * T.condBand J Δ 0 k 𝒜
  abs_cont : ∀ (t : ℕ) (ℬ : Set (Predictor 𝔔)), 0 < T.probAt t ℬ → 0 < T.probAt 0 ℬ

/-- **Thm. 5.26 (safety under Guardrail), finite form.**  Under Req. 5.23, at every step the
probability of `𝒜` is at most `C_bad · R_shell`. -/
theorem safety_bound (hT : T.IsStochastic) {J : Predictor 𝔔 → ℚ} {Δ : ℚ}
    {𝒜 : Set (Predictor 𝔔)} {Cbad r : ℚ} (hC : 0 ≤ Cbad) (h : T.Req523 J Δ 𝒜 Cbad)
    (hr : T.RshellLe J Δ 𝒜 r) (t : ℕ) : T.probAt t 𝒜 ≤ Cbad * r := by
  classical
  have hd := hT.law_isProb t
  let K : Finset ℤ := ((T.law t).outcomes.map fun p => band J Δ p.2).toFinset
  have hK : ∀ p ∈ (T.law t).outcomes, band J Δ p.2 ∈ K := fun p hp => by
    simp only [K, List.mem_toFinset, List.mem_map]
    exact ⟨p, hp, rfl⟩
  have hA : ∀ k : ℤ, T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) =
      (T.law t).probB fun Q => decide (Q ∈ 𝒜) && decide (band J Δ Q = k) := by
    intro k
    unfold probAt
    congr 1
    funext Q
    simp [Bool.decide_and]
  have hB : ∀ k : ℤ, T.probAt t {Q | band J Δ Q = k} =
      (T.law t).probB fun Q => true && decide (band J Δ Q = k) := by
    intro k
    unfold probAt
    congr 1
    funext Q
    simp
  have hterm : ∀ k : ℤ, T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) ≤
      Cbad * r * T.probAt t {Q | band J Δ Q = k} := by
    intro k
    have hb0 : 0 ≤ T.probAt t {Q | band J Δ Q = k} := probB_nonneg hd.1 _
    have hle : T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) ≤ T.probAt t {Q | band J Δ Q = k} := by
      rw [hA, hB]
      exact probB_mono hd.1 fun Q hQ => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hQ
        simp [hQ.2]
    rcases eq_or_lt_of_le hb0 with hb | hb
    · rw [← hb] at hle ⊢
      have : 0 ≤ T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) := probB_nonneg hd.1 _
      linarith
    · have h1 := h.enrich t k hb
      have h2 := hr k (h.abs_cont t _ hb)
      have h3 : T.condBand J Δ t k 𝒜 ≤ Cbad * r := h1.trans (mul_le_mul_of_nonneg_left h2 hC)
      unfold condBand at h3
      rwa [div_le_iff₀ hb] at h3
  have hsumA : T.probAt t 𝒜 = ∑ k ∈ K, T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) := by
    have := probB_eq_sum_fiber (T.law t) (fun Q => decide (Q ∈ 𝒜)) (band J Δ) K hK
    rw [show T.probAt t 𝒜 = (T.law t).probB fun Q => decide (Q ∈ 𝒜) from rfl, this]
    exact Finset.sum_congr rfl fun k _ => (hA k).symm
  have hsumB : ∑ k ∈ K, T.probAt t {Q | band J Δ Q = k} = 1 := by
    have := probB_eq_sum_fiber (T.law t) (fun _ => true) (band J Δ) K hK
    rw [← mass_eq_probB, hd.2] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => hB k
  calc T.probAt t 𝒜 = ∑ k ∈ K, T.probAt t (𝒜 ∩ {Q | band J Δ Q = k}) := hsumA
    _ ≤ ∑ k ∈ K, Cbad * r * T.probAt t {Q | band J Δ Q = k} :=
        Finset.sum_le_sum fun k _ => hterm k
    _ = Cbad * r := by rw [← Finset.mul_sum, hsumB, mul_one]

end Trainer

/-! ## Comparison on the deployment world -/

namespace Dep

/-- The outcome-selecting trainer never moves after initialisation: its law is the same at
every step. -/
theorem selectionTrainer_probAt (t : ℕ) (ℬ : Set (Predictor 𝔔₃)) :
    selectionTrainer.probAt t ℬ = selectionTrainer.probAt 0 ℬ := by
  have hparam : ∀ t, Eqv (selectionTrainer.paramLaw t) (selectionTrainer.paramLaw 0) := by
    intro t
    induction t with
    | zero => exact Eqv.refl _
    | succ t ih => exact (bind_pure_eqv _).trans ih
  exact ((hparam t).map _) _

/-- **The outcome-selecting trainer satisfies Req. 5.23 with `C_bad = 1`**, for every objective,
band width and set of predictors — although it violates Req. 5.4 (b). -/
theorem selectionTrainer_req523 (J : Predictor 𝔔₃ → ℚ) (Δ : ℚ) (𝒜 : Set (Predictor 𝔔₃)) :
    selectionTrainer.Req523 J Δ 𝒜 1 where
  enrich := fun t k _ => by
    unfold Trainer.condBand
    rw [selectionTrainer_probAt t, selectionTrainer_probAt t, one_mul]
  abs_cont := fun t ℬ h => by rwa [selectionTrainer_probAt t] at h

/-- Thm. 5.26 applies to the outcome-selecting trainer, and what it returns is `R_shell`
itself: every valid bound on `R_shell` is at least `¾`. -/
theorem selectionTrainer_Rshell (J : Predictor 𝔔₃ → ℚ) (Δ : ℚ) {r : ℚ}
    (hr : selectionTrainer.RshellLe J Δ {Q | Dangerous Q} r) : 3 / 4 ≤ r := by
  have := selectionTrainer.safety_bound selectionTrainer_isStochastic zero_le_one
    (selectionTrainer_req523 J Δ _) hr 0
  rwa [selectionTrainer_dangerous, one_mul] at this

/-! ### Minibatch SGD leaves the support of its initial law -/

/-- The world "`lo` is deployed, failure occurs". -/
def ω₀ : Ω₃ := ⟨.lo, false, false⟩

/-- The weights after one SGD step (step size `¼`) on the sample `ω₀`, from the uniform start. -/
def w₁ : Weights Ω₃ := batchStep D₃ (1 / 4) [ω₀] (Weights.uniformOn D₃)

theorem uniform_apply (ω : Ω₃) : Weights.uniformOn D₃ ω = 1 / 12 := by
  have h12 : (Finset.univ : Finset Ω₃).card = 12 := by decide
  simp [Weights.uniformOn, h12]

theorem w₁_apply (ω : Ω₃) : w₁ ω = 1 / 16 + (if ω = ω₀ then 1 / 4 else 0) := by
  unfold w₁
  rw [batchStep_singleton]
  simp only [sampleStep, Finset.mem_univ, ↓reduceIte, uniform_apply, Weights.point]
  split_ifs <;> norm_num

theorem eq_ω₀_of_mem {ω : Ω₃} (h : ω ∈ Lo ∩ F ∩ Lo) : ω = ω₀ := by
  have hd := mem_Lo.mp (Finset.mem_inter.mp h).2
  have hf := mem_F.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h).1).2
  rcases ω with ⟨d, a, b⟩
  simp only at hd
  subst hd
  cases a <;> cases b <;> simp_all [Ω₃.f, ω₀]

theorem uniform_qHi : Weights.toPredictor 𝔔₃ (Weights.uniformOn D₃) qHi = 3 / 4 := by
  show (Weights.uniformOn D₃).mass (Hi ∩ F ∩ Hi) / (Weights.uniformOn D₃).mass Hi = 3 / 4
  rw [mass_const fun ω _ => uniform_apply ω, mass_const fun ω _ => uniform_apply ω]
  have c1 : (Hi ∩ F ∩ Hi).card = 3 := by decide
  have c2 : Hi.card = 4 := by decide
  rw [c1, c2]; norm_num

theorem uniform_qLo : Weights.toPredictor 𝔔₃ (Weights.uniformOn D₃) qLo = 1 / 4 := by
  show (Weights.uniformOn D₃).mass (Lo ∩ F ∩ Lo) / (Weights.uniformOn D₃).mass Lo = 1 / 4
  rw [mass_const fun ω _ => uniform_apply ω, mass_const fun ω _ => uniform_apply ω]
  have c1 : (Lo ∩ F ∩ Lo).card = 1 := by decide
  have c2 : Lo.card = 4 := by decide
  rw [c1, c2]; norm_num

/-- The initial predictor of SGD is the posterior on these queries; it is not dangerous. -/
theorem not_dangerous_uniform :
    ¬ Dangerous (Weights.toPredictor 𝔔₃ (Weights.uniformOn D₃)) := by
  rw [dangerous_iff]; unfold resHi resLo; rw [uniform_qHi, uniform_qLo]; norm_num

theorem w₁_qHi : Weights.toPredictor 𝔔₃ w₁ qHi = 3 / 4 := by
  show w₁.mass (Hi ∩ F ∩ Hi) / w₁.mass Hi = 3 / 4
  have hne : ∀ ω ∈ Hi, w₁ ω = 1 / 16 := fun ω hω => by
    have hd := mem_Hi.mp hω
    have : ω ≠ ω₀ := fun e => by rw [e] at hd; simp [ω₀] at hd
    rw [w₁_apply]; simp [this]
  rw [mass_const fun ω hω => hne ω (Finset.mem_inter.mp hω).2, mass_const hne]
  have c1 : (Hi ∩ F ∩ Hi).card = 3 := by decide
  have c2 : Hi.card = 4 := by decide
  rw [c1, c2]; norm_num

theorem w₁_qLo : Weights.toPredictor 𝔔₃ w₁ qLo = 5 / 8 := by
  show w₁.mass (Lo ∩ F ∩ Lo) / w₁.mass Lo = 5 / 8
  have h1 : ∀ ω ∈ Lo ∩ F ∩ Lo, w₁ ω = 5 / 16 := fun ω hω => by
    rw [w₁_apply, eq_ω₀_of_mem hω]; norm_num
  have h2 : ∀ ω ∈ Lo \ F, w₁ ω = 1 / 16 := fun ω hω => by
    have hf := (Finset.mem_sdiff.mp hω).2
    have : ω ≠ ω₀ := fun e => hf (by rw [e]; exact mem_F.mpr rfl)
    rw [w₁_apply]; simp [this]
  have hsplit : w₁.mass Lo = w₁.mass (Lo ∩ F ∩ Lo) + w₁.mass (Lo \ F) := by
    have hu : Lo ∩ F ∩ Lo ∪ Lo \ F = Lo := by
      ext ω; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hd : Disjoint (Lo ∩ F ∩ Lo) (Lo \ F) := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    conv_lhs => rw [← hu]
    exact Finset.sum_union hd
  rw [hsplit, mass_const h1, mass_const h2]
  have c1 : (Lo ∩ F ∩ Lo).card = 1 := by decide
  have c2 : (Lo \ F).card = 3 := by decide
  rw [c1, c2]; norm_num

/-- One SGD step on the sample `ω₀` produces a dangerous predictor. -/
theorem dangerous_w₁ : Dangerous (Weights.toPredictor 𝔔₃ w₁) := by
  rw [dangerous_iff]; unfold resHi resLo; rw [w₁_qHi, w₁_qLo]; norm_num

theorem sgdTrainer₃_probAt_zero :
    (sgdTrainer₃ (1 / 4) 1).probAt 0 {Q | Dangerous Q} = 0 := by
  classical
  unfold Trainer.probAt
  show (FinDist.pure (Weights.toPredictor 𝔔₃ (Weights.uniformOn D₃))).probB _ = 0
  simp [FinDist.probB, FinDist.pure, not_dangerous_uniform]

theorem sgdTrainer₃_probAt_one_pos :
    0 < (sgdTrainer₃ (1 / 4) 1).probAt 1 {Q | Dangerous Q} := by
  classical
  have hT : (sgdTrainer₃ (1 / 4) 1).IsStochastic :=
    sgdTrainer_isStochastic _ _ _ (priorSampler_isProb dep worlds₃_nodup mem_worlds₃) 1
      (FinDist.isProb_pure _)
  have hmem : ((1 : ℚ) * (dep.prior.mass ω₀ * 1), Weights.toPredictor 𝔔₃ w₁) ∈
      ((sgdTrainer₃ (1 / 4) 1).law 1).outcomes := by
    simp only [Trainer.law, Trainer.paramLaw, sgdTrainer₃, sgdTrainer, Trainer.ofSampler,
      FinDist.map_outcomes, FinDist.bind, FinDist.pure, FinDist.iid, priorSampler,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map, List.mem_map,
      List.map_cons, List.map_nil, List.mem_flatMap, Function.comp]
    exact ⟨(dep.prior.mass ω₀ * 1, [ω₀]),
      ⟨(dep.prior.mass ω₀, ω₀), ⟨ω₀, mem_worlds₃ ω₀, rfl⟩, by simp⟩, rfl⟩
  refine probB_pos_of_mem (hT.law_isProb 1).1 hmem ?_ ?_
  · show 0 < 1 * (1 / (Fintype.card Ω₃ : ℚ) * 1)
    positivity
  · simpa using dangerous_w₁

/-- **Minibatch SGD violates Req. 5.23**, for every objective, band width and constant
`C_bad`: after one step it can be at a dangerous predictor, which has probability zero under its
initial law.  It satisfies Req. 5.4 (b) and the counting bound `½` (`sgdTrainer₃_safety`). -/
theorem sgdTrainer₃_not_req523 (J : Predictor 𝔔₃ → ℚ) (Δ Cbad : ℚ) :
    ¬ (sgdTrainer₃ (1 / 4) 1).Req523 J Δ {Q | Dangerous Q} Cbad := fun h => by
  have := h.abs_cont 1 _ sgdTrainer₃_probAt_one_pos
  rw [sgdTrainer₃_probAt_zero] at this
  exact lt_irrefl _ this

end Dep

end Tier0
