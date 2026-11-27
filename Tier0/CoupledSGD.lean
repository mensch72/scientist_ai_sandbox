import Tier0.CoupledRuns
import Tier0.Coupling

/-!
# A bound on single runs of the simulation-based trainer that does not grow with time

For the simulation-based trainer of `Tier0/SGD.lean` and a relabelling `σ` that maps the dataset
to itself, `Tier0/Approx.lean` bounds the total-variation distance between the laws of the
answers by `t · m · priorShift σ`, which grows with the number `t` of steps.  Here the weights of
two *coupled* runs are compared instead.

* `World.batchCoupling` — two batches of `m` prior samples, coupled so that the second is the
  `σ⁻¹`-image of the first as often as possible (`m` independent pairs from
  `World.maxCoupling`).  Each batch alone has the law of `m` prior samples
  (`batchCoupling_fst`, `batchCoupling_snd`); the batches fail to correspond with probability at
  most `m · priorShift σ` (`batchCoupling_mismatch`); they correspond and contain a consistent
  sample with probability at least `1 − (1 − P₀(D))^m − m · priorShift σ` (`batchCoupling_good`).
* `sgdTrainer_coupled` — **for every finite world and every step `t` there is a joint law of two
  weight vectors, each distributed as the trained weights after `t` steps, under which the
  expected `L¹` distance between the relabelled first and the second is at most**

  `2 · m · priorShift σ / (1 − (1 − P₀(D))^m − m · priorShift σ)`.

  The bound does not depend on `t`, and it vanishes for a prior-preserving `σ`.
* `sgdTrainer_coupled_exact` — for a prior-preserving `σ` the two coupled weight vectors agree
  up to relabelling in expectation: the distance is zero.
-/

open scoped Pointwise

namespace Tier0

open FinDist

namespace FinDist

variable {α : Type*}

theorem probB_mono {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {S S' : α → Bool}
    (h : ∀ a, S a = true → S' a = true) : d.probB S ≤ d.probB S' := by
  rw [probB_eq_expect, probB_eq_expect]
  refine expect_mono hd fun p _ => ?_
  cases hS : S p.2
  · cases S' p.2 <;> norm_num
  · have := h _ hS
    rw [this]

/-- An event is at most as probable as two events that together cover it. -/
theorem probB_le_add {d : FinDist α} (hd : ∀ p ∈ d.outcomes, 0 ≤ p.1) {S S₁ S₂ : α → Bool}
    (h : ∀ a, S a = true → S₁ a = true ∨ S₂ a = true) :
    d.probB S ≤ d.probB S₁ + d.probB S₂ := by
  rw [probB_eq_expect, probB_eq_expect, probB_eq_expect, ← expect_add]
  refine expect_mono hd fun p _ => ?_
  cases hS : S p.2
  · cases S₁ p.2 <;> cases S₂ p.2 <;> norm_num
  · rcases h _ hS with h1 | h2
    · rw [h1]
      cases S₂ p.2 <;> norm_num
    · rw [h2]
      cases S₁ p.2 <;> norm_num

/-- The probabilities of an event and of its complement add up to the total mass. -/
theorem probB_add_not (d : FinDist α) (S : α → Bool) :
    d.probB S + d.probB (fun a => !S a) = d.mass := by
  rw [probB_eq_expect, probB_eq_expect, ← expect_add, ← expect_const_one]
  refine congrArg _ (funext fun a => ?_)
  cases S a <;> simp

end FinDist

section

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- Two batches of `m` prior samples, coupled pair by pair. -/
def World.batchCoupling (σ : Equiv.Perm Ω) (worlds : List Ω) (m : ℕ) :
    FinDist (List Ω × List Ω) :=
  (iid (𝔚.maxCoupling σ worlds) m).map fun l => (l.map Prod.fst, l.map Prod.snd)

variable {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)

include hnd hall

theorem World.batchCoupling_isProb (σ : Equiv.Perm Ω) (m : ℕ) :
    (𝔚.batchCoupling σ worlds m).IsProb :=
  (iid_isProb (𝔚.maxCoupling_isProb hnd hall σ) m).map _

/-- The first batch alone is a batch of `m` prior samples. -/
theorem World.batchCoupling_fst (σ : Equiv.Perm Ω) (m : ℕ) :
    Eqv ((𝔚.batchCoupling σ worlds m).map Prod.fst) (iid (priorSampler 𝔚 worlds) m) := by
  have e : (𝔚.batchCoupling σ worlds m).map Prod.fst =
      (iid (𝔚.maxCoupling σ worlds) m).map (List.map Prod.fst) := by
    unfold World.batchCoupling
    rw [map_map]
    rfl
  rw [e, iid_map]
  exact iid_congr (𝔚.maxCoupling_fst hnd hall σ) m

/-- So is the second. -/
theorem World.batchCoupling_snd (σ : Equiv.Perm Ω) (m : ℕ) :
    Eqv ((𝔚.batchCoupling σ worlds m).map Prod.snd) (iid (priorSampler 𝔚 worlds) m) := by
  have e : (𝔚.batchCoupling σ worlds m).map Prod.snd =
      (iid (𝔚.maxCoupling σ worlds) m).map (List.map Prod.snd) := by
    unfold World.batchCoupling
    rw [map_map]
    rfl
  rw [e, iid_map]
  exact iid_congr (𝔚.maxCoupling_snd hnd hall σ) m

/-- The two batches fail to correspond with probability at most `m · priorShift σ`. -/
theorem World.batchCoupling_mismatch (σ : Equiv.Perm Ω) (m : ℕ) :
    (𝔚.batchCoupling σ worlds m).probB (fun s => !batchMatched σ s) ≤ m * 𝔚.priorShift σ := by
  unfold World.batchCoupling
  rw [probB_map]
  have hprob := iid_isProb (𝔚.maxCoupling_isProb hnd hall σ) m
  have hcover : ∀ l : List (Ω × Ω),
      ((fun s => !batchMatched σ s) ∘ fun l : List (Ω × Ω) => (l.map Prod.fst, l.map Prod.snd)) l
        = true → l.any (fun p => decide (p.2 ≠ σ⁻¹ p.1)) = true := by
    intro l hl
    by_contra hcon
    have hall' : ∀ p ∈ l, p.2 = σ⁻¹ p.1 := by
      intro p hp
      by_contra hne
      exact hcon (List.any_eq_true.mpr ⟨p, hp, decide_eq_true hne⟩)
    have hm : l.map Prod.snd = (l.map Prod.fst).map (σ⁻¹ : Equiv.Perm Ω) := by
      rw [List.map_map]
      exact List.map_congr_left fun p hp => hall' p hp
    have : batchMatched σ (l.map Prod.fst, l.map Prod.snd) = true := by
      unfold batchMatched
      exact decide_eq_true hm
    simp only [Function.comp, this, Bool.not_true] at hl
    exact absurd hl (by simp)
  refine (probB_mono hprob.1 hcover).trans ?_
  refine (iid_probB_any_le (𝔚.maxCoupling_isProb hnd hall σ) _ m).trans ?_
  exact mul_le_mul_of_nonneg_left (𝔚.maxCoupling_mismatch hnd hall σ) (Nat.cast_nonneg m)

/-- The two batches correspond and contain a consistent sample with probability at least
`1 − (1 − P₀(D))^m − m · priorShift σ`. -/
theorem World.batchCoupling_good (σ : Equiv.Perm Ω) (D : Finset Ω) (m : ℕ) :
    1 - (1 - 𝔚.prior.prob D) ^ m - m * 𝔚.priorShift σ ≤
      (𝔚.batchCoupling σ worlds m).probB (batchGood σ D) := by
  have hprob := 𝔚.batchCoupling_isProb hnd hall σ m
  -- the second batch contains a consistent sample with probability 1 − (1 − P₀(D))^m
  have hC : (𝔚.batchCoupling σ worlds m).probB (fun s => decide (consistent D s.2 ≠ [])) =
      1 - (1 - 𝔚.prior.prob D) ^ m := by
    have e1 : (𝔚.batchCoupling σ worlds m).probB (fun s => decide (consistent D s.2 ≠ [])) =
        ((𝔚.batchCoupling σ worlds m).map Prod.snd).probB
          (fun l => decide (consistent D l ≠ [])) := by
      rw [probB_map]; rfl
    rw [e1, 𝔚.batchCoupling_snd hnd hall σ m]
    have hp := iid_isProb (priorSampler_isProb 𝔚 hnd hall) m
    have hadd := probB_add_not (iid (priorSampler 𝔚 worlds) m)
      (fun l => decide (consistent D l ≠ []))
    have hempty : (iid (priorSampler 𝔚 worlds) m).probB
        (fun l => !decide (consistent D l ≠ [])) = (1 - 𝔚.prior.prob D) ^ m := by
      rw [probB_eq_expect, ← iid_prior_expect_empty 𝔚 D hnd hall m]
      refine congrArg _ (funext fun l => ?_)
      by_cases h : consistent D l = [] <;> simp [h]
    rw [hempty, hp.2] at hadd
    linarith
  have hcover := probB_le_add hprob.1
    (S := fun s : List Ω × List Ω => decide (consistent D s.2 ≠ []))
    (S₁ := batchGood σ D) (S₂ := fun s => !batchMatched σ s) (fun s hs => by
      unfold batchGood
      cases hM : batchMatched σ s
      · exact Or.inr rfl
      · exact Or.inl (by rw [Bool.true_and]; exact hs))
  have hmis := 𝔚.batchCoupling_mismatch hnd hall σ m
  linarith

/-- **A bound on single runs that does not grow with time.**  Simulation-based trainer with
batch size `m`, started from the uniform weights on the dataset; `σ` any relabelling that maps
the dataset to itself and whose prior shift satisfies `m · priorShift σ < 1 − (1 − P₀(D))^m`.
For every step `t` there is a joint law `Γ` of two weight vectors such that

* each of them is distributed as the trained weights after `t` steps, and
* the expected `L¹` distance between the relabelled first and the second is at most
  `2 · m · priorShift σ / (1 − (1 − P₀(D))^m − m · priorShift σ)`.

The bound is the same for all `t`. -/
theorem sgdTrainer_coupled (D : Finset Ω) (𝔔 : QueryFamily Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1)
    (m : ℕ) {σ : Equiv.Perm Ω} (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D)
    (hpos : m * 𝔚.priorShift σ < 1 - (1 - 𝔚.prior.prob D) ^ m) (t : ℕ) :
    ∃ Γ : FinDist (Weights Ω × Weights Ω),
      Eqv (Γ.map Prod.fst)
          ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
            (FinDist.pure (Weights.uniformOn D))).paramLaw t) ∧
        Eqv (Γ.map Prod.snd)
          ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
            (FinDist.pure (Weights.uniformOn D))).paramLaw t) ∧
        Γ.expect (fun p => (p.1.shuffle σ).l1 p.2) ≤
          2 * (m * 𝔚.priorShift σ) /
            (1 - (1 - 𝔚.prior.prob D) ^ m - m * 𝔚.priorShift σ) := by
  set γ := 𝔚.batchCoupling σ worlds m with hγdef
  have hγ : γ.IsProb := 𝔚.batchCoupling_isProb hnd hall σ m
  have hgood := 𝔚.batchCoupling_good hnd hall σ D m
  have hmis := 𝔚.batchCoupling_mismatch hnd hall σ m
  have hden : 0 < 1 - (1 - 𝔚.prior.prob D) ^ m - m * 𝔚.priorShift σ := by linarith
  have hp : 0 < γ.probB (batchGood σ D) := lt_of_lt_of_le hden hgood
  have hε : 0 ≤ γ.probB (fun s => !batchMatched σ s) := probB_nonneg hγ.1 _
  refine ⟨coupledLaw (Weights.uniformOn D) γ (batchStep D κ) t,
    coupledLaw_fst _ (𝔚.batchCoupling_fst hnd hall σ m) _ (Weights.toPredictor 𝔔) t,
    coupledLaw_snd _ (𝔚.batchCoupling_snd hnd hall σ m) _ (Weights.toPredictor 𝔔) t, ?_⟩
  refine (sgd_coupled_bound hD hκ hγ hp t).trans ?_
  calc 2 * γ.probB (fun s => !batchMatched σ s) / γ.probB (batchGood σ D)
      ≤ 2 * (m * 𝔚.priorShift σ) / γ.probB (batchGood σ D) :=
        div_le_div_of_nonneg_right (by linarith) hp.le
    _ ≤ 2 * (m * 𝔚.priorShift σ) /
          (1 - (1 - 𝔚.prior.prob D) ^ m - m * 𝔚.priorShift σ) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg m) (𝔚.priorShift_nonneg σ)))
          hden hgood

/-- For a prior-preserving relabelling the bound is zero: under the coupling, the relabelled
first weight vector and the second agree. -/
theorem sgdTrainer_coupled_exact (D : Finset Ω) (𝔔 : QueryFamily Ω) {κ : ℚ}
    (hκ : 0 ≤ κ ∧ κ ≤ 1) (m : ℕ) {σ : Equiv.Perm Ω} (hD : ∀ ω, σ ω ∈ D ↔ ω ∈ D)
    (hσ : 𝔚.priorShift σ = 0) (hDpos : (1 - 𝔚.prior.prob D) ^ m < 1) (t : ℕ) :
    ∃ Γ : FinDist (Weights Ω × Weights Ω),
      Eqv (Γ.map Prod.fst)
          ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
            (FinDist.pure (Weights.uniformOn D))).paramLaw t) ∧
        Eqv (Γ.map Prod.snd)
          ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m
            (FinDist.pure (Weights.uniformOn D))).paramLaw t) ∧
        Γ.expect (fun p => (p.1.shuffle σ).l1 p.2) ≤ 0 := by
  obtain ⟨Γ, h1, h2, h3⟩ := sgdTrainer_coupled 𝔚 hnd hall D 𝔔 hκ m hD
    (by rw [hσ, mul_zero]; linarith) t
  refine ⟨Γ, h1, h2, h3.trans (le_of_eq ?_)⟩
  rw [hσ, mul_zero, mul_zero, zero_div]

end

/-! ## Example: two theories with unequal prior weights -/

namespace Two

/-- The prior probability of the dataset "flagged" is `¾`, whatever the weights of the theories. -/
theorem twoWorld_prob_D₂ (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) :
    (twoWorld r hr).prior.prob D₂ = 3 / 4 := by
  have e : ∀ ω : Ω₂, (twoWorld r hr).prior.mass ω =
      if ω.W = .T₁ then r / 8 else (1 - r) / 8 := by
    rintro ⟨W, _, _, _⟩
    cases W <;> simp [twoWorld, theoryPrior]
  unfold FinPrior.prob
  rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_ite, Finset.sum_const, Finset.sum_const]
  have h1 : (D₂.filter fun ω => ω.W = .T₁).card = 6 := by decide
  have h2 : (D₂.filter fun ω => ¬ ω.W = .T₁).card = 6 := by decide
  rw [h1, h2]
  simp only [nsmul_eq_mul]
  push_cast
  ring

/-- **Two theories with prior weights `r` and `1 − r`, one simulated world per step.**  At every
step there is a coupling of two runs under which the expected `L¹` distance between the weights
of one run with the theories exchanged and the weights of the other is at most
`2 · |1 − 2r| / (¾ − |1 − 2r|)`. -/
theorem sgdTrainerR_coupled (r : ℚ) (hr : 0 ≤ r ∧ r ≤ 1) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ ≤ 1)
    (hr' : |1 - 2 * r| < 3 / 4) (t : ℕ) :
    ∃ Γ : FinDist (Weights Ω₂ × Weights Ω₂),
      FinDist.Eqv (Γ.map Prod.fst) ((sgdTrainerR r hr 𝔔₂ κ 1).paramLaw t) ∧
        FinDist.Eqv (Γ.map Prod.snd) ((sgdTrainerR r hr 𝔔₂ κ 1).paramLaw t) ∧
        Γ.expect (fun p => (p.1.shuffle swap).l1 p.2) ≤
          2 * |1 - 2 * r| / (3 / 4 - |1 - 2 * r|) := by
  have hD : ∀ ω, swap ω ∈ D₂ ↔ ω ∈ D₂ := fun ω => by rw [mem_D₂, mem_D₂]; rfl
  have hs : (twoWorld r hr).priorShift swap = |1 - 2 * r| := swap_priorShift r hr
  obtain ⟨Γ, h1, h2, h3⟩ := sgdTrainer_coupled (twoWorld r hr) worlds₂_nodup mem_worlds₂ D₂ 𝔔₂
    hκ 1 hD (by rw [hs, twoWorld_prob_D₂]; norm_num; exact hr') t
  refine ⟨Γ, h1, h2, h3.trans (le_of_eq ?_)⟩
  rw [hs, twoWorld_prob_D₂]
  norm_num

end Two

end Tier0
