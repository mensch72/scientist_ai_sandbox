import Tier0.SiblingBound

/-!
# Convergence of the trainers to the posterior

Invariance says nothing about whether training goes anywhere.  This file adds what is true about
that.

* `brierIter_sub` — the deterministic Brier trainer: after `t` steps the distance of every weight
  from the posterior weight has been multiplied by `(1 − κ)^t`.
* `brierIter_converges` — hence, for `0 < κ < 2`, the weights converge to the posterior.
* `sgdTrainer_mean` — minibatch SGD from prior samples: the *mean* of every weight after `t`
  steps is the posterior weight plus `(1 − κ')^t` times the initial difference, where
  `κ' = κ · (1 − (1 − P₀(D))^m)`.
* `sgdTrainer_mean_converges` — hence the mean weights converge to the posterior.

For the stochastic trainer this is convergence in expectation only.  With a constant step size
the weights themselves keep fluctuating; no concentration result is proved.
-/

namespace Tier0

open FinDist

/-- A geometric sequence with ratio in `[0, 1)` eventually stays below any positive bound. -/
theorem geom_eventually_small {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℚ) {ε : ℚ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, r ^ t * |c| < ε := by
  rcases eq_or_lt_of_le (abs_nonneg c) with hc | hc
  · exact ⟨0, fun t _ => by rw [← hc, mul_zero]; exact hε⟩
  · obtain ⟨T, hT⟩ := exists_pow_lt_of_lt_one (div_pos hε hc) hr1
    refine ⟨T, fun t ht => ?_⟩
    have hle : r ^ t ≤ r ^ T := pow_le_pow_of_le_one hr0 hr1.le ht
    have := lt_of_le_of_lt hle hT
    rwa [lt_div_iff₀ hc] at this

section Deterministic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V) (D : Finset Ω)

theorem brierStep_sub (κ : ℚ) (w : Weights Ω) (ω : Ω) :
    brierStep 𝔚 D κ w ω - 𝔚.posteriorMass D ω = (1 - κ) * (w ω - 𝔚.posteriorMass D ω) := by
  unfold brierStep; ring

/-- **Exact rate of the deterministic Brier trainer.** -/
theorem brierIter_sub (κ : ℚ) (w₀ : Weights Ω) (t : ℕ) (ω : Ω) :
    brierIter 𝔚 D κ w₀ t ω - 𝔚.posteriorMass D ω =
      (1 - κ) ^ t * (w₀ ω - 𝔚.posteriorMass D ω) := by
  induction t with
  | zero => simp [brierIter]
  | succ t ih => rw [brierIter_succ, brierStep_sub, ih]; ring

/-- **The deterministic Brier trainer converges to the posterior** for every step size in
`(0, 2)`: every weight eventually stays within any `ε > 0` of the posterior weight. -/
theorem brierIter_converges {κ : ℚ} (hκ : 0 < κ ∧ κ < 2) (w₀ : Weights Ω) (ω : Ω) {ε : ℚ}
    (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T, |brierIter 𝔚 D κ w₀ t ω - 𝔚.posteriorMass D ω| < ε := by
  have hr1 : |1 - κ| < 1 := by rw [abs_lt]; constructor <;> linarith [hκ.1, hκ.2]
  obtain ⟨T, hT⟩ := geom_eventually_small (abs_nonneg (1 - κ)) hr1
    (w₀ ω - 𝔚.posteriorMass D ω) hε
  refine ⟨T, fun t ht => ?_⟩
  rw [brierIter_sub, abs_mul, abs_pow]
  exact hT t ht

end Deterministic

section Stochastic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V) (D : Finset Ω)
  {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)

/-- The effective step size of minibatch SGD with batch size `m`. -/
def effectiveStep (κ : ℚ) (m : ℕ) : ℚ := κ * (1 - (1 - 𝔚.prior.prob D) ^ m)

include hnd hall

/-- **Mean weights under minibatch SGD.**  After `t` steps, the mean of the weight of `ω` differs
from the posterior weight by `(1 − κ')^t` times the initial difference, `κ'` being the effective
step size. -/
theorem sgdTrainer_mean (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ) {μ : FinDist (Weights Ω)}
    (hμ : μ.IsProb) (t : ℕ) (ω : Ω) :
    ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).paramLaw t).expect (fun w => w ω) -
        𝔚.posteriorMass D ω =
      (1 - effectiveStep 𝔚 D κ m) ^ t * (μ.expect (fun w => w ω) - 𝔚.posteriorMass D ω) := by
  have hT : (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).IsStochastic :=
    sgdTrainer_isStochastic _ _ _ (priorSampler_isProb 𝔚 hnd hall) m hμ
  induction t with
  | zero => simp [Trainer.paramLaw, sgdTrainer, Trainer.ofSampler]
  | succ t ih =>
    have hmass : ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).paramLaw t).expect
        (fun _ => 1) = 1 := by
      rw [expect_const_one]; exact (hT.paramLaw_isProb t).2
    have hstep : ∀ w : Weights Ω,
        ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).step w).expect (fun w' => w' ω) =
          (1 - effectiveStep 𝔚 D κ m) * w ω +
            effectiveStep 𝔚 D κ m * 𝔚.posteriorMass D ω * 1 := by
      intro w
      rw [sgdTrainer_step_expect 𝔚 D hnd hall 𝔔 κ m μ w ω]
      unfold brierStep effectiveStep
      ring
    rw [Trainer.paramLaw, expect_bind, funext hstep, expect_add, expect_mul_left,
      expect_mul_left, hmass]
    have := ih
    linear_combination (1 - effectiveStep 𝔚 D κ m) * this

/-- **The mean weights of minibatch SGD converge to the posterior**, whenever the effective step
size lies in `(0, 2)`. -/
theorem sgdTrainer_mean_converges (𝔔 : QueryFamily Ω) {κ : ℚ} {m : ℕ}
    (hκ : 0 < effectiveStep 𝔚 D κ m ∧ effectiveStep 𝔚 D κ m < 2) {μ : FinDist (Weights Ω)}
    (hμ : μ.IsProb) (ω : Ω) {ε : ℚ} (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t ≥ T,
      |((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).paramLaw t).expect (fun w => w ω) -
        𝔚.posteriorMass D ω| < ε := by
  have hr1 : |1 - effectiveStep 𝔚 D κ m| < 1 := by
    rw [abs_lt]; constructor <;> linarith [hκ.1, hκ.2]
  obtain ⟨T, hT⟩ := geom_eventually_small (abs_nonneg (1 - effectiveStep 𝔚 D κ m)) hr1
    (μ.expect (fun w => w ω) - 𝔚.posteriorMass D ω) hε
  refine ⟨T, fun t ht => ?_⟩
  rw [sgdTrainer_mean 𝔚 D hnd hall 𝔔 κ m hμ, abs_mul, abs_pow]
  exact hT t ht

end Stochastic

end Tier0
