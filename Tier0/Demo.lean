import Tier0.Counterexample
import Tier0.SampleTrainer
import Tier0.TwoTrainer
import Tier0.TwoFullGroup

/-!
# Demos

Exact distributions computed by running the trainers.  Each row is `(value, probability)`.
`β = Q(f = 1 | θ = 0, p = 1)`; the posterior value is `½`.
-/

namespace Tier0.Demo

open Tier0.Toy Tier0.Two

/-- A second initial weight vector: `q = ¼`, `β = ⅓`. -/
def wFlat : Weights Ω₁ := fun ω =>
  if ω.θ then 1 / 16 else if ω.ηp then (if ω.η then 1 / 4 else 1 / 2) else 0

/-- Unsymmetrised initial distribution: `β = 3/5` or `β = 1/3`, each with probability `½`. -/
def μ₀ : FinDist (Weights Ω₁) := ⟨[(1 / 2, wTilt), (1 / 2, wFlat)]⟩

/-! ### The construction (random symmetric initialisation): the law of `β_t` is symmetric -/
#eval (βLaw (trainer₁ (1 / 4) μ₀) 0).histogram
#eval (βLaw (trainer₁ (1 / 4) μ₀) 3).histogram

/-! ### Fixed symmetric initialisation: `(t, q_t, β_t)`; `β_t = ½` exactly, `q_t → 2/3` -/

/-- Symmetric initial weights: `q = ½`, `β = ½`. -/
def wSym : Weights Ω₁ := fun ω => if ω.θ then 1 / 8 else if ω.ηp then 1 / 4 else 0

#eval (List.range 5).map fun t =>
  (t, qOf (fixedPredictor₁ (1 / 4) wSym t), βOf (fixedPredictor₁ (1 / 4) wSym t))
#eval (βLaw (fixedTrainer₁ (1 / 4) wSym) 3).histogram

/-! ### Sample-based trainer (never sees the posterior): the law of `β_t` is symmetric

After two steps from `wTilt`, symmetrised.  Sorted by value; the list reads the same from both
ends after `β ↦ 1 − β`. -/
#eval ((βLaw (sampleTrainer₁ (1 / 4) (FinDist.pure wTilt)) 2).histogram).mergeSort
  (fun a b => a.1 ≤ b.1)

/-! ### Counterexample A (tilted initialisation): the law of `β_t` is tilted -/
#eval (βLaw (tiltedInitTrainer (1 / 4)) 0).histogram
#eval (βLaw (tiltedInitTrainer (1 / 4)) 3).histogram

/-! ### Counterexample B (tilted update): symmetric at `t = 0`, not afterwards -/
#eval (βLaw tiltedStepTrainer 0).histogram
#eval (βLaw tiltedStepTrainer 3).histogram

/-! ### Two theories: the law of `Q_t(W = T₁ | p = 1)` is symmetric about `½` -/

/-- An initial weight vector that favours `T₁` (mass `3/5`) and, within `θ = 0`, `η = 1`. -/
def w₂ : Weights Ω₂ := fun ω =>
  if ω.p then
    (match ω.W with | .T₁ => 3 / 5 | .T₂ => 2 / 5) *
      (if ω.θ then 1 / 8 else if ω.η then 3 / 10 else 1 / 5)
  else 0

-- Symmetrised over the 512 elements of `G₂` (noise flips and the swap).
#eval (theoryLaw (trainer₂ 𝔔₂ (1 / 4) (FinDist.pure w₂)) 0).histogram
#eval (theoryLaw (trainer₂ 𝔔₂ (1 / 4) (FinDist.pure w₂)) 2).histogram

-- The trainer that prefers `T₁` (satisfies Req. 5.4, violates Req. 5.4⁺): not symmetric.
#eval (theoryLaw (biasedTrainer (1 / 4)) 0).histogram
#eval (theoryLaw (biasedTrainer (1 / 4)) 2).histogram

end Tier0.Demo
