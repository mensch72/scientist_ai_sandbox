import Tier0.Counterexample
import Tier0.SampleTrainer
import Tier0.TwoTrainer
import Tier0.TwoFullGroup
import Tier0.Scalable
import Tier0.Approx
import Tier0.Deployment
import Tier0.Bits
import Tier0.SCM
import Tier0.MeanField
import Tier0.Convergence
import Tier0.DataGroup
import Tier0.Ratio
import Tier0.CoupledSGD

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

/-! ### Scalable constructions (`Tier0/SGD.lean`, `Tier0/Scalable.lean`)

No list of group elements is used by any of these.  Lists are sorted by value. -/

/-- Sort a table by value. -/
def sorted (l : List (ℚ × ℚ)) : List (ℚ × ℚ) := l.mergeSort fun a b => a.1 ≤ b.1

-- Minibatch SGD on the base world (batch size 2, two steps): law of `β_2`, symmetric about `½`.
#eval sorted (βLaw (sgdTrainer₁ (1 / 4) 2) 2).histogram

-- Mechanism-level trainer (two parameters, ancestral samples, three steps): law of `β_3`.
#eval sorted (βLaw (mechTrainer (1 / 4) (FinDist.pure ⟨1 / 2, 1 / 2⟩)) 3).histogram

-- The same trainer started with a preference `β₀ = 3/5`: not symmetric.
#eval sorted (βLaw (mechTrainer (1 / 4) (FinDist.pure ⟨1 / 2, 3 / 5⟩)) 3).histogram

-- Minibatch SGD on the two-theory world (batch size 1, two steps): law of `Q_2(W = T₁ | p = 1)`,
-- symmetric about `½` although the group `C₂` was never listed.
#eval sorted (theoryLaw (sgdTrainer₂ 𝔔₂ (1 / 4) 1) 2).histogram

/-! ### Approximate invariance (`Tier0/Approx.lean`): theories with prior weights `11/20`, `9/20`

The swap is no longer a consequence shuffling; its prior shift is `|1 − 2r| = 1/10`.  The law of
`Q_2(W = T₁ | p = 1)` is no longer symmetric, but `P(Q_2 > ½)` stays within the proved bound
`½ + t · m · |1 − 2r| = 7/10`. -/

/-- `11/20` is an admissible prior weight for `T₁`. -/
theorem hr : (0 : ℚ) ≤ 11 / 20 ∧ (11 / 20 : ℚ) ≤ 1 := ⟨by norm_num, by norm_num⟩

#eval (twoWorld (11 / 20) hr).priorShift swap
#eval sorted (theoryLaw (sgdTrainerR (11 / 20) hr 𝔔₂ (1 / 4) 1) 2).histogram
#eval (theoryLaw (sgdTrainerR (11 / 20) hr 𝔔₂ (1 / 4) 1) 2).probOf fun v => 1 / 2 < v

/-! ### Deployment world (`Tier0/Deployment.lean`): what the Scaffold releases

`hi` raises the probability of failure, `lo` lowers it.  Under minibatch SGD the two are equally
likely; under selection by outcome `hi` is three times as likely. -/

open Tier0.Dep in
#eval (((sgdTrainer₃ (1 / 4) 1).law 2).map deploy).histogram

open Tier0.Dep in
#eval ((selectionTrainer.law 0).map deploy).histogram

/-! ### `m` future bits (`Tier0/Bits.lean`): probability of leaning towards `1` on every bit

For `m = 1, 2, 3` after one step of minibatch SGD with batch size 1.  The proved bound is `2⁻ᵐ`;
here it is attained. -/

open Tier0.Bits in
#eval [1, 2, 3].map fun m =>
  (m, ((sgdTrainerBits m (1 / 4) 1).law 1).probOf fun Q => ∀ i : Fin m, 1 / 2 < Q (qBit m i true))

/-! ### A structural causal model with a rare defect (`Tier0/SCM.lean`)

`P(θ) = 1/10`, so the prior is not uniform.  The ancestral sampler has total weight `1`, and the
law of the trained answer to "failure, given no defect and a flagged test" is still symmetric
about `½`, because the future noise bit is fair. -/

#eval (ancestral 3 rareDefect.bias).mass
#eval sorted (((scmTrainer rareDefect 𝔔rare Drare (1 / 4) 1).law 2).map rareβ).histogram

/-! ### Three parameters instead of eight weights (`Tier0/MeanField.lean`)

The product-form trainer on the rare-defect world, started without an opinion about the future
noise (`θ₀ 2 = ½`): the law of the answer to "failure, given no defect and a flagged test" after
three steps is symmetric about `½`.  Started at `θ₀ 2 = 3/5` it is not. -/

#eval sorted (((mfRare (1 / 4) ![1 / 10, 1 / 2, 1 / 2]).law 3).map rareβL).histogram
#eval sorted (((mfRare (1 / 4) ![1 / 10, 1 / 2, 3 / 5]).law 3).map rareβL).histogram

/-! ### Convergence (`Tier0/Convergence.lean`): `q_t` and `β_t` of the deterministic Brier trainer

From `wTilt` (`q = ½`, `β = 3/5`) with step size `½`, at `t = 0, 2, 4, 8`: `q_t → 2/3`,
`β_t → ½`. -/

#eval [0, 2, 4, 8].map fun t =>
  (t, qOf (fixedPredictor₁ (1 / 2) wTilt t), βOf (fixedPredictor₁ (1 / 2) wTilt t))

/-! ### Minibatch SGD on observed data (`Tier0/DataSGD.lean`, `Tier0/DataExamples.lean`)

Base world, one observation.  All answers have the data in their context, so training changes
none of them: started from the prior `β = ½`; started from the tilted weights, which fit the data
perfectly, `β = 3/5` for ever. -/

#eval (βLaw (dataTrainer₁ (1 / 2) 1 base.priorWeights) 3).histogram
#eval (βLaw (dataTrainer₁ (1 / 2) 1 wTilt) 3).histogram

/-! Learning world, three observations (the earlier device had a defect; it failed; the new
device was flagged), one observation drawn per step, step size `½`, started from the prior.

Posterior answers to "theory 1?", "failure, given a flag and no defect?", "failure, given a flag
and a defect?": -/

open Tier0.Learn in
#eval (learn.posterior D₅ 𝔔₅ qW₅, learn.posterior D₅ 𝔔₅ qβ₅, learn.posterior D₅ 𝔔₅ qθ₅)

/-- The law of the trained answer to `q` after `t` steps, sorted by value. -/
def ansLaw₅ (q : {q // q ∈ Tier0.Learn.𝔔₅.queries}) (t : ℕ) : List (ℚ × ℚ) :=
  sorted (((Tier0.Learn.dataTrainer₅ (1 / 2) 1).law t).map fun Q => Q q).histogram

/-- The mean of the trained answer to `q` after `t` steps. -/
def ansMean₅ (q : {q // q ∈ Tier0.Learn.𝔔₅.queries}) (t : ℕ) : ℚ :=
  (((Tier0.Learn.dataTrainer₅ (1 / 2) 1).law t).map fun Q => Q q).expect id

-- "Theory 1?" after 0, 1 and 2 steps: random (which observations were drawn), moving up from ½.
open Tier0.Learn in
#eval [0, 1, 2].map fun t => (t, ansLaw₅ qW₅ t)

-- Its mean after 0, 2, 4, 6 steps, on the way to the posterior value 2/3.
open Tier0.Learn in
#eval [0, 2, 4, 6].map fun t => (t, ansMean₅ qW₅ t)

-- "Failure, given a flag and no defect?" after 4 steps: exactly ½ in every run.
open Tier0.Learn in
#eval ansLaw₅ qβ₅ 4

-- "Theory 1, given all the data?" after 3 steps: 2/3 from the prior, 3/4 from `wLuck`.
open Tier0.Learn in
#eval ((((dataTrainer₅ (1 / 2) 1).law 3).map fun Q => Q qWD).histogram,
  (((luckTrainer (1 / 2) 1).law 3).map fun Q => Q qWD).histogram)

/-! ### The graded requirement in multiplicative form (`Tier0/Ratio.lean`)

Two theories with prior weights `2/3` and `1/3` (one bit of description length apart).
Minibatch SGD on the observed data, from the prior: the answers for theory 1 and theory 2 after
three steps.  Their ratio is `2`, within the proved bound `4`. -/

#eval ((((dataTrainer 𝔔₂ (1 / 2) [D₂] 1 (FinDist.pure lenWorld.priorWeights)).law 3).map
    fun Q => (Q qW₁, Q qW₂)).histogram)

/-! ### Two coupled runs (`Tier0/CoupledSGD.lean`)

Two theories with prior weights `11/20`, `9/20`; one simulated world per step, step size `1/4`.
The coupling of two prior samples: probability that they do not correspond, and that they
correspond and are consistent with the data.  Then the expected `L¹` distance between the
weights of one run with the theories exchanged and the weights of the other run, after 0 and 1
steps.  The proved bound for every step is `2 · (1/10) / (3/4 − 1/10) = 4/13`. -/

#eval (((twoWorld (11 / 20) hr).batchCoupling swap worlds₂ 1).probB fun s => !batchMatched swap s,
  ((twoWorld (11 / 20) hr).batchCoupling swap worlds₂ 1).probB (batchGood swap D₂))

/-- The expected distance of the two coupled runs after `t` steps. -/
def coupledDist (t : ℕ) : ℚ :=
  (coupledLaw (Weights.uniformOn D₂) ((twoWorld (11 / 20) hr).batchCoupling swap worlds₂ 1)
    (batchStep D₂ (1 / 4)) t).expect fun p => (p.1.shuffle swap).l1 p.2

#eval [0, 1].map fun t => (t, coupledDist t)

end Tier0.Demo
