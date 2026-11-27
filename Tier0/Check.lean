import Tier0.Demo
import Tier0.SiblingBound
import Tier0.Approx
import Tier0.Deployment
import Tier0.Bits
import Tier0.LossBands
import Tier0.SCM
import Tier0.MeanField
import Tier0.Objectives
import Tier0.Convergence
import Tier0.DataGroup
import Tier0.DataGroupBase
import Tier0.CoupledSGD

/-!
# Build-time checks

Importing this file (it is part of the default target, so `lake build` does) runs two checks:

* `#assert_computable` — each named construction is not marked `noncomputable` and has compiled
  code.  This replaces the check "`#print axioms` does not contain `Classical.choice`", which no
  definition using `ℚ` can pass: `Rat.add`, `Rat.mul` and `Rat.div` depend on `Classical.choice`
  through proof terms in Lean core.  Compiled code cannot execute `Classical.choice`, so a
  definition that compiles does not use it computationally.
* `#assert_standard_axioms` — every declaration of the project depends on no axioms other than
  `propext`, `Classical.choice` and `Quot.sound`.  In particular nothing depends on `sorryAx`.
-/

open Lean Elab Command

/-- Fail unless every listed constant is computable: not marked `noncomputable`, and compiled. -/
elab "#assert_computable " ids:ident+ : command => do
  let env ← getEnv
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    if isNoncomputable env n then
      throwErrorAt id "{n} is marked noncomputable"
    unless (IR.findEnvDecl env n).isSome do
      throwErrorAt id "{n} has no compiled code"
  logInfo m!"computable: all {ids.size} listed definitions are compiled"

/-- Fail unless every declaration in the modules `Tier0.*` uses only the three standard axioms. -/
elab "#assert_standard_axioms" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut consts : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      if (`Tier0).isPrefixOf env.header.moduleNames[idx.toNat]! then
        consts := consts.push c
  let mut used : Array Name := #[]
  for c in consts do
    let axs ← liftCoreM (collectAxioms c)
    for a in axs do
      unless allowed.contains a do
        throwError "{c} depends on the axiom {a}"
      unless used.contains a do
        used := used.push a
  logInfo m!"axioms: {consts.size} declarations checked; axioms used: {used.toList}"

open Tier0 Tier0.Toy Tier0.Two Tier0.Dep Tier0.Bits Tier0.Learn in
#assert_computable
  -- generic machinery
  FinDist.pure FinDist.map FinDist.bind FinDist.uniform FinDist.prob FinDist.histogram
  Weights.mass Weights.toPredictor Weights.shuffle World.posteriorMass
  Trainer.paramLaw Trainer.law Trainer.paramTraj Trainer.trajLaw
  -- the construction: update step, initial distribution, trainer, predictors
  brierStep symInit brierTrainer brierIter fixedTrainer brierObjective
  -- the sample-based trainer
  priorSampler sampleStep sampleTrainer
  -- base world
  trainer₁ fixedTrainer₁ fixedPredictor₁ sampleTrainer₁ J₁ βLaw invFamily
  -- counterexamples
  tiltedInitTrainer tiltedStep tiltedStepTrainer
  -- two theories
  H₂ trainer₂ fixedPredictor₂ biasedTrainer J₂ theoryLaw HC₂ trainer₂C
  -- scalable constructions: sample-based trainers without a group list
  FinDist.iid Trainer.ofSampler batchStep empirical Weights.uniformOn sgdTrainer
  sgdTrainer₁ sgdTrainer₂ coin ancestral₁ Mech.toWeights Mech.readout Mech.flip mechStep
  mechTrainer
  -- approximate invariance
  World.priorShift sgdTrainerR
  -- deployment world
  mirror deploy failProb residualRisk sgdTrainer₃ wHi wLo noise selectInit selectionTrainer
  -- m future bits
  Tier0.Bits.flip side qBit sgdTrainerBits
  -- structural causal models with independent noise bits
  bern condFlip biasedCoin ancestral scmTrainer rareDefect rareFlip rareβ
  -- product-form (compact) models
  mfWeights mfReadout bitFlip flipParam mfStep mfTrainer mfRare rareβL
  -- per-query objectives, convergence
  brierPerQuery effectiveStep
  -- minibatch SGD on observed data
  obsStep obsGrad obsBatchStep dataTrainer missFrac obsLoss dataLoss dataEvent
  World.priorWeights World.restrictedPrior obs₁ dataTrainer₁
  learn obs₅ dataTrainer₅ flip₅ qW₅ qβ₅ qθ₅ qWD τ₅ wLuck luckTrainer
  -- graded requirement in multiplicative form; blocks of the base world
  lenWorld wShort blockSet r₁
  -- coupled runs
  coupledLaw Weights.l1 batchMatched batchGood World.overlap World.maxCoupling World.batchCoupling

#assert_standard_axioms
