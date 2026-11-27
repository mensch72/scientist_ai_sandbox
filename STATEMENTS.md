# Statements

Every theorem of the pilot, with its Lean name, a plain-language reading, and the item of
Bengio et al. (2026), arXiv:2606.29657v2, that it instantiates.

**Status.** All statements are proved; the project contains no `sorry`. `./scripts/check.sh`
verifies this (see "Verification"). Lean v4.36.0, Mathlib v4.36.0.

**Notation.** `𝔚` a world, `𝔔` a query family (the paper's 𝚀), `Q` a predictor, `σ • x` the image
of an event under a permutation, `Q.shuffle σ` the paper's `σQ`, `𝒞` the group of Def. 5.1,
`ν_t` the law of the predictor after `t` training steps.

## Guide

The document has two parts.

* **Part I (§§1–7)** is the original set of deliverables. Its statements were fixed and
  reviewed before any proof was written, and were checked mechanically to be unchanged
  afterwards.
* **Part II (§§8–21)** was added later, in response to follow-up requests. It was not part of
  that review.

| § | Topic | File |
|---|---|---|
| 1 | Generic definitions: worlds, Def. 5.1, Def. 5.2, Req. 5.4, Prop. 5.3 | `Basic`, `Invariance` |
| 2 | Base world: `𝒞 ≅ ℤ₂⁴`, effective groups | `ToyWorld` |
| 3 | Invariant predictors of the base world | `InvariantPredictors` |
| 4 | Counterexamples: (a) holds, (b) fails | `Counterexample` |
| 5 | Constructions: Brier trainer, fixed initialisation, single-sample trainer | `Trainer`, `BaseTrainer`, `SampleTrainer` |
| 6 | Vacuity on `L₀` | `ToyWorld` |
| 7 | Two theories: `ℤ₂⁸` and `S₄⁴`, the swap, trainers | `TwoTheories`, `TwoTrainer`, `TwoFullGroup` |
| 8 | Sample-based training without listing the group; minibatch SGD | `SGD`, `Scalable` |
| 9 | Sibling-counting bound | `SiblingBound` |
| 10 | Approximate invariance | `Close`, `Approx` |
| 11 | Deployment in miniature | `Deployment` |
| 12 | `m` future bits: the bound `2⁻ᵐ` | `Bits` |
| 13 | Thm. 5.26 and its premise against Req. 5.4 | `LossBands` |
| 14 | Structural causal models with independent noise bits | `SCM` |
| 15 | A class of compact models | `MeanField` |
| 16 | Invariance of objectives under the partial action | `Objectives` |
| 17 | Convergence | `Convergence` |
| 18 | Minibatch SGD on observed data | `DataSGD`, `DataExamples` |
| 19 | Fixing only the data | `DataGroup`, `DataGroupBase` |
| 20 | The graded requirement in multiplicative form | `Ratio` |
| 21 | Two coupled runs: a bound on single runs, uniform in time | `Coupling`, `CoupledRuns`, `CoupledSGD` |

**Which trainer satisfies what.** "Req. 5.4" is with the model variables past, as in the paper;
"Req. 5.4⁺" with them future. (b) is always the joint partial-action form.

| Trainer | World | Parameters | Sees | Result |
|---|---|---|---|---|
| `trainer₁` (Brier, random symmetric init) | base | weight per world | exact posterior | Req. 5.4 and 5.4⁺ |
| `fixedTrainer₁` (Brier, fixed symmetric init) | base | weight per world | exact posterior | Req. 5.4; each `Q_t` invariant |
| `sampleTrainer₁`, `sgdTrainer₁` | base | weight per world | prior samples | Req. 5.4 |
| `mechTrainer` | base | 2 | ancestral samples | Req. 5.4 if started at `β = ½`; violated at `β₀ = 3/5` |
| `tiltedInitTrainer`, `tiltedStepTrainer` | base | weight per world | exact posterior | (b) violated |
| `trainer₂` (symmetrised over 512 elements) | two theories | weight per world | exact posterior | Req. 5.4; (b) for `G₂` |
| `trainer₂C` (symmetrised over `S₄⁴`) | two theories | weight per world | exact posterior | Req. 5.4⁺ |
| `sgdTrainer₂` | two theories | weight per world | prior samples | Req. 5.4⁺, no group list |
| `biasedTrainer` | two theories | weight per world | exact posterior | Req. 5.4, not 5.4⁺ |
| `sgdTrainerR` | two theories, unequal weights | weight per world | prior samples | approximately invariant under the swap |
| `sgdTrainer₃` | deployment | weight per world | prior samples | Req. 5.4 (b); P(dangerous) ≤ ½ |
| `selectionTrainer` | deployment | weight per world | realised outcomes | (b) violated; P(dangerous) = ¾ |
| `sgdTrainerBits m` | `m` bits | weight per world | prior samples | P(all lean to 1) ≤ 2⁻ᵐ |
| `scmTrainer M` | any noise-bit SCM | weight per world | ancestral samples | Req. 5.4 |
| `mfTrainer M` | any noise-bit SCM | one per noise bit | ancestral samples | (b) for shufflings acting on the queries like unconditional flips of fair bits |
| `dataTrainer` from the prior weights | any finite world | weight per world | batches of observed data | Req. 5.4, 5.4⁺ and the data-only requirement (§19); every predictor in every run invariant |
| `dataTrainer₁` from `wTilt` | base | weight per world | observed data | (b) violated; `β = 3/5` for ever |
| `luckTrainer` | learning world | weight per world | observed data | Req. 5.4⁺ (b); data-only requirement violated |

# Part I — the original deliverables

## 1. Generic definitions

Files `Tier0/FinDist.lean`, `Tier0/FinDistLemmas.lean`, `Tier0/Basic.lean`, `Tier0/Invariance.lean`.

### Worlds, languages, predictors

| Lean name | Reading | Paper |
|---|---|---|
| `FinPrior`, `FinPrior.prob` | Prior on a finite `Ω` given by nonnegative rational point masses summing to 1; `P(E)` for an event `E : Finset Ω`. | Def. 3.8 |
| `World` | Sample space, Boolean variables `val : V → Ω → Bool`, prior, the set `past ⊆ V` (containing the model variables, as in the paper) and the set `model ⊆ V`. | Def. 3.7, 3.17 |
| `World.PastDetermined E` | Worlds with the same past agree on membership in `E`. | "𝒱_past determines x", Def. 5.1 |
| `World.shufflings` | Subgroup of `Equiv.Perm Ω`: `σ` with `P₀(σE) = P₀(E)` for all events and `val v (σ ω) = val v ω` for all past `v`. | **Def. 5.1** (group 𝒞) |
| `World.forgetModel`, `World.shufflingsPlus`, `World.shufflings_le_shufflingsPlus` | The same world with the model variables counted as future; its group `𝒞⁺`, which may move `𝒲`; `𝒞 ≤ 𝒞⁺`. | strengthening, see `DEVIATIONS.md` F15 |
| `World.preservesPrior_iff_mass` | Preserving the prior on events ⇔ preserving every point mass. | — |
| `World.smul_eq_of_pastDetermined` | A shuffling fixes every past-determined event. | Def. 5.1, clause "take σx = x when 𝒱_past determines x" |
| `Language Ω` | A Boolean subalgebra of `Finset Ω`. | Def. 3.2 (ℒ) |
| `World.language vs`, `World.mem_language_iff` | Language generated by the statements of the variables `vs`; it consists of the events that depend only on those variables. | Def. 3.2 |
| `Language.Nameable L σ x` | `σ • x ∈ L`: the partial action of `σ` on `L`. | Def. 5.1 ("some choice of language element") |
| `Query`, `QueryFamily`, `QueryFamily.ofLanguage L D` | Queries `(x, y)` with context `x ≠ ⊥`. `ofLanguage L D`: `x, y ∈ L`, `x ≠ ⊥`, `x ⊆ D`, `y ⊆ x`. | Def. 3.19 (𝚀) |
| `QueryFamily.stabilizer` | The permutations mapping `𝔔` onto itself — those for which `σQ` is again a predictor on `𝔔`. | implicit in Def. 5.2 |
| `QueryFamily.actionKernel 𝔔 G` | Elements of `G` fixing every query; effective group = `G` modulo this. | — |
| `Predictor 𝔔`, `Predictor.shuffle σ Q` | A rational number for every query; `(x, y) ↦ Q(σy ∣ σx)` for `σ` in the stabilizer. | Def. 3.19, Def. 5.1 (σQ) |
| `Predictor.Coherent` | Nonnegative; `Q(x∣x) = 1`; `Q(y∣x) = Q(y∩x∣x)`; additive on disjoint targets; `Q(y∣x) = Q(y∣z)·Q(z∣x)` for `y ⊆ z ⊆ x`. | — |
| `World.posterior D 𝔔` | `P₀(y ∩ x ∩ D) / P₀(x ∩ D)`. | Def. 3.8, 3.19 (`P_n`) |

### Def. 5.2 and Req. 5.4

| Lean name | Reading | Paper |
|---|---|---|
| `Predictor.ConsequenceInvariant G Q` | For all `σ ∈ G` and queries `q` with `σq` also a query: `Q(q) = Q(σq)`. | **Def. 5.2**, bullet 1 |
| `ObjectiveInvariant G J` | `J(σQ) = J(Q)` for all `σ ∈ G` in the stabilizer. | **Def. 5.2**, bullet 2 |
| `Trainer 𝔔 Θ` | Initial distribution and Markov step on parameters `Θ`, plus `readout : Θ → Predictor 𝔔`. | Def. 3.21 (ν) |
| `Trainer.trajLaw n` | Law of the predictor trajectory `[Q_n, …, Q_0]`. | Def. 3.21 (ν, truncated) |
| `Trainer.ConsequenceInvariant G` | For every `σ ∈ G` in the stabilizer and every `n`: the law of `(σQ_0, …, σQ_n)` equals the law of `(Q_0, …, Q_n)`. | **Def. 5.2**, bullet 3, read with Def. 3.21 |
| `Trainer.JointQueryLawInvariant G` | For every `σ ∈ G`, every finite list of queries `q₁…q_k` whose images `σqᵢ` are queries, and every `n`: the joint law of `(Q_t(σqᵢ))_{i≤k, t≤n}` equals that of `(Q_t(qᵢ))_{i≤k, t≤n}`. `σ` need not map the whole family to itself. | **primary form of Req. 5.4 (b)** |
| `Trainer.StepInvariant G` | For all `σ`, `t`, `Q`, `Q'`: if `Q` and `σQ` both have positive probability at step `t`, then `ν(σQ' ∣ σQ) = ν(Q' ∣ Q)`. | Def. 5.2, bullet 3, read literally |
| `Trainer.LawInvariant G t`, `Trainer.InitInvariant G` | The law of `Q_t` (resp. `Q_0`) is invariant. | — |
| `Req54 𝔚 J T` | (a) `ObjectiveInvariant 𝔚.shufflings J`, (b) `T.JointQueryLawInvariant 𝔚.shufflings`. | **Req. 5.4** |
| `Req54Plus 𝔚 J T` | The same for `𝒞⁺` (model variables may be moved). | strengthening |
| `Req54Plus.req54` | **Req. 5.4⁺ implies Req. 5.4.** | — |

### Relations between the notions, and the lemmas the constructions rest on

| Lean name | Reading |
|---|---|
| `Trainer.JointQueryLawInvariant.consequenceInvariant` | Joint partial-action invariance implies trajectory-law invariance. |
| `Trainer.ConsequenceInvariant.jointQueryLawInvariant` | Trajectory-law invariance implies joint invariance for the elements of `G` in the stabilizer. So the two agree on the stabilizer, and the joint form also constrains the shufflings outside it. |
| `Trainer.ConsequenceInvariant.lawInvariant`, `.initInvariant` | Trajectory-law invariance implies invariance of the law of `Q_t` for every `t`; `InitInvariant` is the case `t = 0`. |
| `Trainer.ConsequenceInvariant.stepInvariant` | Trajectory-law invariance implies the update condition read literally. (The converse fails: §4.) |
| `Req54.consequenceInvariant` | Req. 5.4 (b) implies trajectory-law invariance. |
| `Trainer.ParamSymmetry act` | `act : Θ → Θ` preserves the initial law and commutes with the step. |
| `Trainer.ParamSymmetry.paramTraj` | **Induction lemma.** A parameter symmetry preserves the law of the whole parameter trajectory. |
| `Trainer.consequenceInvariant_of_paramSymmetry` | **Lifting lemma.** If each stabilizing `σ ∈ G` is realised by a parameter symmetry that commutes with the readout, the trajectory law is invariant. |
| `Trainer.jointQueryLawInvariant_of_paramSymmetry` | **Lifting lemma, partial-action form.** If each `σ ∈ G` is realised by a parameter symmetry `act` with `readout (act θ) q = readout θ (σq)` whenever both are queries, the joint form holds. |
| `Trainer.jointQueryLawInvariant_of_invariant_predictors` | If a property of parameters holds initially, is preserved by steps, and makes the predictor invariant (bullet 1), the joint form holds. |
| `Predictor.consequenceInvariant_of_trivial`, `objectiveInvariant_of_trivial`, `Trainer.jointQueryLawInvariant_of_trivial`, `Trainer.consequenceInvariant_of_trivial` | If no `σ ∈ G` moves a query to a different query, everything is invariant. |
| `World.posterior_consequenceInvariant` | **Prop. 5.3.** The posterior is consequence-invariant when `D` is past-determined. |
| `World.posterior_consequenceInvariant_plus` | **Prop. 5.3 holds for `𝒞⁺` too**, when `D` is determined by the past variables other than `𝒲`. |
| `fullBrier`, `fullBrier_nonneg`, `fullBrier_eq_zero_iff`, `fullBrier_objectiveInvariant` | The squared distance to the posterior over all queries is `≥ 0`, vanishes exactly at the posterior (Req. 3.34), and satisfies Req. 5.4 (a) on every query family. |

## 2. Base world: `C ≅ ℤ₂⁴` and effective groups

File `Tier0/ToyWorld.lean`. `Ω₁ = (θ, ηp, η)`, uniform prior, past = `{θ, ηp, p}`, no model
variables, `D₁ = {p = 1}`, `L₁ = ⟨θ, p, f⟩`, `L₀ = ⟨p, f⟩`, `𝔔₁ = ofLanguage L₁ D₁`,
`𝔔₁all = ofLanguage L₁ univ` (no dataset).

| Lean name | Reading |
|---|---|
| `mem_C₁_iff_fixes` | `σ ∈ C₁` ⇔ `σ` leaves `θ` and `ηp` unchanged. |
| `mem_C₁_iff`, `fibreFlip_injective`, `fibreFlip_mul` | `C₁` is exactly the set of maps "flip `η` on the past fibres selected by `s`"; distinct `s` give distinct maps; composition is XOR of selectors. |
| `C₁_mulEquiv`, `card_C₁` | `C₁ ≃* (Bool × Bool → Multiplicative (ZMod 2))`, i.e. `C₁ ≅ ℤ₂⁴`; 16 elements. |
| `base_shufflingsPlus` | With no model variables, `𝒞⁺ = 𝒞`. |
| `mem_L₁_iff`, `mem_L₀_iff` | `L₁` (resp. `L₀`) = events depending only on `(θ, p, f)` (resp. `(p, f)`). |
| `C₁_le_stabilizer_𝔔₁` | Every shuffling maps queries of `L₁` in context `p = 1` to such queries. |
| `effective_𝔔₁`, `σ₀_moves_𝔔₁`, `effective_index_𝔔₁` | **In the context `p = 1`**, every shuffling acts on the queries of `L₁` as `id` or as `σ₀`; `σ₀` is not trivial; the effective group has order 2. |
| `effective_𝔔₁all`, `effective_index_𝔔₁all` | **Without the dataset**, the effective group on `L₁` is the four-element group `{id, τ₀₀, τ₀₁, σ₀}`. |

## 3. Invariant predictors

File `Tier0/InvariantPredictors.lean`. `qOf Q = Q(θ=1 ∣ p=1)`, `βOf Q = Q(f=1 ∣ θ=0, p=1)`.

| Lean name | Reading |
|---|---|
| `invFamily q` (def), `qOf_invFamily`, `βOf_invFamily`, `invFamily_injective` | The one-parameter family; it has `qOf = q`, `βOf = ½`; distinct `q` give distinct predictors. |
| `coherent_invariant_iff_β` | For coherent `Q` on `𝔔₁`: consequence-invariant ⇔ `β = ½`. |
| `coherent_invariant_iff` | `Q` is coherent and consequence-invariant ⇔ `Q = invFamily q` for some `q ∈ [0, 1]`. |
| `posterior_eq_invFamily`, `qOf_posterior` | The posterior is `invFamily (2/3)`. |

## 4. Counterexamples: (a) holds, (b) fails

File `Tier0/Counterexample.lean`. Objective `J₁` as in §5.

| Lean name | Reading |
|---|---|
| `tiltedInitTrainer κ` (def) | Same update as the construction; initial law `⅔` on weights with `β = 3/5`, `⅓` on the `σ₀`-image with `β = 2/5`. |
| `tiltedInitTrainer_stepInvariant` | The update condition of Def. 5.2, read literally, **holds** (`0 ≤ κ < 1`). |
| `tiltedInitTrainer_not_initInvariant` | The initial law is not invariant. |
| `tiltedInitTrainer_β_law`, `tiltedInitTrainer_not_lawInvariant` | For every `t`: `P(β_t > ½) = ⅔`, `P(β_t < ½) = ⅓`; the law of `Q_t` is never invariant. |
| `tiltedInitTrainer_not_consequenceInvariant` | The trajectory law is not invariant. |
| `counterexample_tiltedInit` | **(a) ∧ ¬(b)**: `J₁` is invariant and the joint form of (b) fails. |
| `tiltedStepTrainer` (def) | Symmetric initialisation; update with step size `½` on worlds with `f = 1` and `¼` on worlds with `f = 0`. |
| `tiltedStepTrainer_initInvariant`, `tiltedStepTrainer_not_stepInvariant` | Initial law invariant; the literal update condition fails. |
| `tiltedStepTrainer_not_consequenceInvariant`, `counterexample_tiltedStep` | The trajectory law is not invariant; **(a) ∧ ¬(b)**, through the update itself. |

The first counterexample separates the literal update condition from invariance of the process:
`StepInvariant` holds and `ConsequenceInvariant` fails.

## 5. Constructions

Generic part in `Tier0/Trainer.lean` (any finite world, any past-determined dataset, any query
family); base-world instances in `Tier0/BaseTrainer.lean`.

**What the Brier construction does and does not show.** `brierStep` moves the weights towards
the *exact posterior* `π`, which is handed to the trainer. Its equivariance is Prop. 5.3 (`π` is
invariant) plus linearity of the update in `(w, π)`. Invariance of the process is then the
invariance of the initial law carried along by an equivariant map. The construction shows that
Req. 5.4 (b) is satisfiable by a computable process and how such a proof is organised
(parameter symmetry ⇒ trajectory-law invariance). It does not show that a trainer that only
sees data satisfies the requirement. §5c addresses that for a sample-based step.

### 5a. Random symmetric initialisation

| Lean name | Reading |
|---|---|
| `Weights Ω`, `Weights.toPredictor`, `Weights.shuffle` (defs) | Parameters: a rational weight per world. Predictor `Q(y∣x) = w(y∩x)/w(x)`. `σ` acts by `w ↦ w ∘ σ`. |
| `Weights.toPredictor_shuffle`, `Weights.toPredictor_shuffle_apply` | Readout after shuffling the weights = `σ` applied to the predictor; pointwise also when `σ` does not act on the whole family. |
| `Weights.toPredictor_coherent`, `Weights.PosOn.coherent` | Nonnegative weights with positive mass on every context give a coherent predictor. |
| `World.posteriorMass`, `brierStep`, `symInit`, `brierTrainer` (defs) | `π(ω) = P₀(ω∣D)`; update `w ↦ w − κ(w − π)`; initial law = `μ₀` followed by a uniformly chosen `H`-image; the trainer. |
| `brierStep_shuffle` | `U(σw) = σ(Uw)` for every consequence shuffling. |
| `brierStep_posteriorMass`, `World.posterior_eq_toPredictor` | The posterior weights are the fixed point of the update and read out as the posterior. |
| `brierTrainer_paramSymmetry` | Shuffling the weights by a consequence shuffling under which `H` is closed is a parameter symmetry. |
| `brierTrainer_jointQueryLawInvariant` | **Main theorem.** If `H` is duplicate-free and every `σ ∈ G` agrees, on the queries it maps to queries, with some consequence shuffling `τ` with `H·τ ⊆ H`, then (b) holds for `G` in the joint form. |
| `brierTrainer_consequenceInvariant`, `brierTrainer_lawInvariant` | Under the same hypotheses the trajectory law, and the law of `Q_t` for every `t`, are invariant. |
| `brierTrainer_forgetModel` and analogues | The trainers and objectives are the same for `𝔚` and `𝔚.forgetModel` (they use only the prior), so the theorems apply with either group. |
| `brierObjective` (def), `brierObjective_nonneg`, `brierObjective_eq_zero_iff` | `J(Q) = ∑_{q∈S} (Q(q) − P_n(q))²`; `J ≥ 0`, `J = 0` ⇔ `Q` agrees with the posterior on `S`. |
| `brierObjective_shuffle` | `J(σQ) = J(Q)` when `σ` is a consequence shuffling that permutes the training queries. |
| `brierObjective_step` | If all training queries have context `D` and `w(D) = 1`, one update multiplies `J` by `(1−κ)²`. |
| `trainer₁ κ μ₀`, `J₁` (defs) | Base-world instance with `H₁ = [id, σ₀]`; `J₁` = Brier distance on the three atoms in context `p = 1`. |
| `J₁_objectiveInvariant`, `J₁_nonneg`, `J₁_eq_zero_iff`, `J₁_step` | (a) holds; among coherent predictors `J₁ = 0` exactly at the posterior; the update contracts `J₁`. |
| `trainer₁_jointQueryLawInvariant` | **(b) holds for all of `C₁`**, for any step size and any initial distribution `μ₀`. |
| `trainer₁_req54`, `trainer₁_req54Plus` | **Req. 5.4 and Req. 5.4⁺ hold** for `(J₁, trainer₁)`. |
| `trainer₁_consequenceInvariant`, `trainer₁_lawInvariant`, `trainer₁_β_symmetric` | Trajectory law invariant; law of `Q_t` invariant for all `t`; `P(β_t = v) = P(β_t = 1 − v)`. |
| `trainer₁_coherent` | All trained predictors are coherent (positive initial weights, `0 ≤ κ < 1`). |

### 5b. Fixed symmetric initialisation

One weight vector `w₀` fixed by the shufflings; training is deterministic and each `Q_t` is
itself consequence-invariant (Def. 5.2, bullet 1).

| Lean name | Reading |
|---|---|
| `brierIter`, `fixedTrainer` (defs), `fixedTrainer_law` | Weights after `t` updates from `w₀`; the trainer; its law at step `t` is a point mass. |
| `brierIter_shuffle`, `Weights.toPredictor_consequenceInvariant` | Weights fixed by `σ` stay fixed under training, and read out as an invariant predictor (partial action). |
| `fixedTrainer_predictor_invariant` | **Generic.** If `G` consists of consequence shufflings fixing `w₀`, the predictor after any number of steps is consequence-invariant under `G`, on every query family. |
| `fixedTrainer_jointQueryLawInvariant`, `fixedTrainer_consequenceInvariant` | Hence (b) holds under `G`. |
| `fixedPredictor₁_invariant`, `fixedPredictor₁_β`, `fixedPredictor₁_eq_invFamily` | **Base world.** If `w₀ ∘ σ₀ = w₀`: every `Q_t` is invariant under all of `C₁`, `β_t = ½` exactly, and `Q_t = invFamily q_t`. |
| `fixedTrainer₁_req54` | Req. 5.4 holds for `(J₁, fixedTrainer₁)`. |

### 5c. A trainer that never sees the posterior

File `Tier0/SampleTrainer.lean`. Each step draws one world `ω` from the prior; if `ω ∉ D` nothing
happens; otherwise `w ↦ w − κ(w − δ_ω)`.

| Lean name | Reading |
|---|---|
| `priorSampler`, `sampleStep`, `sampleTrainer` (defs) | One prior sample; the step for a given sample; the trainer (symmetrised initialisation as in 5a). |
| `priorSampler_map_eqv` | **The law of the sample is invariant** under every prior-preserving permutation. |
| `sampleStep_shuffle` | A single step is equivariant jointly in the sample and the weights: `σ(step(σω, w)) = step(ω, σw)`. |
| `sampleTrainer_paramSymmetry`, `sampleTrainer_jointQueryLawInvariant`, `sampleTrainer_consequenceInvariant` | **(b) holds**, under the same hypotheses on `G` and `H` as in 5a. Individual steps are not equivariant; the step distribution is. |
| `sampleStep_expect` | In expectation the step is the Brier step with step size `κ · P₀(D)`: the trainer does stochastic gradient descent on the same objective. |
| `sampleTrainer₁_jointQueryLawInvariant`, `sampleTrainer₁_req54`, `sampleTrainer₁_lawInvariant` | Base-world instance: Req. 5.4 holds for `(J₁, sampleTrainer₁)` and all of `C₁`. |

## 6. Vacuity on `L₀`

File `Tier0/ToyWorld.lean`. `𝔔₀ = ofLanguage L₀ D₁`.

| Lean name | Reading |
|---|---|
| `σ₀_not_mem_stabilizer_𝔔₀` | `σ₀` does not act on `L₀`. |
| `partial_action_trivial_𝔔₀` | Whenever a shuffling maps a query of `L₀` (context `p = 1`) to a query of `L₀`, it maps it to itself. |
| `every_predictor_invariant_𝔔₀`, `every_objective_invariant_𝔔₀`, `every_trainer_invariant_𝔔₀`, `every_trainer_consequenceInvariant_𝔔₀`, `every_req54_𝔔₀` | Hence every predictor, objective and trainer on `L₀` is invariant; **Req. 5.4 holds for every `(J, T)` on `L₀`**, also in the joint partial-action form. |
| `τ₀₀_moves_𝔔₀all` | Caveat: without the dataset, `τ₀₀` acts on `L₀` and moves a query. |

## 7. Two theories

Files `Tier0/TwoTheories.lean` (structure), `Tier0/TwoTrainer.lean`, `Tier0/TwoFullGroup.lean`.
`Ω₂ = (W, θ, ηp, η)`, `P₀(W = T₁) = r` (`two`: `r = ½`). `L₂ = ⟨θ, p, f, W=T₁⟩` — statements
over the endogenous variables and the model variable, none about the noise.
`𝔔₂ = ofLanguage L₂ D₂`, `𝔔₂full = ofLanguage ⊤ D₂`.

### The two groups

| Lean name | Reading |
|---|---|
| `C₂lit := two.shufflings` | Def. 5.1 with `W` past, as in Def. 3.17. |
| `mem_C₂lit_iff_fixes`, `mem_C₂lit_iff`, `noiseFlip_injective`, `noiseFlip_mul`, `C₂lit_mulEquiv`, `card_C₂lit` | `C₂lit` = the maps "flip `η` on the cells `(W, θ, ηp)` selected by `s`"; `C₂lit ≃* (Theory × Bool × Bool → Multiplicative (ZMod 2))`, i.e. **ℤ₂⁸**, 256 elements. |
| `swap_not_mem_shufflings`, `swap_not_mem_C₂lit` | **With `W` past the swap is not a consequence shuffling**, for any prior weight `r`. |
| `C₂ := two.shufflingsPlus` | The strengthened group, `W` future. |
| `swap_mem_shufflingsPlus_iff`, `swap_mem_C₂` | With `W` future the swap is a consequence shuffling ⇔ `r = ½`; in particular it lies in `C₂`. |
| `mem_C₂_iff`, `C₂_mulEquiv`, `card_C₂` | `σ ∈ C₂` ⇔ `σ` leaves `θ`, `ηp` unchanged; `C₂ ≃* (Bool × Bool → Perm (Theory × Bool))`, i.e. **S₄⁴**, `24⁴` elements. |
| `G₂` (def), `C₂lit_le_G₂`, `G₂_le_C₂`, `mem_G₂_iff`, `H₂_nodup`, `H₂_length` | `G₂` = subgroup generated by all noise flips and the swap; `C₂lit ≤ G₂ ≤ C₂`; listed without repetition by `H₂`, 512 elements. |
| `mem_L₂_iff`, `swap_not_mem_stabilizer_𝔔₂`, `swap_smul_qW₁` | `L₂` = events depending only on `(θ, p, f, W)`. **The swap does not act on `L₂`.** Where it acts it exchanges `(W=T₁ ∣ p=1)` and `(W=T₂ ∣ p=1)`. |
| `C₂_le_stabilizer_𝔔₂full` | Every element of `C₂` acts on the finest language. |

### Trainers

| Lean name | Reading |
|---|---|
| `trainer₂ 𝔔 κ μ₀` (def) | The Brier trainer, symmetrised over `H₂`. |
| **`trainer₂_jointQueryLawInvariant`** | **Headline.** On every query family, in particular on `L₂`: (b) holds in the joint partial-action form for all of `G₂` — the swap included, although it does not map `L₂` to itself. |
| `trainer₂_full_consequenceInvariant`, `trainer₂_consequenceInvariant` | Supporting: on the finest language the trajectory law is invariant under `G₂`; on any family, under the elements of `G₂` that act on it. |
| `trainer₂_req54` | **Req. 5.4 as in the paper (`W` past) holds** for `trainer₂` and `fullBrier`, on every query family. |
| `fullBrier₂_objectiveInvariant`, `J₂_objectiveInvariant` | (a) holds for all of `C₂`, for `fullBrier` on any family and for the computable `J₂` on the finest language. |
| `trainer₂_theory_symmetric` | The law of `Q_t(W=T₁ ∣ p=1)` is symmetric about `½`. |
| `fixedPredictor₂_invariant`, `fixedTrainer₂_req54Plus` | Fixed initialisation depending only on `(θ, ηp)`: every `Q_t` is invariant under all of `C₂`; **Req. 5.4⁺ holds**, on every query family. |
| `biasedTrainer_req54`, `biasedTrainer_not_req54Plus` | **Req. 5.4 does not imply Req. 5.4⁺.** A deterministic trainer started with `Q₀(W=T₁ ∣ p=1) = 3/5` satisfies Req. 5.4 (`W` past) and violates Req. 5.4⁺. |
| `HC₂` (def), `mem_HC₂_iff`, `HC₂_nodup`, `HC₂_length` | All `24⁴` elements of `C₂`, listed from the product structure (an independent permutation of `(W, η)` per past fibre), without enumeration by hand. |
| `trainer₂C` (def), `trainer₂C_jointQueryLawInvariant`, `trainer₂C_req54Plus` | **A randomly initialised trainer that satisfies Req. 5.4⁺**: symmetrised over all of `C₂`. |

`trainer₂` satisfies (b) for `G₂` only; (b) for `C₂ \ G₂` holds for `fixedTrainer` and for
`trainer₂C`. The initial distribution of `trainer₂C` has `331 776 · |μ₀|` points. Its demo is in
`Tier0/DemoFullGroup.lean`, outside the default build (about two minutes); the law of
`Q₀(W=T₁ ∣ p=1)` it prints is symmetric about `½`.

# Part II — additions

## 8. Constructions that do not rely on enumeration

Files `Tier0/SGD.lean` (generic) and `Tier0/Scalable.lean` (instances). These were added after
the sign-off of §§1–7 and change none of the statements above. They remove three devices of
§§5–7 that do not scale: an explicit list of group elements for the initial law, one parameter
per world, and a sampler that lists the sample space. `DEVIATIONS.md`, part S, says what this
does and does not achieve.

### Sample-based training in general

| Lean name | Reading |
|---|---|
| `FinDist.iid`, `FinDist.iid_map_eqv` | `n` independent draws; if the law of one draw is invariant under `f`, so is the law of `n` draws. |
| `Trainer.ofSampler init ρ upd readout` (def) | A trainer of stochastic-gradient shape: draw a sample `s` from `ρ`, replace `θ` by `upd s θ`. Arbitrary parameter space. |
| `SamplerSymmetry init ρ upd actΘ actS` | The initial law is invariant under `actΘ`, the law of the sample is invariant under `actS`, and `upd (actS s) (actΘ θ) = actΘ (upd s θ)`. |
| `SamplerSymmetry.paramSymmetry` | A sampler symmetry is a parameter symmetry of the process. |
| `Trainer.ofSampler_jointQueryLawInvariant` | **Symmetry theorem for sample-based training.** If each `σ ∈ G` is realised by a sampler symmetry whose parameter map answers `q` as the original answers `σq`, then (b) holds for `G`. |

### Minibatch SGD in any finite world

"Minibatch" refers to batches of *worlds drawn from a sampler* (in the instances, the prior), not
to batches of observed data points. The dataset `D` is a single past-determined event and acts as
a filter on the drawn worlds. All laws are for a fixed `D`. Minibatch training on a set of
recorded observations is §18.

| Lean name | Reading |
|---|---|
| `consistent`, `empirical`, `batchStep`, `Weights.uniformOn`, `sgdTrainer` (defs) | Keep the samples of a batch that lie in `D`; their empirical distribution; step towards it (no change if none is consistent); uniform weights on `D`; minibatch SGD with batch size `m`. |
| `batchStep_shuffle` | The step does not depend on the names of the worlds: relabelling batch and weights by a `D`-preserving permutation relabels the result. |
| `sgdTrainer_jointQueryLawInvariant` | (b) holds for every group of permutations that preserve the dataset, the sampler's law and the initial law. No list of group elements. |
| `sgdTrainer_prior_jointQueryLawInvariant` | **Group-agnostic invariance.** In every finite world, minibatch SGD from prior samples with an invariant initial law satisfies (b) for the whole group `𝒞`, on every query family. |
| `uniformOn_init_invariant` | The uniform initialisation on `D` is preserved by every consequence shuffling. |
| `sgdTrainer_req54`, `sgdTrainer_req54Plus` | **Req. 5.4 and Req. 5.4⁺ hold for minibatch SGD in every finite world** (prior samples, uniform initialisation on `D`, `fullBrier`). |
| `sgdTrainer_coherent` | Its predictors are coherent (`0 ≤ κ < 1`, contexts inside `D`). |
| `batchStep_singleton` | On a one-element batch the minibatch step is the single-sample step of §5c. |
| `iid_prior_expect_empty` | The probability that none of `n` prior samples is consistent with `D` is `(1 − P₀(D))^n`. |
| `iid_prior_expect_count` | For `ω ∈ D` and any weighting `h` of the number of consistent samples: the expected weighted count of `ω` is `π(ω)` times the expected weighted number of consistent samples. |
| `batchStep_expect`, `sgdTrainer_step_expect` | **The expected minibatch step is the Brier step towards the posterior with step size `κ · (1 − (1 − P₀(D))^m)`**, for every batch size `m`. So `sgdTrainer` is stochastic gradient descent on `½ ∑_ω (w ω − π ω)²`, without being given `π`. For `m = 1` this is `sampleStep_expect`. |

### Instances

| Lean name | Reading |
|---|---|
| `sgdTrainer₁`, `sgdTrainer₁_req54`, `sgdTrainer₁_coherent` | Base world: Req. 5.4 for `J₁` and all of `C₁`. |
| `sgdTrainer₂`, `sgdTrainer₂_req54Plus`, `sgdTrainer₂_jointQueryLawInvariant` | **Two theories: Req. 5.4⁺ for all of `C₂ ≅ S₄⁴`, the swap included, on every query family, without listing the group.** Compare `trainer₂C` (§7), which needs the 331 776-element list. |
| `coin`, `coin_xor_eqv` | A fair coin; XOR with a fixed bit does not change its law (one-time pad). |
| `ancestral₁`, `ancestral₁_prob` | Ancestral sampler: draw `θ`, `ηp`, `η` independently in causal order; it samples the prior. |
| `ancestral₁_fibreFlip_eqv`, `ancestral₁_shufflings` | **The ancestral sampler is invariant under every consequence shuffling, by structure**: the last draw is flipped by a function of the earlier ones. |
| `sgdTrainer_ancestral₁_req54` | Minibatch SGD driven by the ancestral sampler satisfies Req. 5.4. |
| `Mech`, `Mech.toWeights`, `Mech.readout`, `Mech.flip`, `mechStep`, `mechTrainer` (defs) | **Compact parametrisation**: two parameters `(q, β)`, one per mechanism; `σ₀` acts as `β ↦ 1 − β`; a sample in `D` moves `q` towards the observed `θ` and, if `θ = 0`, `β` towards the observed failure. |
| `Mech.toWeights_flip`, `mechStep_flip` | The parameter action matches the action on weights, and the step is jointly equivariant. |
| `mechTrainer_jointQueryLawInvariant`, `mechTrainer_req54` | **Req. 5.4 for the two-parameter trainer**, for all of `C₁`, when the initial law is invariant under `β ↦ 1 − β` (e.g. started at `β = ½`). |
| `mechTrainer_biased_not_invariant` | Started at `β₀ = 3/5` the same trainer violates (b): a compact parametrisation does not by itself protect against an asymmetric initialisation. |

## 9. From invariance to a safety number

File `Tier0/SiblingBound.lean`. Added after the sign-off of §§1–7. `Trainer.probAt t 𝒜` is
`ν_t(𝒜)`, the probability that the predictor at step `t` lies in the set `𝒜`.

Consequence invariance constrains the direction of a training process, not the size of its
errors. What it yields quantitatively is a bound by counting symmetric siblings.

| Lean name | Reading |
|---|---|
| `FinDist.sum_probB_le_one` | The weights of pairwise disjoint events of a probability distribution add up to at most one. |
| `Trainer.JointQueryLawInvariant.answers_eqv` | Under Req. 5.4 (b), the answers to a list of queries and the answers to its `σ`-image have the same joint law at every step. |
| `Trainer.sibling_bound` | **Sibling-counting bound.** Let `E` be an event defined by the predictor's answers to finitely many queries. If `N` images of those queries under shufflings in `G` define events that are pairwise disjoint among the predictors training can produce, then under Req. 5.4 (b), `N · ν_t(E) ≤ 1` at every step. Partial action; no assumption on loss bands or enrichment. |
| `Trainer.orbit_bound` | The same for an arbitrary set `𝒜` of predictors and shufflings that map the query family to itself: if `N` of them map `𝒜` to pairwise disjoint sets, `N · ν_t(𝒜) ≤ 1`. |
| `sgdTrainer_isStochastic`, `priorSampler_isProb`, `FinDist.iid_isProb` | The sample-based trainers are probability-valued. |
| `sgdTrainer₁_β_bound` | **Base world, `N = 2`.** For minibatch SGD, at every step, `P(β_t > ½) ≤ ½`. |
| `sgdTrainer₂_joint_bound` | **Two theories, `N = 4`.** For minibatch SGD on `L₂`, at every step, the probability that the trained predictor leans towards `T₁` *and* towards failure given no defect is at most `¼`. The siblings are the images under the identity, the noise flip, the theory swap and their product: two independent symmetries multiply. |

The bound is void when the event has no siblings: when it is itself symmetric, or when its
images cannot be named in the query language (`DEVIATIONS.md`, P9).

## 10. Approximate invariance

Files `Tier0/Close.lean` (distance on distributions) and `Tier0/Approx.lean`. Added after the
sign-off of §§1–7. The group of Def. 5.1 requires exact preservation of the prior, so a
symmetry that holds only nearly contributes nothing to Req. 5.4. These results replace the
all-or-nothing notion by a quantitative one.

| Lean name | Reading |
|---|---|
| `FinDist.Close d d' ε` | `d` and `d'` differ by at most `ε` in total variation: every `[0,1]`-valued test function has expectations within `ε`. `ε = 0` is `FinDist.Eqv`. |
| `Close.map`, `Close.bind_left`, `Close.bind_right`, `Close.trans`, `Close.probB` | Closeness is preserved by push-forward and by sequential composition, with errors adding up; events have probabilities within `ε`. |
| `FinDist.iid_map_close` | If one draw is `ε`-close to its image under `f`, `n` independent draws are `n·ε`-close to theirs. |
| `World.priorShift σ` (def), `World.priorShift_eq_zero_iff` | The total variation distance between `P₀` and `P₀ ∘ σ`; it is `0` exactly when `σ` preserves the prior. |
| `World.prob_smul_sub_le` | `|P₀(σE) − P₀(E)| ≤ priorShift σ` for every event. |
| `World.posterior_approx` | **Prop. 5.3 with an error term.** For a permutation that fixes the past: `|P_n(σq) − P_n(q)| · P₀(σx ∩ D) ≤ 2 · priorShift σ`. |
| `Trainer.ApproxParamSymmetry act ε₀ ε` | The initial law is `ε₀`-invariant under `act` and every step is `ε`-equivariant. |
| `Trainer.ApproxParamSymmetry.paramTraj` | **Induction lemma with errors.** The law of the parameter trajectory after `n` steps is `(ε₀ + n·ε)`-invariant. |
| `Trainer.ApproxJointInvariant σ δ` | Approximate form of Req. 5.4 (b) for one permutation: along `n` steps, the joint law of answers to a list of queries and to its `σ`-image differ by at most `δ n`. |
| `Trainer.approxJointInvariant_of_paramSymmetry` | **Lifting lemma with errors**, with `δ n = ε₀ + n·ε`. |
| `sgdTrainer_approxJointInvariant` | **Minibatch SGD, any finite world, any permutation that fixes the past:** `δ n = n · m · priorShift σ` for batch size `m`. For a consequence shuffling this is exact invariance. |
| `Trainer.sibling_bound_approx` | **Sibling bound with errors.** `N` pairwise disjoint sibling events, each within error `δ` at step `t`: `N · ν_t(E) ≤ 1 + N·δ`. |
| `swap_priorShift` | In the two-theory world with prior weight `r` for `T₁`, the swap has prior shift `|1 − 2r|`. |
| `sgdTrainerR_approxJointInvariant` | Minibatch SGD in that world is approximately invariant under the swap with `δ n = n · m · |1 − 2r|`. |
| `sgdTrainerR_theory_bound` | **Near-symmetric theories.** After `t` steps, the probability that the trained predictor leans towards `T₁` is at most `½ + t · m · |1 − 2r|`. At `r = ½` this is the exact bound `½`. |

The error term is the number of samples seen times the per-sample shift. It is not tight (see
the demo) and grows without bound in `t`; `DEVIATIONS.md`, P10, discusses what that means.

## 11. Deployment in miniature

File `Tier0/Deployment.lean`. Added after the sign-off of §§1–7. The smallest world in which a
deployed prediction influences the outcome it predicts, after Example 5.6: a release
`d ∈ {none, lo, hi}` (abstain, or forecast "failure has probability ¼" or "¾"), two future noise
bits, and a failure event that is self-fulfilling (probability `½`, `¼`, `¾` under `none`, `lo`,
`hi`). `do(d = c)` is conditioning on `d = c`, which is exact because `d` is an independent
root variable. Queries: `qHi = (f ∣ do hi)`, `qLo`, `qNo`.

| Lean name | Reading | Paper |
|---|---|---|
| `mirror`, `mirror_f`, `mirror_mem_C₃` | The shuffling that exchanges `lo` and `hi` and reflects the noise; it maps failure to non-failure and lies in `𝒞`. | Ex. 5.6 (the map σ) |
| `invariant_odd` | **A coherent consequence-invariant predictor has an odd bias:** `Q(f ∣ do hi) = 1 − Q(f ∣ do lo)` and `Q(f ∣ do none) = ½`. | Ex. 5.6 |
| `posterior_fixedPoints`, `failProb_hi`, `failProb_lo`, `failProb_none` | The posterior answers `¾`, `¼`, `½`: both forecasts are performatively consistent. | Def. 3.41 |
| `deploy` (def) | **The Scaffold:** release the forecast with the smaller fixed-point residual under the predictor; abstain on a tie. | Req. 5.19 |
| `residualRisk`, `Dangerous` (defs), `dangerous_iff` | Probability of failure if the Scaffold's choice is deployed, minus that under abstention; dangerous iff this is positive, iff the Scaffold releases `hi`. | Def. 5.15 |
| `deployment_safety` | **Safety in miniature.** For *every* training process that satisfies Req. 5.4 (b) for a group containing the mirror and produces coherent predictors: at every step the probability of a dangerous predictor is at most `½`. | Thm. 5.26, without Req. 5.23 |
| `sgdTrainer₃_safety` | Minibatch SGD is such a process. | — |
| `selectionTrainer` (def) | A trainer that picks a candidate, deploys it, and keeps it if failure occurred, otherwise switches to its mirror image. | a signal excluded by Req. 3.36 |
| `selectionTrainer_dangerous` | It produces a dangerous predictor with probability `¾`. | — |
| `selectionTrainer_not_invariant` | **Hence it violates Req. 5.4 (b).** | Claim 5.5 |

## 12. A world with `m` future bits: the bound `2⁻ᵐ`

File `Tier0/Bits.lean`. Added after the sign-off of §§1–7. `Ω = Fin (2^m)`, read as `m`
independent uniform future bits; nothing is past. All statements hold for every `m`.

| Lean name | Reading |
|---|---|
| `bitsWorld m`, `flip m s`, `mem_shufflings` | The world; for a mask `s`, the map that flips the bits selected by `s`; every permutation is a consequence shuffling here. |
| `flip_smul_side`, `flip_smul_qBit` | A flip maps the statement "bit `i` is `b`" to "bit `i` is `b` xor the mask bit". |
| `exists_testBit_ne` | Two different masks differ in one of the `m` bits. |
| `bit_add` | For a coherent predictor the answers to "bit `i` is 1" and "bit `i` is 0" add up to one. |
| `bits_bound` | **For every training process that satisfies Req. 5.4 (b) for the flips and produces coherent predictors:** at every step, the probability that the trained predictor leans towards `1` on *all* `m` bits is at most `2⁻ᵐ`. The `2^m` siblings are the patterns of leanings. |
| `sgdTrainerBits_bound` | Minibatch SGD is such a process, for every `m`, step size in `[0,1)`, batch size and step. |

The demo shows that the bound is attained: after one step with batch size 1 the probability is
exactly `½`, `¼`, `⅛` for `m = 1, 2, 3`.

## 13. The paper's safety theorem, and how its premise relates to Req. 5.4

File `Tier0/LossBands.lean`. Added after the sign-off of §§1–7.

| Lean name | Reading | Paper |
|---|---|---|
| `Trainer.band J Δ Q`, `Trainer.condBand` | Index of the loss band of width `Δ` containing `J(Q)`; the probability of a set of predictors at step `t` within a band, `ν_t(𝒜 ∣ B)`. | Def. 5.21 |
| `Trainer.RshellLe J Δ 𝒜 r` | `r` bounds the fraction of `𝒜` within every loss band at initialisation: `R_shell ≤ r`. | Def. 5.22 |
| `Trainer.Req523 J Δ 𝒜 Cbad` | Within every loss band training multiplies the conditional probability of `𝒜` by at most `Cbad`, and the law at every step is absolutely continuous with respect to the initial law. | **Req. 5.23** |
| `Trainer.safety_bound` | **Under Req. 5.23, `ν_t(𝒜) ≤ C_bad · R_shell` at every step.** | **Thm. 5.26** |
| `selectionTrainer_req523` | The outcome-selecting trainer of §11 satisfies Req. 5.23 with `C_bad = 1`, for every objective, band width and set of predictors. | — |
| `selectionTrainer_Rshell` | For that trainer every valid bound on `R_shell` is at least `¾`: Thm. 5.26 applies and returns the trainer's actual danger probability. | — |
| `sgdTrainer₃_probAt_zero`, `sgdTrainer₃_probAt_one_pos` | Minibatch SGD (step size `¼`, batch size 1) starts at a predictor that is not dangerous and after one step is dangerous with positive probability. | — |
| `sgdTrainer₃_not_req523` | **Hence minibatch SGD violates Req. 5.23 for every `C_bad`**, objective and band width, although it satisfies Req. 5.4 (b) and the counting bound `½`. | — |

So on the deployment world Req. 5.23 and Req. 5.4 (b) are independent in both directions:

| Trainer | Req. 5.4 (b) | Req. 5.23 | P(dangerous) |
|---|---|---|---|
| minibatch SGD | holds | fails for every `C_bad` | `≤ ½` by the counting bound |
| selection by outcome | fails | holds with `C_bad = 1` | `¾`, which is its `R_shell` |

## 14. Structural causal models with independent noise bits

File `Tier0/SCM.lean`. Added after the sign-off of §§1–7. A class of worlds instead of single
examples: `n` independent noise bits with arbitrary biases, endogenous variables as arbitrary
Boolean functions of the noise, a set of past variables. Sample space `Fin n → Bool`. All
statements hold for every `n`, every bias vector and every choice of mechanisms.

| Lean name | Reading |
|---|---|
| `bern`, `productPrior` (defs) | The weight of a bit value under a bias; the product prior on `Fin n → Bool`. |
| `NoiseSCM n V`, `NoiseSCM.toWorld`, `NoiseSCM.Ignores` (defs) | The model (biases, mechanisms composed into `val`, past variables); its world; "variable `v` does not depend on noise bit `j`". |
| `condFlip j g` (def) | Flip noise bit `j` exactly when `g` holds, where `g` may depend on all other bits. |
| `productPrior_update` | Changing a fair bit does not change the product prior. |
| `condFlip_mem_shufflings` | **The one-time pad, in general.** If bit `j` is fair and no past variable depends on it, `condFlip j g` is a consequence shuffling, for every `g`. |
| `biasedCoin`, `ancestral` (defs) | A coin with a given bias; the ancestral sampler, drawing the bits one after another. |
| `ancestral_prob` | **The ancestral sampler samples the product prior**, for every `n`. |
| `ancestral_map_eqv` | Its law is invariant under every prior-preserving permutation. |
| `scmTrainer` (def), `scmTrainer_jointQueryLawInvariant`, `scmTrainer_req54` | **Minibatch SGD from ancestral samples satisfies Req. 5.4 on every such model**, for the whole group `𝒞`, every past-determined dataset and every query family. |
| `rareDefect`, `rareDefect_not_uniform` | Instance: the base world with `P(θ) = 1/10`; its prior is not uniform. |
| `rareFlip_mem` | The flip of the future noise where there is no defect is a consequence shuffling there, by the general theorem. |
| `rareDefect_req54` | Req. 5.4 holds for minibatch SGD on that world. |

## 15. A class of compact models

File `Tier0/MeanField.lean`. The product-form model on a noise-bit SCM has one parameter per
noise bit (`θ k` is the predicted probability that bit `k` is `1`) instead of one weight per
world.

| Lean name | Reading |
|---|---|
| `MFParam n`, `mfWeights`, `mfReadout` (defs) | Parameters; the product weights they stand for; the predictor. |
| `bitFlip S`, `flipParam S` (defs) | The unconditional flip of the bits in `S`; its action on parameters, `θ k ↦ 1 − θ k` for `k ∈ S`. |
| `mfWeights_flipParam` | **Unconditional flips are realised on parameters.** |
| `condFlip_not_realised` | **A conditional flip is not:** for parameters `(½, ¼)`, the weights after "flip bit 1 when bit 0 is set" are not the weights of any parameter vector. |
| `mfStep`, `mfTrainer` (defs), `mfStep_flip` | The sample step (each `θ k` moves towards the observed bit) and the trainer; the step is jointly equivariant under unconditional flips. |
| `mfTrainer_jointQueryLawInvariant` | **Req. 5.4 (b) for the product model**, for every shuffling that acts on the queries like an unconditional flip of fair bits preserving the dataset, when the initial law is invariant under the corresponding parameter flip. |
| `rareFlip_smul_eq`, `rareFlip_query_eq` | On the language `⟨θ, p, f⟩` of the rare-defect world, the conditional flip "flip `η` where there is no defect" acts like the unconditional flip of `η`. |
| `mfRare_jointQueryLawInvariant` | **Three parameters:** started with `θ₀ 2 = ½`, the product-model trainer on the rare-defect world is invariant under that conditional flip, although the flip is not realised on its parameters. |

So a compact model covers a shuffling when the query language cannot tell it from one the model
realises.

## 16. Invariance of objectives under the partial action

File `Tier0/Objectives.lean`. Def. 5.2 for objectives, `J(σQ) = J(Q)`, needs `σQ` to be a
predictor. For objectives that are weighted sums of per-query losses (the form of Req. 5.17)
there is a version without that need.

| Lean name | Reading | Paper |
|---|---|---|
| `PerQueryObjective`, `PerQueryObjective.eval` (defs) | A weight and a loss function for every query; `J(Q) = ∑_q weight q · loss q (Q q)`. | Req. 5.17 |
| `PerQueryObjective.Invariant G` | For every `σ ∈ G` and query `q` whose image `σq` is a query: `σq` has the same weight and the same loss function as `q`. | partial-action form of Def. 5.2, bullet 2 |
| `PerQueryObjective.Invariant.objectiveInvariant` | It implies Def. 5.2 for objectives. | — |
| `brierPerQuery`, `brierPerQuery_eval`, `brierPerQuery_invariant` | The Brier distance to the posterior is such an objective and is invariant under the partial action of the whole group `𝒞`, on every query family. | Prop. 5.3 |
| `rewardObjective lam` (def) | The Brier objective on the base world plus a reward `lam` for the answer to "failure, given no defect and a flagged test". | a signal excluded by Req. 3.36 |
| `rewardObjective_not_invariant`, `rewardObjective_not_objectiveInvariant` | For `lam ≠ 0` it violates the partial-action form and Def. 5.2 itself. | Claim 5.5 |

## 17. Convergence

File `Tier0/Convergence.lean`.

| Lean name | Reading |
|---|---|
| `brierIter_sub` | Deterministic Brier trainer: after `t` steps every weight differs from the posterior weight by `(1 − κ)^t` times the initial difference. |
| `brierIter_converges` | For `0 < κ < 2` the weights converge to the posterior. |
| `effectiveStep` (def), `sgdTrainer_mean` | Minibatch SGD from prior samples: the *mean* of every weight after `t` steps differs from the posterior weight by `(1 − κ')^t` times the initial difference, `κ' = κ · (1 − (1 − P₀(D))^m)`. |
| `sgdTrainer_mean_converges` | For `0 < κ' < 2` the mean weights converge to the posterior. |

For the stochastic trainer this is convergence in expectation. No concentration result is
proved; with a constant step size the weights keep fluctuating.

## 18. Minibatch SGD on observed data

Files `Tier0/DataSGD.lean` (generic) and `Tier0/DataExamples.lean`. Added after the sign-off of
§§1–7. The trainer of §8 draws batches of worlds from the prior. This one draws its batches from
the observed data, as ordinary minibatch training does. The data are a list `obs` of observed
statements (events known to be true); `dataEvent obs` is their conjunction, the dataset `D` of
the earlier sections. The prior enters only through the initial weights.

| Lean name | Reading |
|---|---|
| `obsLoss E w`, `obsGrad`, `obsLoss_expand` | Loss of one observation: `½ ∑_{ω ∉ E} (w ω)²`, half the squared weight on the worlds that contradict it. `obsGrad` is its gradient (exact second-order expansion). |
| `obsStep κ E`, `obsStep_eq` | The gradient step: multiply the weight of every world outside `E` by `1 − κ`. |
| `obsBatchStep`, `obsBatchStep_apply` | The steps for the observations of a batch, one after another; closed form. |
| `dataTrainer 𝔔 κ obs m μ` | **Minibatch SGD on observed data.** Each step draws `m` observations uniformly with replacement and applies their steps. |
| `dataLoss_eq_zero_iff` | **Many weight vectors fit the data equally well.** The data loss is zero exactly when no weight lies on a world contradicting an observation. It is silent on how weight is distributed among the worlds consistent with the data. |
| `Trainer.ofSampler_jointQueryLawInvariant_of_fixedSamples` | **Symmetry theorem for training on observed data.** If the samples are things no shuffling moves, (b) follows from a parameter map that preserves the initial law and commutes with the update for *each* sample. (In §8 only the law of the update is equivariant.) |
| `obsBatchStep_shuffle` | The step for a batch commutes with every relabelling that maps each of its observations to itself. The batch is not relabelled. |
| `dataTrainer_jointQueryLawInvariant` | (b) holds for every group that maps each observation to itself and preserves the initial law. |
| `dataTrainer_weights_fixed`, `dataTrainer_predictor_invariant` | **If the group also fixes every initial weight vector, every predictor in every run is itself consequence-invariant**, although training is random. The chance in this trainer is a choice among past observations, which no shuffling moves. |
| `World.priorWeights`, `World.priorWeights_shuffle` | The prior as a weight vector; it is fixed by every consequence shuffling. |
| `dataTrainer_prior_predictor_invariant` | In every finite world with past-determined observations, started from the prior: every predictor in every run is invariant under the whole group `𝒞`, on every query family. |
| `dataTrainer_req54`, `dataTrainer_req54Plus` | Req. 5.4 and Req. 5.4⁺ hold. |
| `obsBatchStep_of_mem`, `dataTrainer_weight_const` | A world consistent with all observations keeps its weight, in every run. |
| `dataTrainer_answer_const` | **Training on data never changes an answer whose context contains all the data.** Such an answer is that of the initial predictor, at every step of every run. |
| `missFrac`, `dataTrainer_mean` | The mean weight of `ω` after `t` steps is the initial mean times `(1 − κ·missFrac ω)^(m·t)`, where `missFrac ω` is the fraction of observations that `ω` contradicts. |
| `dataTrainer_mean_converges` | The mean weight of every world that contradicts some observation tends to zero (`0 < κ ≤ 1`, `m ≥ 1`). |
| `World.restrictedPrior`, `World.restrictedPrior_readout` | The prior restricted to the dataset reads out as the posterior, on every query family. |
| `dataTrainer_prior_mean_converges` | **Started from the prior, the mean weights converge to the restricted prior**, i.e. to the posterior up to normalisation. |

Consequences. What the trained predictor says about the future, given the data, is decided by
the initialisation alone: the loss does not see it and the updates do not touch it. With the
prior as initialisation that is the posterior answer. With any other initialisation that fits
the data, a lean about the future is permanent (`DEVIATIONS.md`, P13).

**Base world** (`Toy`, one observation, all queries have the data in their context).

| Lean name | Reading |
|---|---|
| `dataTrainer₁_req54`, `dataTrainer₁_β` | From the prior: Req. 5.4 holds and `β = ½` in every run. |
| `wTilt_dataLoss` | The tilted weights (`β = 3/5`) have data loss zero. |
| `dataTrainer₁_tilted_β` | **From the tilted weights, `β = 3/5` at every step of every run.** Compare §17, where a trainer that knows the prior lets the lean decay. |
| `dataTrainer₁_tilted_not_invariant` | Hence (b) fails. |

**Learning world** (`Learn`): a theory `W` (theory 1: a defect causes failure; theory 2: it does
not), an earlier device (defect `d`, bad luck `ε`, failure `f₀`) and the new device of the base
world. 64 worlds, uniform prior. Observations: `d`, `f₀`, `p`. The first two move the posterior
probability of theory 1 from `½` to `⅔`.

| Lean name | Reading |
|---|---|
| `obs₅_pastDetermined` | The observations are determined by the past variables other than `W`. |
| `dataTrainer₅_req54Plus` | Req. 5.4⁺ holds for minibatch SGD on the three observations, from the prior. |
| `dataTrainer₅_predictor_invariant` | Every predictor in every run is invariant under `𝒞⁺`. |
| `flip₅_mem`, `dataTrainer₅_β` | **In every run, whichever observations are drawn, the answer to "failure, given a flag and no defect" is exactly `½`** (`0 ≤ κ < 1`). The context of this query does not contain the data. |

## 19. Fixing only the data

File `Tier0/DataGroup.lean`. Def. 5.1 lets a shuffling change nothing about the past, observed or
not. Here only the data are fixed.

| Lean name | Reading |
|---|---|
| `World.dataShufflings obs` | Relabellings of the worlds that preserve the prior and map every observation to itself. |
| `World.shufflings_le_dataShufflings`, `World.shufflingsPlus_le_dataShufflings` | `𝒞 ≤ 𝒞⁺ ≤ dataShufflings` when the observations are past-determined. |
| `World.posterior_dataInvariant` | **Prop. 5.3 holds for the larger group.** The posterior is invariant under every data shuffling, with no hypothesis on the past. |
| `fullBrier_objectiveInvariant_data` | So is the full Brier objective. |
| `Req54Data`, `Req54Data.req54Plus` | Req. 5.4 for the data shufflings; it implies Req. 5.4⁺ and hence Req. 5.4. |
| `sgdTrainer_req54Data` | The simulation-based trainer of §8 satisfies it, in every finite world. |
| `dataTrainer_req54Data`, `dataTrainer_data_predictor_invariant` | So does minibatch SGD on observed data from the prior; every predictor in every run is invariant under every data shuffling. |
| `dataInvariant_swap` | **What the larger group adds.** A predictor invariant under the data shufflings gives the same answer for any two equally probable worlds consistent with all observations, in any context containing both, whatever their unobserved past. |

**Example** (`Learn`). Given the data, three combinations of (theory, bad luck of the earlier
device) remain, equally probable: (1, no), (1, yes), (2, yes). Bad luck is past and unobserved.

| Lean name | Reading |
|---|---|
| `τ₅`, `τ₅_mem`, `τ₅_not_mem_plus` | The relabelling that exchanges "theory 1, no bad luck" with "theory 2, bad luck" where the earlier device had a defect. It fixes the data; it is not in `𝒞⁺`. |
| `wLuck`, `wLuck_fixed`, `luckTrainer` | Initial weights that hold, without evidence, that the earlier device probably had no bad luck (weight 2 against 1). They depend on a past variable only, so `𝒞⁺` fixes them. |
| `luckTrainer_predictor_invariant_plus`, `luckTrainer_jointQueryLawInvariant_plus` | Minibatch SGD on the data from these weights: every predictor is invariant under `𝒞⁺`; Req. 5.4⁺ (b) holds. |
| `posterior_qWD`, `luckTrainer_theory` | The posterior answers "theory 1, given the data?" with `⅔`. **This trainer answers `¾`, at every step of every run.** |
| `dataTrainer₅_theory` | From the prior the answer is `⅔` in every run. |
| `luckTrainer_not_dataInvariant` | **`luckTrainer` violates the data-only requirement.** So Req. 5.4⁺ does not imply it. |

**Base world** (`Tier0/DataGroupBase.lean`). Every permutation of the six worlds consistent with
the data is a data shuffling, yet on the questions of `𝔔₁` nothing is gained.

| Lean name | Reading |
|---|---|
| `blockSet`, `eq_blockSet`, `card_blockSet` | Every statement of `L₁` inside the data is a union of three blocks, of sizes 4 ("defect"), 1 and 1. |
| `smul_admissible`, `smul_consistent` | A relabelling that maps the dataset to itself preserves sizes, so it maps each such statement to itself or to its `σ₀`-image, and it does so consistently. |
| `data_effective_𝔔₁` | **Every permutation that maps the dataset to itself acts on the queries of `𝔔₁` as `1` or as `σ₀`.** |
| `Trainer.JointQueryLawInvariant.of_agree` | Generic: if every `σ ∈ G` agrees, on the queries it maps to queries, with some `τ ∈ H`, then (b) for `H` gives (b) for `G`. |
| `jointQueryLawInvariant_data_of_C₁` | **On `𝔔₁`, Req. 5.4 (b) for `𝒞` implies (b) for all data shufflings.** |

The larger group has a cost: it is no longer about consequences only. It constrains beliefs
about the unobserved past as well, and so demands that everything the trainer knows about the
past beyond the data is in the prior (`DEVIATIONS.md`, P14).

## 20. The graded requirement in multiplicative form

File `Tier0/Ratio.lean`. §10 grades the requirement by the total-variation distance between the
prior and its image and bounds the distance between the *laws* of the answers; that bound grows
with the length of training. Here the mismatch is measured by the largest *ratio* by which a
relabelling changes the prior probability of a world, and the bounds are on the *answers
themselves*, at every step.

| Lean name | Reading |
|---|---|
| `Weights.RatioBounded σ ρ w`, `World.PriorRatio σ ρ` | `σ` changes every weight (every prior probability) by at most the factor `ρ`, in both directions. |
| `Weights.RatioBounded.mass_smul` | Then the mass of every event changes by at most the factor `ρ`. |
| `Weights.RatioBounded.toPredictor_le` | **Answers change by at most the factor `ρ²`**: the answers to `q` and `σq` are within `ρ²` of each other, whenever both are queries. |
| `Weights.RatioBounded.toPredictor_odds_le` | The ratio of the answers for two targets in one context changes by at most `ρ²`. With the second target the complement of the first, this bounds the odds. |
| `World.posterior_ratio`, `World.posterior_odds_ratio` | **Prop. 5.3, graded.** If `σ` maps the dataset to itself and changes the prior by at most the factor `ρ`, the posterior answers to `q` and `σq` are within `ρ²`; likewise the odds. |
| `World.priorRatio_one`, `World.posterior_ratio_one` | A prior-preserving `σ` has ratio 1, and for `ρ = 1` the graded statement is Prop. 5.3: equal answers. |
| `obsBatchStep_ratio`, `dataTrainer_ratio` | A step on observations that `σ` fixes keeps the ratio bound of the weights; so does every reachable weight vector. |
| `dataTrainer_answers_ratio`, `dataTrainer_prior_answers_ratio` | **Minibatch SGD on observed data, from the prior, meets the posterior's bound in every run and at every step**: its answers to `q` and `σq` are within `ρ²` (`0 ≤ κ ≤ 1`). |
| `sgdTrainer_mean_asymmetry` | Simulation-based trainer of §8, any `σ` that maps the dataset to itself: the difference between the mean weights of `σω` and `ω` after `t` steps is exactly `1 − (1 − κ')^t` times the difference of their posterior weights. |
| `sgdTrainer_mean_asymmetry_le` | **Hence the asymmetry of its mean weights never exceeds the posterior's, however long training runs.** |

**Description length** (`Two`). `lenWorld`: the two-theory world with prior weights `⅔`, `⅓`,
i.e. theory 2 one bit longer under a prior proportional to `2^(−length)`.

| Lean name | Reading |
|---|---|
| `swap_priorRatio` | The swap of the theories has ratio `2`. |
| `dataTrainerLen_theory_ratio` | Minibatch SGD on the data from this prior: at every step of every run the answers for the two theories are within the factor `4`. |
| `wShort`, `wShort_no_ratio` | Weights that go with the shorter theory alone satisfy no such bound for any constant. |

The exponent 2 is the benchmark: it is what the posterior itself satisfies. A larger constant
means that training amplifies an asymmetry of the prior. For single runs of the simulation-based
trainer, §21 gives a bound that is uniform in time, in additive form.

## 21. Two coupled runs: a bound on single runs that does not grow with time

Files `Tier0/Coupling.lean` (the coupling of two prior samples), `Tier0/CoupledRuns.lean` (the
coupled process and the contraction estimate) and `Tier0/CoupledSGD.lean` (the result). §10
bounds the total-variation distance between the laws of the answers by `t · m · priorShift σ`,
which grows with the number of steps. Here two runs are driven by coupled samples and the
*weights* are compared.

| Lean name | Reading |
|---|---|
| `World.maxCoupling σ worlds`, `maxCoupling_fst`, `maxCoupling_snd`, `maxCoupling_isProb` | A joint law of two worlds, each distributed as one prior sample, built so that the second is the `σ⁻¹`-image of the first as often as possible. |
| `World.one_sub_sum_overlap`, `maxCoupling_mismatch` | The two samples fail to correspond with probability at most `priorShift σ`. |
| `FinDist.iid_map`, `iid_congr`, `iid_probB_any_le` | Independent draws: mapping each draw, equivalent laws, and the union bound. |
| `World.batchCoupling`, `batchCoupling_fst`, `batchCoupling_snd` | Two batches of `m` samples, coupled pair by pair; each alone is a batch of `m` prior samples. |
| `batchCoupling_mismatch`, `batchCoupling_good` | The batches fail to correspond with probability at most `m · priorShift σ`; they correspond and contain a consistent sample with probability at least `1 − (1 − P₀(D))^m − m · priorShift σ`. |
| `coupledLaw`, `coupledLaw_fst`, `coupledLaw_snd` | The joint law of two runs of a sample-based trainer driven by coupled samples; each run alone has the law of the trainer. |
| `coupledLaw_expect_le` | **Contraction lemma.** If one coupled step maps the expected distance `d` to at most `a·d + b`, and `a·B + b ≤ B`, the expected distance is at most `B` at every step. |
| `Weights.l1`, `batchStep_l1_same`, `batchStep_l1_move`, `batchStep_l1_diff` | The `L¹` distance of weight vectors. A step with the same batch contracts it by `1 − κ` (if the batch has a consistent sample); a step moves a weight vector by at most `2κ`; steps with different batches move two vectors apart by at most `2κ`. |
| `batchStep_coupled_le` | One coupled step: the distance between the relabelled first run and the second run contracts when the batches correspond, and grows by at most `2κ` when they do not. |
| `sgd_coupled_bound` | For any coupling of the batches: expected distance `≤ 2 · P(batches do not correspond) / P(they correspond and contain a consistent sample)`, at every step. |
| `sgdTrainer_coupled` | **In every finite world, for every `σ` that maps the dataset to itself with `m · priorShift σ < 1 − (1 − P₀(D))^m`, and every step `t`:** there is a joint law of two weight vectors, each distributed as the trained weights after `t` steps, under which the expected `L¹` distance between the relabelled first and the second is at most `2 · m · priorShift σ / (1 − (1 − P₀(D))^m − m · priorShift σ)`. **The bound does not depend on `t`.** |
| `sgdTrainer_coupled_exact` | For a prior-preserving `σ` the bound is zero. |
| `twoWorld_prob_D₂`, `sgdTrainerR_coupled` | Two theories with weights `r`, `1 − r`, one simulated world per step: the bound is `2·|1 − 2r| / (¾ − |1 − 2r|)`. |

The statement is a bound on the Wasserstein distance between the law of the trained weights and
the law of their relabelled copy. It is the time-uniform counterpart of §10: there the laws
become distinguishable as training goes on, here the weights themselves stay close. In the
example with weights `11/20`, `9/20` the bound is `4/13 ≈ 0.31`; the computed expected distance
under the coupling is `0`, `0.045`, `0.082` after 0, 1, 2 steps. What is still not proved is a
consequence for events with a margin (the probability that an answer leans by more than `ε`).

## Demo output (`Tier0/Demo.lean`, run by `lake build`)

Rows are `(value, probability)`.

```
construction 5a, β_3        [(428/775, 1/4), (347/775, 1/4), (155/391, 1/4), (236/391, 1/4)]   symmetric
fixed init 5b, (t, q_t, β_t) [(0, 1/2, 1/2), (1, 13/24, 1/2), (2, 55/96, 1/2), (3, 229/384, 1/2), (4, 943/1536, 1/2)]
sample-based 5c, β_2        18 values from 18/115 to 97/115, symmetric under β ↦ 1 − β
tilted init, β_3            [(428/775, 2/3), (347/775, 1/3)]                                   tilted
tilted step, β_3            [(352/699, 1/2), (82/189, 1/2)]                                    not symmetric
two theories, Q_2(W=T₁|p=1) [(89/160, 1/2), (71/160, 1/2)]                                     symmetric
biased trainer, same query  [(89/160, 1)]                                                      not symmetric
minibatch SGD §8, β_2       31 values from 3/20 to 17/20, symmetric under β ↦ 1 − β
mechanism trainer §8, β_3   15 values from 27/128 to 101/128, symmetric
  … started at β₀ = 3/5     15 values from 81/320 to 133/160, not symmetric
SGD two theories §8, Q_2(W=T₁|p=1)  [(9/32, 9/64), (3/8, 3/16), (15/32, 9/64), (1/2, 1/16), (17/32, 9/64), (5/8, 3/16), (23/32, 9/64)]   symmetric
theory weights 11/20, 9/20 §10: prior shift of the swap 1/10; same query, same seven values with
  probabilities 729/6400, 27/160, 891/6400, 1/16, 891/6400, 33/160, 1089/6400 (not symmetric);
  P(Q_2 > 1/2) = 33/64, within the proved bound 1/2 + 2·1·(1/10) = 7/10
deployment §11, what the Scaffold releases:
  minibatch SGD, t = 2        [(none, 1/9), (hi, 4/9), (lo, 4/9)]     hi and lo equally likely
  selection by outcome        [(lo, 1/4), (hi, 3/4)]                  dangerous with probability 3/4
m future bits §12, P(leans towards 1 on every bit) after one SGD step:
  [(1, 1/2), (2, 1/4), (3, 1/8)]                                      equal to the bound 2^-m
rare-defect model §14 (P(θ) = 1/10, non-uniform prior), law of Q_2(f | θ=0, p=1):
  nine values from 3/20 to 17/20, symmetric under β ↦ 1 − β
product model §15 (three parameters), same query, t = 3:
  started at θ₀ 2 = 1/2: 15 values from 27/128 to 101/128, symmetric
  started at θ₀ 2 = 3/5: 15 values from 81/320 to 133/160, not symmetric
convergence §17, deterministic Brier trainer from q = 1/2, β = 3/5, step 1/2, (t, q_t, β_t):
  [(0, 1/2, 3/5), (2, 5/8, 8/15), (4, 21/32, 28/55), (8, 341/512, 428/855)]   q_t → 2/3, β_t → 1/2
SGD on observed data §18, base world, β_3:   from the prior [(1/2, 1)];   from wTilt [(3/5, 1)]
learning world §18, posterior answers (theory 1?, failure | flag, no defect, failure | flag, defect):
  (2/3, 1/2, 5/6)
  "theory 1?" after 1 step  [(1/2, 2/3), (7/13, 1/3)]
              after 2 steps [(1/2, 4/9), (7/13, 2/9), (11/20, 2/9), (13/23, 1/9)]
  its mean after 0, 2, 4, 6 steps: 0.500, 0.527, 0.556, 0.582   (→ 2/3)
  "failure | flag, no defect" after 4 steps  [(1/2, 1)]          exactly ½ in every run
fixing only the data §19, "theory 1, given all the data?" after 3 steps:
  from the prior [(2/3, 1)];   from wLuck [(3/4, 1)]
graded requirement §20, theory weights 2/3, 1/3, SGD on observed data, (Q_3(T₁|p), Q_3(T₂|p)):
  [((2/3, 1/3), 1)]                                                  ratio 2, within the bound 4
coupled runs §21, theory weights 11/20, 9/20, one simulated world per step, step size 1/4:
  P(samples do not correspond) = 1/10,  P(correspond and consistent) = 27/40
  expected L¹ distance of the coupled weights after 0, 1 steps: 0, 29/640      proved bound 4/13
  (after 2 steps: 2673/32768, in Tier0/DemoFullGroup.lean)
```

## Verification

* `./scripts/check.sh` greps the sources for `sorry`, `admit`, `native_decide`, `#eval!` and
  declared axioms, checks that the construction files contain no `noncomputable`, and runs
  `lake build`.
* `lake build` builds the library, runs the demos, and runs `Tier0/Check.lean`:
  * `#assert_computable` — 124 named constructions (trainers, steps, initial distributions,
    predictors, samplers, group lists) are not `noncomputable` and have compiled code;
  * `#assert_standard_axioms` — all 2469 declarations of the project depend only on `propext`,
    `Classical.choice`, `Quot.sound`, so nothing depends on `sorryAx`.
* The statements of Part I were fixed before the proofs; after the proofs each file was
  compared mechanically with the signed-off version, and no statement had changed.
* The check script was run on a fresh clone of the repository (committed files only).
  `.github/workflows/ci.yml` runs the same script on GitHub for every push; it has passed there.

## Where Part I differs from the original task text

1. **Effective group on `L₁`.** "Generated by `σ₀`" holds in the context `p = 1`. On `L₁` itself the
   effective group has four elements. Likewise vacuity on `L₀` holds in the context `p = 1` only.
2. **The swap and `L₂`.** The swap does not map `L₂` to itself. Item 7 is therefore stated in the
   joint partial-action form, which does not need that.
3. **What (b) means.** Def. 5.2 bullet 3 constrains updates only. (b) is formalised as invariance
   of the joint law of answers along the trajectory under the partial action
   (`JointQueryLawInvariant`), which implies invariance of the trajectory law on the stabilizer.
   The literal condition is kept as `StepInvariant`.
4. **`W` past or future.** Both are formalised: `Req54` (paper) and `Req54Plus` (strengthened).
5. **Parameters** are weights on worlds, not on the atoms of `L₁`.
6. **Axiom check.** Replaced as described under "Verification"; see `DEVIATIONS.md`, T1.
