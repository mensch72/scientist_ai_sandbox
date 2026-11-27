# Deviations and findings

Reference: Bengio et al. (2026), "Safety from Honesty in a Disinterested AI Predictor",
arXiv:2606.29657v2. Four parts: where the formalisation departs from the paper (F), what in the
paper turned out ambiguous or incomplete when formalised (P), what restricts scaling (S), and
where the task's constraints
or expectations were adjusted (T).

## F. Departures from the paper

| # | Paper | Here | Why |
|---|---|---|---|
| F1 | `Ω` is an arbitrary measurable space; `σ` a measurable bijection. | `Ω` is a `Fintype`; events are `Finset Ω`; every map is measurable. | Finite setting; keeps probabilities computable. |
| F2 | Probabilities in ℝ. | ℚ throughout; `x / 0 = 0`. | Mathlib's ℝ and `PMF` are noncomputable. Conditional probabilities on null events are `0` instead of undefined. |
| F3 | Distributions over predictors are general measures. | `FinDist`: a list of (weight, outcome) pairs, with the equivalence `FinDist.Eqv` "same weight for every event". | Computable; the processes here have finite support. |
| F4 | `Ω` = all joint assignments to `𝒱⁺` that satisfy the equations of every true causal model, including worlds where no model is true (Def. 3.7). | `Ω` = assignments to the exogenous bits (and `W`); endogenous variables are functions on `Ω`; exactly one theory is true in each world. | Smallest space carrying the example. The omitted worlds have prior probability 0 in the toy setting. |
| F5 | Variables: statement variables, selection variables `X_i`, noise, model variables, deployment variables `Q̃`. | Boolean variables only; no `X_i`, no `Q̃`, no `do(·)`. The dataset is an event `D`. | Req. 5.4 has content without them. Consequently nothing here speaks to performative prediction (Req. 3.28, Def. 3.41, Ex. 5.6). |
| F5b | Deployed predictions `Q̃(y∣x)` are variables for every query; `do(·)` is an intervention; the Guardrail withholds a release when the predicted log-odds increase of `H` exceeds `α` (Def. 5.11); danger is a trajectory-level excess in clipped log-odds (Def. 5.15). | `Tier0/Deployment.lean` only: one release variable `d ∈ {none, lo, hi}` for one query; `do(d = c)` is conditioning on `d = c`; the Scaffold releases the forecast with the smaller performative fixed-point residual; danger is a positive difference of failure *probabilities*. | The smallest setting in which a predictor's output affects what it predicts. Conditioning equals intervention here because `d` is an independent root variable with a uniform prior, as in Example 5.6. Log-odds are replaced by differences because `logit` is not rational. There is no threshold-based Guardrail and no multi-step trajectory. |
| F6 | `ℒ` is a set of strings; `σx` is "some choice of language element that represents the transformed event". | A statement is the event on which it is true; `ℒ` is a Boolean subalgebra of `Finset Ω`; `σx` is the image event, *nameable* iff it lies in `ℒ`. | Extensional languages make the "choice" unique. The clause "take `σx = x` when `𝒱_past` determines `x`" becomes a theorem (`World.smul_eq_of_pastDetermined`). |
| F7 | Queries `(x, y) ∈ ℒ × ℒ`; the posterior answers `P₀(y ∣ x, D_n)`. | `QueryFamily.ofLanguage L D`: contexts `x ⊆ D`, `x ≠ ⊥`; targets `y ⊆ x`. | The dataset is folded into the context, and each query is put in the normal form `Q(y ∩ x ∣ x ∩ D)`. Without the normal form, shufflings also permute target statements outside the context, which enlarges the effective group without constraining any coherent predictor. |
| F8 | Predictors take values in `(0, 1)` at bit precision `B` (Def. 3.19). | Values in ℚ, unrestricted. | Boundary values `0` and `1` are needed for the invariant family at `q ∈ {0, 1}`. |
| F9 | Coherence is not defined. | `Predictor.Coherent`: Rényi's axioms for a conditional probability system. | Needed for deliverable 3. Conditioning on `Q`-null contexts stays meaningful, which is what pins `β = ½` at `q = 1`. |
| F10 | Def. 5.2, bullets 2 and 3, quantify over all `σ ∈ 𝒞`. | Bullet 2 (`ObjectiveInvariant`) and the trajectory-law notion (`Trainer.ConsequenceInvariant`) quantify over `σ ∈ G` that map the query family onto itself. Req. 5.4 (b) is stated in a form that does **not** have this restriction: `Trainer.JointQueryLawInvariant`, the joint law of finitely many answers along the trajectory, under the partial action. | For a `σ` that does not map `𝚀` to itself, `σQ` is not a predictor (P2). Restricting to the stabilizer would exempt any `σ` with a single unnameable image; a designer could then switch the requirement off by adding one awkward statement to the query family. The joint form constrains `σ` on exactly the queries where it is defined. On the stabilizer the two forms agree (`JointQueryLawInvariant.consequenceInvariant`, `ConsequenceInvariant.jointQueryLawInvariant`). For objectives a partial-action form exists for sums of per-query losses (`PerQueryObjective.Invariant`, `Tier0/Objectives.lean`); `ObjectiveInvariant` itself remains stabilizer-restricted. |
| F11 | A training process is "a distribution over training trajectories" on predictors (Def. 3.21). | `Trainer`: a Markov chain on parameters `Θ` with a readout `Θ → Predictor 𝔔`; `Trainer.trajLaw n` is the induced law of `(Q_0, …, Q_n)`. | Real training is Markov on parameters, not on input–output functions (P4). The trajectory law is the paper's `ν`, truncated. |
| F12 | Def. 5.2, bullet 3: `ν(σQ_t ∣ σQ_{t−1}) = ν(Q_t ∣ Q_{t−1})`. | `Trainer.ConsequenceInvariant`: for every `n`, the law of `(σQ_0, …, σQ_n)` equals the law of `(Q_0, …, Q_n)`. The literal condition is kept as `Trainer.StepInvariant`. | Following Def. 3.21, `ν` includes the initialisation. Trajectory-law invariance implies the literal condition (`ConsequenceInvariant.stepInvariant`) and invariance of every marginal `ν_t`; the literal condition implies neither (P1). |
| F13 | Cross-entropy-type objective with `J(P_n) = 0` (Req. 3.34). | `brierObjective`: squared distance to the posterior on a finite list of training queries. `fullBrier`: the same over all queries. | Gradient stays in ℚ. The posterior appears explicitly in the objective. `brierObjective` on the atoms is computable and has the posterior as unique zero only among coherent predictors (`J₁_eq_zero_iff`); `fullBrier` has it as unique zero among all predictors (`fullBrier_eq_zero_iff`) but is a `noncomputable` specification object. |
| F14 | — | Parameters are weights on worlds. `brierStep`: `w ↦ w − κ(w − π)`, the exact gradient step for `½ ∑_ω (w ω − π ω)²`, given the exact posterior `π`. `sampleStep`: draw `ω ∼ P₀`; if `ω ∈ D`, `w ↦ w − κ(w − δ_ω)`. | `brierStep` is the simplest equivariant update; its invariance is Prop. 5.3 plus linearity. `sampleStep` never sees `π`; in expectation it equals `brierStep` with step size `κ·P₀(D)` (`sampleStep_expect`). |
| F14b | Req. 5.4 asks for an invariant process, not an invariant predictor ("a predictor Q … will almost certainly not satisfy the condition at initialization"). | Two kinds of construction: random symmetric initialisation (only the law of the trajectory is invariant) and fixed symmetric initialisation (`fixedTrainer`: each `Q_t` is invariant). | The second is stronger than the paper requires. It is available here because a weight vector fixed by the group can be written down; the paper's remark suggests this is not expected at scale. |
| F15 | `𝒱_past` contains `𝒲` (Def. 3.17). Then `𝒞` cannot move the model variables. | Both versions are formalised. `Req54` uses `𝒞 = 𝔚.shufflings` with `𝒲` past, as in the paper. `Req54Plus` uses the larger group `𝒞⁺ = 𝔚.shufflingsPlus`, in which `𝒲` is counted as future. `Req54Plus.req54`: the strengthened requirement implies the paper's. | **`Req54Plus` is a deliberate strengthening.** With `𝒲` past, (b) places no constraint on how training treats two equally weighted theories that agree on the past and differ about the future: `biasedTrainer` starts with `Q₀(W=T₁ ∣ p=1) = 3/5`, satisfies `Req54` and violates `Req54Plus`. In the two-theory world `𝒞 ≅ ℤ₂⁸` does not contain the theory swap (`swap_not_mem_shufflings`, for every prior weight), while `𝒞⁺ ≅ S₄⁴` contains it iff the theories are equally weighted. Prop. 5.3 still holds for `𝒞⁺` (`World.posterior_consequenceInvariant_plus`), so the strengthened requirement is satisfied by the honest target. |
| F16 | — | `C ≅ ℤ₂⁴` is stated as `C₁ ≃* (Bool × Bool → Multiplicative (ZMod 2))`, indexed by the four past fibres, together with an explicit description of the elements. Similarly `ℤ₂⁸` and `S₄⁴`. | `Multiplicative (ZMod 2)` is Mathlib's ℤ₂ as a multiplicative group. |
| F17 | — | File layout differs from the suggestion: generic construction in `Trainer.lean`, base-world instance in `BaseTrainer.lean`; new files `FinDist.lean`, `FinDistLemmas.lean`, `SampleTrainer.lean`, `TwoTrainer.lean`, `TwoFullGroup.lean`, `SGD.lean`, `Scalable.lean`, `SiblingBound.lean`, `Close.lean`, `Approx.lean`, `Deployment.lean`, `Bits.lean`, `LossBands.lean`, `SCM.lean`, `MeanField.lean`, `Objectives.lean`, `Convergence.lean`, `Check.lean`. | The construction turned out to be generic over finite worlds. |

## P. Ambiguities and gaps in the paper

**P1. Def. 5.2, read literally, says nothing about the initial distribution.** Bullet 3 constrains
the update `Q_{t−1} → Q_t` only. A process with an equivariant update and a non-invariant initial
law satisfies it, and its marginals `ν_t` are then non-invariant for every `t`
(`tiltedInitTrainer_stepInvariant`, `tiltedInitTrainer_not_lawInvariant`).
*Resolution adopted:* Def. 3.21 defines `ν` as a distribution over trajectories, initialisation
included; "ν is consequence-invariant" is therefore read as invariance of the trajectory law. In
that reading the tilted initialisation is a violation (`tiltedInitTrainer_not_consequenceInvariant`)
and invariance of the marginals follows (`ConsequenceInvariant.lawInvariant`). The finding about
the literal text stands: the displayed equation of Def. 5.2 is strictly weaker than what the
surrounding definitions suggest, and an argument that concludes something about `ν_t` from that
equation alone has a gap.

**P2. `σQ` is only partially defined, but bullets 2 and 3 of Def. 5.2 treat it as total.** Bullet 1
carries the proviso "if `(σx, σy) ∈ 𝚀`". Bullets 2 and 3 apply `J` and `ν` to `σQ`, which is an
element of `𝒬` only if `σ` maps `𝚀` into itself. In the base world this is the difference between
`L₁` (every shuffling acts) and `L₀` (`σ₀` does not act). In the two-theory world the theory swap
does not act on `⟨θ, p, f, W=T₁⟩`: it maps the statement `W=T₂ ∧ θ=1 ∧ f=1` to an event that the
language cannot name (`swap_not_mem_stabilizer_𝔔₂`).
*Resolution adopted:* for processes, the joint partial-action form (`JointQueryLawInvariant`)
extends the proviso of bullet 1 to bullet 3 and needs no assumption on `σ`. It is proved for the
constructions under the whole group, including the swap on `L₂`
(`trainer₂_jointQueryLawInvariant`). Restricting to the stabilizer instead would be a loophole
(F10). For objectives (bullet 2), `Tier0/Objectives.lean` closes the gap for the class the
paper uses in Req. 5.17, weighted sums of per-query losses: such an objective is invariant
under the partial action if every query and its image carry the same weight and the same loss
function (`PerQueryObjective.Invariant`). This implies bullet 2 and holds for the Brier distance
to the posterior under the whole group. For objectives that are not sums of per-query terms
`J(σQ)` still has no meaning when `σQ` is not a predictor.

**P3. How much Req. 5.4 demands depends on the query language and on the dataset.** On `L₁` the
effective group is `ℤ₂` in the context `p = 1` and `ℤ₂²` without it; on `L₀` it is trivial in the
context `p = 1` and `ℤ₂` without it. The paper notes that protection scales with the symmetries
"expressible in the bounded query language"; the example shows that the same language can be
constrained or unconstrained depending on the conditioning event alone.

**P4. `ν(Q_t ∣ Q_{t−1})` presupposes a Markov process on predictors-as-functions.** If the process
lives on parameters and the readout is not injective, the predictor process is not Markov, the
conditional given `Q_{t−1}` depends on `t`, and it is undefined when `ν(Q_{t−1} = Q) = 0`.
*Resolution adopted:* the trajectory-law reading does not use conditionals at all, so the
problem disappears; `StepInvariant` (the literal reading) keeps the guards. What remains, and
is the central question for tier 1: `σ` has no canonical action on parameters. The lifting lemmas
(`Trainer.consequenceInvariant_of_paramSymmetry`, `…jointQueryLawInvariant_of_paramSymmetry`)
need a map on parameters that preserves the initial law, commutes with the step in distribution,
and commutes with the readout. For weights on worlds this map is a permutation of coordinates.

**P5. `σ ↦ σQ` is a right action.** With `(σQ)(y ∣ x) = Q(σy ∣ σx)` one gets `σ(τQ) = (τσ)Q`.
This does not affect any invariance statement.

**P6. Prop. 5.3 uses that `D_n` is past-determined.** The proof step `σD_n = D_n` holds because
`D_n ⊆ 𝒱_past` by Def. 3.17. It is an explicit hypothesis in `World.posterior_consequenceInvariant`.

**P7. `𝒞⁺` contains elements with no causal reading, and its size depends on exact prior ties.**
With a uniform prior, every bijection that preserves the past fibres is in the group. In the
two-theory world `𝒞⁺ ≅ S₄⁴` (331 776 elements), including maps that exchange `(T₁, η=0)` with
`(T₂, η=1)` on one fibre only. The theory swap is in `𝒞⁺` iff the two theories have exactly equal
prior weight (`swap_mem_shufflingsPlus_iff`), so this part of the symmetry is fragile under
perturbation of the prior — as footnote 10 of the paper notes for its own example.

**P8. Symmetrising an initialisation over the group does not scale by enumeration.** The
random-initialisation construction needs the initial law to be invariant under the acting group.
For `G₂` (512 elements) a list suffices. For `𝒞⁺ ≅ S₄⁴` the list `HC₂` is built from the product
structure — an independent uniform permutation per past fibre — and the proof uses only that
structure (`mem_HC₂_iff`, `HC₂_nodup`), but the initial distribution still has 331 776 points.
At scale, "invariant initial law" has to come from the structure of the sampler, as in
`priorSampler_map_eqv`, not from a list. Part S does this: `sgdTrainer` needs no list.

**P9. Consequence invariance does not by itself bound the probability of a dangerous
Predictor.** It constrains the direction of training, not the size of errors: a process that
puts half its mass on `β = 0.01` and half on `β = 0.99` is invariant. In the paper, Thm. 5.26
is derived from Req. 5.23 (bounded enrichment), which is assumed, and Thm. B.10 from
Assumptions B.3 and B.7; Req. 5.4 enters as motivation for those assumptions, not as a step of
a proof. What invariance yields on its own is a counting bound, which the paper mentions after
Example 5.6 ("the strength of this protection scales with the number of symmetries in 𝒞 that
carry the event to disjoint siblings") and does not analyse. It is proved here
(`Trainer.sibling_bound`, `Trainer.orbit_bound`): with `N` pairwise disjoint sibling events,
`ν_t(E) ≤ 1/N`. In the base world `N = 2`; in the two-theory world two independent symmetries
give `N = 4` (`sgdTrainer₂_joint_bound`). If a harm requires `m` coordinated deviations that
each have an independent mirror image, `N = 2^m`: this is proved for every `m` in a world with
`m` independent future bits (`Bits.bits_bound`, `Bits.sgdTrainerBits_bound`), and the demo
shows the bound `2⁻ᵐ` is attained. It is the paper's sparsity intuition obtained without the
enrichment assumption, but only for harms whose siblings exist and are nameable. Three limits remain. A harm that is itself symmetric has `N = 1`. A symmetry that
holds only approximately gives nothing in the exact theory; `Trainer.sibling_bound_approx`
gives `1/N + δ` when the siblings are only `δ`-close (P10). And the paper's notion of a dangerous Predictor is defined through interventions
on deployed outputs. `Tier0/Deployment.lean` models that in the smallest possible case (F5b)
and obtains `ν_t(dangerous) ≤ ½` for every invariant, coherent training process
(`deployment_safety`); the general set `𝒜_{H, A_safe}` with a threshold Guardrail is not modelled.

**P10. Exact symmetry is brittle; a quantitative version exists but is loose over long
training.** Because Def. 5.1 demands `P₀ ∘ σ = P₀` exactly, the theory swap leaves the group as
soon as the two prior weights differ, and Req. 5.4 then says nothing about it. `Tier0/Approx.lean`
gives a graded replacement: the prior shift of a permutation (its total variation distance from
preserving the prior), Prop. 5.3 with an error of `2 · shift / P₀(σx ∩ D)`
(`World.posterior_approx`), and approximate invariance of minibatch SGD with error
`n · m · shift` after `n` steps of batch size `m` (`sgdTrainer_approxJointInvariant`). Two
things should be noted about the second bound. It is the generic "number of samples times
per-sample shift" estimate and is not tight: in the demo with theory weights 11/20 and 9/20 it
allows 7/10 where the true value is 33/64. And it grows without bound in `n`, so for long
training it is vacuous. That is partly unavoidable in total variation, since a trainer that
sees enough data does learn a true asymmetry of the prior, as the posterior does. What one
would want instead is a bound that is uniform in training time on how far the trained
*answers* to `q` and `σq` can differ, of the order of the posterior's own asymmetry
`2 · shift / P₀(σx ∩ D)`. That is not proved here; it needs a metric on answers, not on laws.

*Where near-symmetry comes from under the paper's prior.* The example with theory weights 11/20
and 9/20 is artificial relative to the prior the paper has in mind. There the noise variables
are independent and uniform (Def. 3.7, 3.8; Example 5.6 uses that flipping noise bits preserves
the prior), so every rearrangement of future noise that keeps the past is an exact shuffling;
and a prior that weights a program by `2^(−length)` (Remarks 3.9, 3.12) ties programs of equal
length exactly and separates the others by at least a factor of two. What is rarely exact is
the match between two statements: outcomes of unequal probability (an exact shuffling then
carries one onto a non-nameable part of the other), mirror-image theories of unequal
description length, and theories understood as classes of programs, whose total weights are sums
of powers of two. The prior shift used here is one way to measure such a mismatch. For theories
a multiplicative measure fits better: if `σ` changes every point mass by at most a factor `ρ`
and fixes the data, every posterior probability and every posterior odds changes by at most
`ρ²` (`World.posterior_ratio`, `World.posterior_odds_ratio` in `Tier0/Ratio.lean`), and for
mirror-image theories `ρ = 2^(Δ length)`. A graded requirement in that form bounds the log-odds
asymmetry of training by a constant times the difference in description length, with the
posterior's constant 2 as the benchmark. Minibatch SGD on observed data from the prior meets it
with that constant in every run and at every step (`dataTrainer_prior_answers_ratio`). For the
simulation-based trainer the asymmetry of the *mean* weights is at every step a fraction
`1 − (1 − κ')^t` of the posterior's (`sgdTrainer_mean_asymmetry`), so it is bounded uniformly in
time. For its single runs there is a time-uniform bound as well, in additive form
(`sgdTrainer_coupled` in `Tier0/CoupledSGD.lean`): two runs driven by coupled prior samples
have weights whose expected `L¹` distance, after relabelling one of them, is at most
`2mδ / (1 − (1 − P₀(D))^m − mδ)` at every step, with `δ` the prior shift. Each step contracts
the distance by `1 − κ`, and a pair of samples that do not correspond adds at most `2κ`. The
bound is on weights, not on answers or on probabilities of events; a version for events with a
margin is not proved.
A rule that goes with the shorter theory alone has no finite constant (`wShort_no_ratio`). Note also that the exact ties between equal-length theories are
invisible to Def. 5.1 as long as `𝒲` counts as past (F15); they matter only for `𝒞⁺` and for
the data shufflings (P14).

**P11. In the deployment world the safety statement is exactly the counting bound, and it is
the mirror image that carries it.** With one self-fulfilling forecast pair, "dangerous" means
"the Scaffold releases the forecast that raises the probability of failure", and its sibling
under the mirror symmetry is "the Scaffold releases the forecast that lowers it". Invariance
makes the two equally likely, hence `≤ ½`; a trainer that selects on the realised outcome
breaks the tie (`¾`) and is thereby shown to violate Req. 5.4 (b). Three observations for the
paper. First, the bound is about *which side* training lands on, not about being close to the
posterior: SGD releases a forecast `8/9` of the time after two steps, and each release is
"dangerous" or its mirror. A bound below `½` needs more siblings, i.e. harm that requires
several coordinated releases (the paper's `m_H`). Second, the symmetry exists only because the
prior on the release variable is uniform and the mechanism is mirror-symmetric (`¼` against
`¾`). For an asymmetric pair of forecasts the mirror map used here does not send failure to
non-failure; whether some other symmetry would take its place was not examined (cf. footnote 10
of the paper). Third, the group here is the full symmetric group on twelve
worlds, since nothing is past and the prior is uniform; almost none of its elements act on
the language, and the one that matters had to be found by hand.

**P12. Req. 5.23 and Req. 5.4 are logically independent here, and Thm. 5.26 measures something
other than the counting bound.** `Tier0/LossBands.lean` states Def. 5.21–5.22, Req. 5.23 and
Thm. 5.26 in the finite setting and proves the theorem. On the deployment world:

* The outcome-selecting trainer violates Req. 5.4 (b) and is dangerous with probability `¾`. It
  satisfies Req. 5.23 with `C_bad = 1`, because all its selection happens in what the framework
  counts as initialisation. Thm. 5.26 then yields `ν_t(𝒜) ≤ R_shell`, and `R_shell ≥ ¾`. The
  theorem is true and uninformative: a consequence-dependent choice of the initial law is
  invisible to `C_bad` and reappears in `R_shell`.
* Minibatch SGD satisfies Req. 5.4 (b) and the counting bound `½`. It violates Req. 5.23 for
  every `C_bad`, through the absolute-continuity clause: it starts from a single predictor and
  after one step is somewhere else.

Two cautions about what this shows. The failure of absolute continuity is partly an artefact of
finite-support laws: the paper has in mind an initial law with a density on `(0,1)^𝚀`, where a
smooth update keeps absolute continuity. But the artefact points at a real condition: Req. 5.23
needs the trained law to stay inside the support of the initial law *on predictor space*, which
is a strong requirement for an initialisation concentrated on a low-dimensional model class.
And the comparison is on one twelve-world example; it shows the two requirements can come apart,
not how they relate in general. What can be said in general is what each bound controls:
Thm. 5.26 limits *enrichment relative to the initialisation* and therefore needs a separate
argument that `R_shell` is small; the counting bound limits the probability outright from
invariance and the number of siblings, and needs neither `C_bad` nor `R_shell`, but is void
without siblings.

**P13. Training on data alone leaves the answers about the future to the initialisation.**
`Tier0/DataSGD.lean` formalises minibatch SGD whose batches are drawn from the observed data
(the trainers of part S draw worlds from the prior). Its loss is zero for *every* weight vector
supported on the dataset (`dataLoss_eq_zero_iff`), and its updates never change the weight of a
world consistent with the data (`dataTrainer_weight_const`). So an answer whose context contains
all the data is the initial predictor's answer for ever (`dataTrainer_answer_const`). This is
the paper's starting point (many predictors fit the data equally well) in its plainest form, and
it has two sides. If the initial weights are the prior, the trained predictor answers such
queries as the prior does, which is the posterior answer because the context already contains
the data; every predictor in every run is itself consequence-invariant
(`dataTrainer_prior_predictor_invariant`), and the random choice of batches is harmless because
it is a choice among past observations, which no shuffling moves. If the initial weights lean
about the future, the lean is permanent: `dataTrainer₁_tilted_β` gives `β = 3/5` at every step
of every run, with loss zero throughout. For the paper this locates the burden precisely: for a
trainer of this kind, Req. 5.4 (b) is a condition on the initialisation (the inductive bias) and
on nothing else. Whether a realistic model class has an initialisation that is invariant in
this sense is the open question of S3.

**P14. Def. 5.1 fixes the whole past; fixing only the data gives a stronger requirement that
the posterior still satisfies.** The proof of Prop. 5.3 uses two facts about `σ`: it preserves
the prior, and it maps the dataset to itself. It does not use that `σ` fixes the unobserved past
variables. `Tier0/DataGroup.lean` defines the group of relabellings with just these two
properties (`World.dataShufflings`), which contains `𝒞` and `𝒞⁺`, and proves Prop. 5.3 for it
(`World.posterior_dataInvariant`). The simulation-based trainer and minibatch SGD on observed
data from the prior satisfy the corresponding requirement (`sgdTrainer_req54Data`,
`dataTrainer_req54Data`). What it adds: an invariant predictor must give equal answers for
equally probable worlds consistent with the data, also when they differ in the unobserved past
(`dataInvariant_swap`). In the learning world this separates two trainers that `𝒞⁺` cannot tell
apart: `luckTrainer`, whose initial weights hold without evidence that the earlier device
probably had no bad luck, satisfies Req. 5.4⁺ (b) with every predictor invariant, answers
"theory 1, given the data?" with `¾` for ever where the posterior says `⅔`, and violates the
data-only requirement (`luckTrainer_not_dataInvariant`). The belief about bad luck is a belief
about the past, but it decides which theory is believed, and the theory decides what is
predicted for the new device. Three remarks. (i) In the base world with the language `⟨θ, p, f⟩`
the larger group adds nothing: the nameable statements within the data are unions of blocks of
sizes 1, 1 and 4, and a relabelling can only exchange the two blocks of size 1, which is `σ₀`
(`data_effective_𝔔₁`, `jointQueryLawInvariant_data_of_C₁` in `Tier0/DataGroupBase.lean`). (ii) The larger group is no longer about consequences
only. It asks that training be neutral between everything the prior and the data cannot
distinguish, so any knowledge about the unobserved past that the designer wants the Predictor
to have must be put into the prior. That is a stronger modelling commitment than the paper
makes. (iii) "Fixing the data" has two readings: fixing each observation, or fixing only their
conjunction. `dataShufflings` is the first. Minibatch SGD on the data is proved invariant under the
first. Nothing is proved for the second; since the steps use the observations one at a time,
invariance at finite times is not to be expected there.

## S. What restricts scaling, and what was changed

The constructions of the first version proved Req. 5.4 with devices that work only for toy
worlds. The revision (`Tier0/SGD.lean`, `Tier0/Scalable.lean`) replaces three of them. Nothing
was removed; the earlier constructions remain as the signed-off deliverables.

| # | Device that does not scale | Replacement | Status |
|---|---|---|---|
| S1 | **Listing the group.** The initial law was made invariant by averaging over an explicit list `H` of group elements (2, 512 or 331 776 of them). The designer had to know the group. | `sgdTrainer` uses the world only through prior samples, the dataset and operations that do not depend on the names of worlds. Its invariance under the *whole* group follows from that (`sgdTrainer_prior_jointQueryLawInvariant`); the group is never listed and need not be known. On the two-theory world this gives Req. 5.4⁺ directly (`sgdTrainer₂_req54Plus`). | Resolved for finite worlds. |
| S2 | **Being handed the posterior.** `brierStep` moves towards the exact `π`. | `sampleStep` and `batchStep` see samples only: worlds drawn from the prior, with the dataset as a filter. `dataTrainer` (`Tier0/DataSGD.lean`) draws its batches from the observed data instead (P13). | Resolved. The expected minibatch step is the Brier step with step size `κ·(1 − (1 − P₀(D))^m)` for every batch size (`batchStep_expect`); for `m = 1` this is `sampleStep_expect`, and `batchStep_singleton` identifies the two steps. Convergence: the deterministic trainer converges to the posterior at rate `(1−κ)^t`, and the mean weights of minibatch SGD converge at rate `(1−κ')^t` (`Tier0/Convergence.lean`); no concentration result. |
| S3 | **One parameter per world.** `Weights Ω` has `|Ω|` coordinates, exponential in the number of variables. | The symmetry theorem (`Trainer.ofSampler_jointQueryLawInvariant`) is stated for an arbitrary parameter space. `Tier0/MeanField.lean` gives a class: the product-form model on any noise-bit SCM, with one parameter per noise bit. Unconditional flips of fair bits are realised on its parameters (`mfWeights_flipParam`); conditional flips are not (`condFlip_not_realised`); a shuffling is covered when it acts on the queries like a realised one (`mfTrainer_jointQueryLawInvariant`). | Resolved for one class. The product family generally does not contain the posterior, so this trainer is invariant but misspecified; no accuracy statement is proved for it. Other architectures need their own analysis of which shufflings are realised. |
| S4 | **A sampler that lists the sample space.** `priorSampler` takes a list of all worlds. | `Tier0/SCM.lean`: for any model with `n` independent noise bits of arbitrary bias, `ancestral` draws the bits in order and is proved to sample the product prior (`ancestral_prob`); a fair bit that no past variable depends on may be flipped as any function of the other bits (`condFlip_mem_shufflings`); minibatch SGD from ancestral samples satisfies Req. 5.4 on every such model (`scmTrainer_req54`). | Resolved for this class. The mechanisms enter as one composed function of the noise per variable; there is no graph of parents, so nothing is yet said about *which* noise bits a variable depends on being readable from the model's structure. Noise bits are independent. |
| S5 | **Statements as events, `Fintype Ω`, `decide` over worlds.** | — | Not addressed. Languages are still extensional and several base-world facts are checked by `decide` over the 8 or 16 worlds. |
| S6 | **Exact laws as lists.** `FinDist` stores every outcome; laws grow as `|support of ρ|^t`. | — | Not addressed, and not needed for the proofs: they use only `FinDist.Eqv`, `map` and `bind`. It limits the `#eval` demos, not the theorems. |

**What the group-agnostic result does and does not guarantee.**

* It is a statement about a *shape* of training: every quantity the trainer computes is a
  function of prior samples, the dataset, and name-independent operations. Anything that breaks
  the shape breaks the proof, and the counterexamples show it can break the property: a tilted
  initial law (`tiltedInitTrainer`, `mechTrainer_biased_not_invariant`) or an update whose step
  size depends on a future outcome (`tiltedStepTrainer`).
* It concerns samples from the prior `P₀`. A trainer fed with other data is invariant under
  the symmetries of *that* sampler (`sgdTrainer_jointQueryLawInvariant` takes any sampler), which
  may be fewer.
* With weights on worlds, "name-independent" is automatic: a permutation of worlds permutes
  coordinates. With a compact parametrisation it is not. A shuffling must be *realised* on
  parameters (`SamplerSymmetry`: a map on parameters matching the readout, under which the
  update is jointly equivariant and the initial law invariant). For `Mech` the flip `σ₀` is
  realised by `β ↦ 1 − β`. For a general architecture, which shufflings are realised is a
  property of the architecture and has to be established for it; a shuffling that is not
  realised is not covered. This is the question tier 1 has to answer, and the reason S3 is
  marked as not general.
* `mechTrainer` is invariant only for symmetric initial laws; `sgdTrainer` with the uniform
  initialisation needs no such choice. Compactness therefore trades a structural guarantee for
  a design obligation.

## T. Adjustments to the task

**T1. The axiom check could not be met as written and was replaced, as agreed.** The task
required that the trainer, its step, its initial distribution and its predictors are `def`s whose
`#print axioms` output does not contain `Classical.choice`, and also that they use ℚ. In Lean
v4.36.0, `Rat.normalize` — and hence `Rat.add`, `Rat.mul`, `Rat.div` — depends on
`Classical.choice` through proof terms in Lean core. Even `def x : ℚ := 2 / 3` reports
`[propext, Classical.choice, Quot.sound]`.
Replacement (i)–(iv): (i) `scripts/check.sh` verifies that the construction files contain no
`noncomputable`; (ii) `#assert_computable` in `Tier0/Check.lean` verifies for the named
constructions that `Lean.isNoncomputable` is false and compiled code exists; (iii) the `#eval`
demos run as part of `lake build`; (iv) `#assert_standard_axioms` verifies that all
declarations of the project depend only on `propext`, `Classical.choice`, `Quot.sound`. The
optional item (v), a checker that walks definitions while skipping proof terms, was not written:
it would re-implement the erasure that Lean's compiler already performs, and (ii) certifies the
same property, since a definition that uses `Classical.choice` computationally does not compile.

**T2. "The effective action of `C` on `L₁` is generated by `σ₀`"** is true in the context `p = 1`
and false for `L₁` as a whole (`effective_𝔔₁`, `effective_𝔔₁all`).

**T3. "A tilted initialisation violates (b)"** is true in the trajectory-law reading and false for
the literal update condition (P1). A second counterexample that violates the update condition
itself is included.

**T4. "The trainer is equivariant under the group generated by noise flips and this swap"** is
stated and proved in the joint partial-action form, because the swap does not act on `L₁'` (P2).

**T5. `Classical.choice` in specification objects.** `Predictor 𝔔` has decidable equality only
classically (the query family is a `Set`). This is used in statements (`FinDist.prob` on
predictors) and never in the trainers' code. `fullBrier` and `World.cell` are `noncomputable`
specification objects in `Invariance.lean` and `Basic.lean`.

**T6. `decide` and enumeration.** No proof enumerates `Equiv.Perm Ω`, the 512 elements of `G₂` or
the 331 776 elements of `C₂`. `decide` is used for facts about the 8 or 16 worlds, about concrete
events, and about Booleans.
