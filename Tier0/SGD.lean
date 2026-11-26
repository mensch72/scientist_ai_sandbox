import Tier0.SampleTrainer

/-!
# Sample-based training without knowledge of the group

The constructions of `Tier0/Trainer.lean` establish Req. 5.4 (b) with two devices that do not
scale: the initial law is made invariant by averaging over an explicit *list* of group elements,
and the update is handed the exact posterior.  This file replaces both by structure.

* `Trainer.ofSampler` — a trainer of the shape of stochastic gradient descent: a sampler `ρ`
  (of data points or minibatches), an update `upd : sample → parameter → parameter`, an initial
  law and a readout.  The parameter space is arbitrary.
* `SamplerSymmetry` — what a symmetry of such a trainer is: a map on parameters and a map on
  samples such that the initial law and the *law of the sample* are invariant and the update is
  equivariant jointly in sample and parameter.  No single update needs to be equivariant.
* `Trainer.ofSampler_jointQueryLawInvariant` — such symmetries give Req. 5.4 (b).
* `sgdTrainer` — minibatch SGD on weights: draw `m` worlds, keep those consistent with the
  dataset, step towards their empirical distribution.
* `sgdTrainer_prior_jointQueryLawInvariant` — **for every finite world, minibatch SGD from prior
  samples satisfies Req. 5.4 (b) for the whole group `𝒞`, with no list of group elements and no
  hypothesis on the group.**  The trainer is invariant because everything it touches — the
  prior sample, the dataset, an initialisation that depends only on the dataset — is.  Applied
  to the world with the model variables counted as future it gives Req. 5.4⁺.

The proofs use only that the sampler's law is invariant and that the operations performed on
samples and weights do not depend on the names of the worlds.
-/

open scoped Pointwise

namespace Tier0

/-! ## Independent samples -/

namespace FinDist

variable {α : Type*}

/-- `n` independent draws from `ρ`, as a list. -/
def iid (ρ : FinDist α) : ℕ → FinDist (List α)
  | 0 => pure []
  | n + 1 => ρ.bind fun a => (iid ρ n).map fun l => a :: l

/-- If the law of one draw is invariant under `f`, so is the law of `n` independent draws.
(Product structure; nothing is enumerated.) -/
theorem iid_map_eqv {ρ : FinDist α} {f : α → α} (h : Eqv (ρ.map f) ρ) (n : ℕ) :
    Eqv ((iid ρ n).map (List.map f)) (iid ρ n) := by
  induction n with
  | zero => exact Eqv.of_eq rfl
  | succ n ih =>
    have e1 : (iid ρ (n + 1)).map (List.map f) =
        ρ.bind fun a => ((iid ρ n).map (List.map f)).map fun l => f a :: l := by
      simp only [iid, map_bind, map_map]; rfl
    have e2 : (ρ.map f).bind (fun b => (iid ρ n).map fun l => b :: l) =
        ρ.bind fun a => (iid ρ n).map fun l => f a :: l := by
      rw [bind_map]
    rw [e1]
    refine (Eqv.bind (Eqv.refl _) fun a => ih.map _).trans ?_
    rw [← e2]
    exact h.bind fun _ => Eqv.refl _

end FinDist

/-! ## Trainers of stochastic-gradient shape, and their symmetries -/

section Abstract

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ S : Type*}

/-- A trainer of the shape of stochastic gradient descent: at each step draw a sample `s` from
`ρ` and replace the parameter `θ` by `upd s θ`. -/
def Trainer.ofSampler (init : FinDist Θ) (ρ : FinDist S) (upd : S → Θ → Θ)
    (readout : Θ → Predictor 𝔔) : Trainer 𝔔 Θ where
  init := init
  step := fun θ => ρ.map fun s => upd s θ
  readout := readout

/-- A symmetry of a sample-based trainer: maps on parameters and on samples such that the
initial law and the law of the sample are invariant, and the update is equivariant jointly in
the sample and the parameter. -/
structure SamplerSymmetry (init : FinDist Θ) (ρ : FinDist S) (upd : S → Θ → Θ) (actΘ : Θ → Θ)
    (actS : S → S) : Prop where
  init_inv : FinDist.Eqv (init.map actΘ) init
  sampler_inv : FinDist.Eqv (ρ.map actS) ρ
  upd_equiv : ∀ s θ, upd (actS s) (actΘ θ) = actΘ (upd s θ)

/-- A sampler symmetry is a parameter symmetry of the training process. -/
theorem SamplerSymmetry.paramSymmetry [DecidableEq Θ] {init : FinDist Θ} {ρ : FinDist S}
    {upd : S → Θ → Θ} {actΘ : Θ → Θ} {actS : S → S}
    (h : SamplerSymmetry init ρ upd actΘ actS) (readout : Θ → Predictor 𝔔) :
    (Trainer.ofSampler init ρ upd readout).ParamSymmetry actΘ where
  init_act := h.init_inv.prob
  step_act := fun θ => by
    have e : (ρ.map fun s => upd s θ).map actΘ = (ρ.map actS).map fun s => upd s (actΘ θ) := by
      rw [FinDist.map_map, FinDist.map_map]
      congr 1
      funext s
      exact (h.upd_equiv s θ).symm
    exact ((FinDist.Eqv.of_eq e).trans (h.sampler_inv.map _)).prob

/-- **Symmetry theorem for sample-based training.**  If every `σ ∈ G` is realised by a sampler
symmetry whose parameter map answers `q` as the original parameter answers `σq` (whenever both
are queries), then the trainer satisfies Req. 5.4 (b) for `G` in the joint partial-action
form.  The parameter space, the sampler and the update are arbitrary. -/
theorem Trainer.ofSampler_jointQueryLawInvariant [DecidableEq Θ] {G : Subgroup (Equiv.Perm Ω)}
    (init : FinDist Θ) (ρ : FinDist S) (upd : S → Θ → Θ) (readout : Θ → Predictor 𝔔)
    (h : ∀ σ ∈ G, ∃ (actΘ : Θ → Θ) (actS : S → S), SamplerSymmetry init ρ upd actΘ actS ∧
      ∀ θ (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries),
        readout (actΘ θ) ⟨q, hq⟩ = readout θ ⟨σ • q, hσq⟩) :
    (Trainer.ofSampler init ρ upd readout).JointQueryLawInvariant G := by
  refine Trainer.jointQueryLawInvariant_of_paramSymmetry _ fun σ hσ => ?_
  obtain ⟨actΘ, actS, hsym, hread⟩ := h σ hσ
  exact ⟨actΘ, hsym.paramSymmetry readout, hread⟩

end Abstract

/-! ## Minibatch SGD on weights -/

section SGD

variable {Ω : Type*} [DecidableEq Ω]

/-- The samples of a batch that are consistent with the dataset. -/
def consistent (D : Finset Ω) (batch : List Ω) : List Ω := batch.filter fun ω => ω ∈ D

/-- The empirical distribution of the consistent samples of a batch. -/
def empirical (D : Finset Ω) (batch : List Ω) : Weights Ω :=
  fun ω => ((consistent D batch).count ω : ℚ) / (consistent D batch).length

/-- **The minibatch step.**  If no sample of the batch is consistent with the dataset, do
nothing.  Otherwise move a step of size `κ` towards the empirical distribution of the consistent
samples. -/
def batchStep (D : Finset Ω) (κ : ℚ) (batch : List Ω) (w : Weights Ω) : Weights Ω :=
  if consistent D batch = [] then w
  else fun ω => w ω - κ * (w ω - empirical D batch ω)

/-- Uniform weights on the dataset: an initialisation that depends on nothing but `D`. -/
def Weights.uniformOn (D : Finset Ω) : Weights Ω := fun ω => if ω ∈ D then 1 / (D.card : ℚ) else 0

/-- **Minibatch SGD.**  Batches of `m` independent draws from the sampler `ρ`; initial law `μ`. -/
def sgdTrainer (𝔔 : QueryFamily Ω) (D : Finset Ω) (κ : ℚ) (ρ : FinDist Ω) (m : ℕ)
    (μ : FinDist (Weights Ω)) : Trainer 𝔔 (Weights Ω) :=
  Trainer.ofSampler μ (FinDist.iid ρ m) (batchStep D κ) (Weights.toPredictor 𝔔)

theorem consistent_map {D : Finset Ω} {τ : Equiv.Perm Ω} (hτ : ∀ ω, τ ω ∈ D ↔ ω ∈ D)
    (batch : List Ω) : consistent D (batch.map τ) = (consistent D batch).map τ := by
  unfold consistent
  rw [List.filter_map]
  congr 1
  exact List.filter_congr fun ω _ => by simp [hτ ω]

theorem uniformOn_shuffle {D : Finset Ω} {τ : Equiv.Perm Ω} (hτ : ∀ ω, τ ω ∈ D ↔ ω ∈ D) :
    (Weights.uniformOn D).shuffle τ = Weights.uniformOn D := by
  funext ω
  simp only [Weights.shuffle, Weights.uniformOn, hτ ω]

/-- The minibatch step does not depend on the names of the worlds: relabelling the batch and the
weights by a permutation that preserves the dataset relabels the result. -/
theorem batchStep_shuffle {D : Finset Ω} {τ : Equiv.Perm Ω} (hτ : ∀ ω, τ ω ∈ D ↔ ω ∈ D)
    (κ : ℚ) (batch : List Ω) (w : Weights Ω) :
    batchStep D κ (batch.map (τ⁻¹ : Equiv.Perm Ω)) (w.shuffle τ) =
      (batchStep D κ batch w).shuffle τ := by
  have hinv : ∀ ω, (τ⁻¹ : Equiv.Perm Ω) ω ∈ D ↔ ω ∈ D := fun ω => by
    rw [← hτ ((τ⁻¹ : Equiv.Perm Ω) ω)]; simp
  have hc : consistent D (batch.map (τ⁻¹ : Equiv.Perm Ω)) =
      (consistent D batch).map (τ⁻¹ : Equiv.Perm Ω) := consistent_map hinv batch
  have hemp : ∀ ω, empirical D (batch.map (τ⁻¹ : Equiv.Perm Ω)) ω = empirical D batch (τ ω) := by
    intro ω
    unfold empirical
    rw [hc, List.length_map]
    congr 2
    have := List.count_map_of_injective (consistent D batch) (τ⁻¹ : Equiv.Perm Ω)
      (τ⁻¹ : Equiv.Perm Ω).injective (τ ω)
    simpa using this
  unfold batchStep
  by_cases h : consistent D batch = []
  · simp only [hc, h, List.map_nil, ↓reduceIte]
  · have h' : consistent D (batch.map (τ⁻¹ : Equiv.Perm Ω)) ≠ [] := by
      rw [hc]; simpa using h
    simp only [h, h', ↓reduceIte]
    funext ω
    simp only [Weights.shuffle, hemp]

variable [Fintype Ω]

/-- **Minibatch SGD satisfies Req. 5.4 (b)** for every group `G` of permutations that preserve
the dataset, the law of the sampler and the initial law.  There is no list of group elements. -/
theorem sgdTrainer_jointQueryLawInvariant (𝔔 : QueryFamily Ω) (D : Finset Ω) (κ : ℚ)
    (ρ : FinDist Ω) (m : ℕ) (μ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hD : ∀ τ ∈ G, ∀ ω, τ ω ∈ D ↔ ω ∈ D)
    (hρ : ∀ τ ∈ G, FinDist.Eqv (ρ.map τ) ρ)
    (hμ : ∀ τ ∈ G, FinDist.Eqv (μ.map (Weights.shuffle τ)) μ) :
    (sgdTrainer 𝔔 D κ ρ m μ).JointQueryLawInvariant G := by
  refine Trainer.ofSampler_jointQueryLawInvariant _ _ _ _ fun σ hσ => ?_
  refine ⟨Weights.shuffle σ, List.map (σ⁻¹ : Equiv.Perm Ω), ⟨hμ σ hσ, ?_, ?_⟩, ?_⟩
  · exact FinDist.iid_map_eqv (hρ σ⁻¹ (G.inv_mem hσ)) m
  · intro batch w
    exact batchStep_shuffle (hD σ hσ) κ batch w
  · intro w q hq hσq
    exact Weights.toPredictor_shuffle_apply 𝔔 σ w q hq hσq

/-! ### Positivity and coherence -/

omit [Fintype Ω] in
theorem empirical_nonneg (D : Finset Ω) (batch : List Ω) (ω : Ω) : 0 ≤ empirical D batch ω := by
  unfold empirical; positivity

omit [Fintype Ω] in
theorem batchStep_posOn {D : Finset Ω} {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (batch : List Ω)
    {w : Weights Ω} (hw : w.PosOn D) : (batchStep D κ batch w).PosOn D := by
  unfold batchStep
  split_ifs
  · exact hw
  · have e : ∀ ω, w ω - κ * (w ω - empirical D batch ω) =
        (1 - κ) * w ω + κ * empirical D batch ω := fun ω => by ring
    refine ⟨fun ω => ?_, fun ω hω => ?_⟩
    · show 0 ≤ w ω - κ * (w ω - empirical D batch ω)
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) (hw.1 ω))
        (mul_nonneg hκ.1 (empirical_nonneg D batch ω))
    · show 0 < w ω - κ * (w ω - empirical D batch ω)
      rw [e]
      exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hw.2 ω hω))
        (mul_nonneg hκ.1 (empirical_nonneg D batch ω))

omit [Fintype Ω] in
theorem uniformOn_posOn (D : Finset Ω) : (Weights.uniformOn D).PosOn D := by
  refine ⟨fun ω => ?_, fun ω hω => ?_⟩
  · unfold Weights.uniformOn; split_ifs <;> positivity
  · have hcard : 0 < (D.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨ω, hω⟩
    simp only [Weights.uniformOn, hω, ↓reduceIte]
    positivity

omit [Fintype Ω] in
/-- The predictors produced by minibatch SGD from positive weights are coherent. -/
theorem sgdTrainer_coherent {D : Finset Ω} (𝔔 : QueryFamily Ω) (h𝔔 : ∀ q ∈ 𝔔.queries, q.1 ⊆ D) {κ : ℚ}
    (hκ : 0 ≤ κ ∧ κ < 1) (ρ : FinDist Ω) (m : ℕ) {μ : FinDist (Weights Ω)}
    (hμ : ∀ p ∈ μ.outcomes, p.2.PosOn D) (t : ℕ) :
    ∀ p ∈ ((sgdTrainer 𝔔 D κ ρ m μ).law t).outcomes, p.2.Coherent := by
  intro p hp
  simp only [Trainer.law, FinDist.map_outcomes, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  have hpos : r.2.PosOn D := by
    refine Trainer.paramLaw_forall _ (fun w : Weights Ω => w.PosOn D) hμ ?_ t r hr
    intro w hw q hq
    simp only [sgdTrainer, Trainer.ofSampler, FinDist.map_outcomes, List.mem_map] at hq
    obtain ⟨s, _, rfl⟩ := hq
    exact batchStep_posOn hκ s.2 hw
  exact hpos.coherent 𝔔 h𝔔

/-! ### Prior samples: invariance under the whole group, for every finite world -/

variable {V : Type*} (𝔚 : World Ω V)

/-- **Group-agnostic invariance.**  In any finite world, minibatch SGD from prior samples,
started from an initial law that the consequence shufflings preserve, satisfies Req. 5.4 (b) for
the *whole* group `𝒞` — on every query family, for every batch size and step size. -/
theorem sgdTrainer_prior_jointQueryLawInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) (m : ℕ) (μ : FinDist (Weights Ω))
    (hμ : ∀ τ ∈ 𝔚.shufflings, FinDist.Eqv (μ.map (Weights.shuffle τ)) μ) :
    (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).JointQueryLawInvariant 𝔚.shufflings :=
  sgdTrainer_jointQueryLawInvariant 𝔔 D κ _ m μ 𝔚.shufflings
    (fun _ hτ ω => hD _ _ (hτ.2 ω))
    (fun _ hτ => priorSampler_map_eqv 𝔚 hnd hall hτ.1) hμ

/-- The uniform initialisation on the dataset is preserved by every consequence shuffling. -/
theorem uniformOn_init_invariant {D : Finset Ω} (hD : 𝔚.PastDetermined D) :
    ∀ τ ∈ 𝔚.shufflings, FinDist.Eqv
      ((FinDist.pure (Weights.uniformOn D)).map (Weights.shuffle τ))
      (FinDist.pure (Weights.uniformOn D)) := fun τ hτ => by
  rw [FinDist.pure_map, uniformOn_shuffle fun ω => hD _ _ (hτ.2 ω)]
  exact FinDist.Eqv.refl _

/-- **Req. 5.4 for minibatch SGD**, in every finite world: prior samples, uniform
initialisation on the dataset, the full Brier objective. -/
theorem sgdTrainer_req54 {D : Finset Ω} (hD : 𝔚.PastDetermined D) (𝔔 : QueryFamily Ω) (κ : ℚ)
    {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds) (m : ℕ) :
    Req54 𝔚 (fullBrier 𝔚 D 𝔔)
      (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m (FinDist.pure (Weights.uniformOn D))) :=
  ⟨fullBrier_objectiveInvariant 𝔚 hD 𝔔,
    sgdTrainer_prior_jointQueryLawInvariant 𝔚 hD 𝔔 κ hnd hall m _
      (uniformOn_init_invariant 𝔚 hD)⟩

/-- **Req. 5.4⁺ for minibatch SGD**, in every finite world whose dataset is determined by the
past variables other than the model variables.  No enumeration of the strengthened group is
involved. -/
theorem sgdTrainer_req54Plus {D : Finset Ω} (hD : 𝔚.forgetModel.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) (m : ℕ) :
    Req54Plus 𝔚 (fullBrier 𝔚 D 𝔔)
      (sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m (FinDist.pure (Weights.uniformOn D))) :=
  sgdTrainer_req54 𝔚.forgetModel hD 𝔔 κ hnd hall m

end SGD

/-! ## The minibatch step is an unbiased gradient step

`batchStep` on a one-element batch is the single-sample step of `Tier0/SampleTrainer.lean`.  For
any batch size `m`, the expected minibatch step is the Brier step towards the posterior with
step size `κ · (1 − (1 − P₀(D))^m)`; the factor is the probability that the batch contains at
least one sample consistent with the dataset.  So `sgdTrainer` performs stochastic gradient
descent on the Brier distance `½ ∑_ω (w ω − π ω)²` to the posterior, which it is never given. -/

section Expectation

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V) (D : Finset Ω)

omit [Fintype Ω] in
theorem consistent_cons (a : Ω) (l : List Ω) :
    consistent D (a :: l) = if a ∈ D then a :: consistent D l else consistent D l := by
  unfold consistent
  by_cases h : a ∈ D <;> simp [h]

omit [Fintype Ω] in
/-- **A batch of one sample.**  The minibatch step on `[ω]` is the single-sample step. -/
theorem batchStep_singleton (κ : ℚ) (ω : Ω) (w : Weights Ω) :
    batchStep D κ [ω] w = sampleStep D κ ω w := by
  unfold batchStep sampleStep
  by_cases h : ω ∈ D
  · have hc : consistent D [ω] = [ω] := by simp [consistent, h]
    have hne : consistent D [ω] ≠ [] := by rw [hc]; simp
    have hemp : ∀ ω', empirical D [ω] ω' = Weights.point ω ω' := by
      intro ω'
      unfold empirical Weights.point
      rw [hc]
      by_cases h' : ω' = ω
      · subst h'; simp
      · have : ω ≠ ω' := fun e => h' e.symm
        simp [h', this]
    simp only [hne, h, ↓reduceIte]
    funext ω'
    rw [hemp]
  · have hc : consistent D [ω] = [] := by simp [consistent, h]
    simp only [hc, h, ↓reduceIte]

/-- The prior masses of a two-valued function of membership in `D`. -/
theorem sum_mass_ite (x y : ℚ) :
    ∑ a, 𝔚.prior.mass a * (if a ∈ D then x else y) =
      𝔚.prior.prob D * x + (1 - 𝔚.prior.prob D) * y := by
  have hD : (∑ a, if a ∈ D then 𝔚.prior.mass a else 0) = 𝔚.prior.prob D := by
    rw [← Finset.sum_filter]; simp [FinPrior.prob]
  have h : ∀ a, 𝔚.prior.mass a * (if a ∈ D then x else y) =
      (if a ∈ D then 𝔚.prior.mass a else 0) * x +
        (𝔚.prior.mass a - (if a ∈ D then 𝔚.prior.mass a else 0)) * y := by
    intro a
    by_cases h : a ∈ D <;> simp [h]
  rw [Finset.sum_congr rfl fun a _ => h a, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_sub_distrib, hD, 𝔚.prior.mass_sum]

theorem sum_mass_point {ω' : Ω} (hω' : ω' ∈ D) (A : ℚ) :
    ∑ a, 𝔚.prior.mass a * (if a ∈ D then (if a = ω' then A else 0) else 0) =
      𝔚.prior.mass ω' * A := by
  rw [Finset.sum_eq_single ω']
  · simp [hω']
  · intro a _ hne
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ ω') h

/-- `π(ω) · P₀(D) = P₀(ω)` for `ω ∈ D`. -/
theorem posteriorMass_mul_prob {ω' : Ω} (hω' : ω' ∈ D) :
    𝔚.posteriorMass D ω' * 𝔚.prior.prob D = 𝔚.prior.mass ω' := by
  simp only [World.posteriorMass, hω', ↓reduceIte]
  by_cases h0 : 𝔚.prior.prob D = 0
  · have h1 : 𝔚.prior.mass ω' ≤ 𝔚.prior.prob D :=
      Finset.single_le_sum (fun ω _ => 𝔚.prior.mass_nonneg ω) hω'
    have hm : 𝔚.prior.mass ω' = 0 := le_antisymm (h0 ▸ h1) (𝔚.prior.mass_nonneg ω')
    simp [h0, hm]
  · field_simp

variable {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)
include hnd hall

/-- Expectation over `n + 1` independent prior samples, by conditioning on the first. -/
theorem iid_prior_expect_succ (n : ℕ) (g : List Ω → ℚ) :
    (FinDist.iid (priorSampler 𝔚 worlds) (n + 1)).expect g =
      ∑ a, 𝔚.prior.mass a *
        (FinDist.iid (priorSampler 𝔚 worlds) n).expect fun l => g (a :: l) := by
  rw [FinDist.iid, FinDist.expect_bind, priorSampler_expect 𝔚 hnd hall]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [FinDist.expect_map]
  rfl

theorem iid_prior_expect_one (n : ℕ) :
    (FinDist.iid (priorSampler 𝔚 worlds) n).expect (fun _ => 1) = 1 := by
  induction n with
  | zero => exact FinDist.expect_pure _ _
  | succ n ih =>
    rw [iid_prior_expect_succ 𝔚 hnd hall]
    simp only [ih, mul_one]
    exact 𝔚.prior.mass_sum

/-- The probability that none of `n` prior samples is consistent with the dataset. -/
theorem iid_prior_expect_empty (n : ℕ) :
    (FinDist.iid (priorSampler 𝔚 worlds) n).expect
        (fun l => if consistent D l = [] then 1 else 0) = (1 - 𝔚.prior.prob D) ^ n := by
  induction n with
  | zero => rw [FinDist.iid, FinDist.expect_pure]; simp [consistent]
  | succ n ih =>
    rw [iid_prior_expect_succ 𝔚 hnd hall]
    have h : ∀ a, (FinDist.iid (priorSampler 𝔚 worlds) n).expect
        (fun l => if consistent D (a :: l) = [] then (1 : ℚ) else 0) =
        if a ∈ D then 0 else (1 - 𝔚.prior.prob D) ^ n := by
      intro a
      by_cases ha : a ∈ D
      · simp only [consistent_cons, ha, ↓reduceIte, List.cons_ne_nil]
        simp [FinDist.expect]
      · simp only [consistent_cons, ha, ↓reduceIte]
        exact ih
    rw [Finset.sum_congr rfl fun a _ => by rw [h a], sum_mass_ite]
    ring

/-- **Exchangeability, in the form needed.**  For `ω ∈ D`, any weighting `h` of the number of
consistent samples and any offset `k₀`: the expected weighted count of `ω` among the consistent
samples is `π(ω)` times the expected weighted number of consistent samples. -/
theorem iid_prior_expect_count {ω' : Ω} (hω' : ω' ∈ D) (n : ℕ) :
    ∀ (h : ℕ → ℚ) (k₀ : ℕ),
      (FinDist.iid (priorSampler 𝔚 worlds) n).expect
          (fun l => h (k₀ + (consistent D l).length) * ((consistent D l).count ω' : ℚ)) =
        𝔚.posteriorMass D ω' * (FinDist.iid (priorSampler 𝔚 worlds) n).expect
          (fun l => h (k₀ + (consistent D l).length) * ((consistent D l).length : ℚ)) := by
  induction n with
  | zero =>
    intro h k₀
    rw [FinDist.iid, FinDist.expect_pure, FinDist.expect_pure]
    simp [consistent]
  | succ n ih =>
    intro h k₀
    let A₁ : ℚ := (FinDist.iid (priorSampler 𝔚 worlds) n).expect fun l => h (k₀ + 1 + (consistent D l).length)
    let B₁ : ℚ := (FinDist.iid (priorSampler 𝔚 worlds) n).expect fun l => h (k₀ + 1 + (consistent D l).length) * ((consistent D l).length : ℚ)
    let B₀ : ℚ := (FinDist.iid (priorSampler 𝔚 worlds) n).expect fun l => h (k₀ + (consistent D l).length) * ((consistent D l).length : ℚ)
    have hL : ∀ a, (FinDist.iid (priorSampler 𝔚 worlds) n).expect (fun l => h (k₀ + (consistent D (a :: l)).length) *
          ((consistent D (a :: l)).count ω' : ℚ)) =
        (if a ∈ D then (if a = ω' then A₁ else 0) else 0) +
          (if a ∈ D then 𝔚.posteriorMass D ω' * B₁ else 𝔚.posteriorMass D ω' * B₀) := by
      intro a
      by_cases ha : a ∈ D
      · simp only [ha, ↓reduceIte]
        have e : (fun l => h (k₀ + (consistent D (a :: l)).length) *
              ((consistent D (a :: l)).count ω' : ℚ)) =
            fun l => (if a = ω' then 1 else 0) * h (k₀ + 1 + (consistent D l).length) +
              h (k₀ + 1 + (consistent D l).length) * ((consistent D l).count ω' : ℚ) := by
          funext l
          have hk : k₀ + ((consistent D l).length + 1) = k₀ + 1 + (consistent D l).length := by
            omega
          simp only [consistent_cons, ha, ↓reduceIte, List.length_cons, List.count_cons, hk]
          by_cases hω : a = ω'
          · subst hω; simp; ring
          · have : (a == ω') = false := by simpa using hω
            simp [hω, this]
        rw [e, FinDist.expect_add, FinDist.expect_mul_left, ih h (k₀ + 1)]
        by_cases hω : a = ω' <;> simp [hω, A₁, B₁]
      · simp only [ha, ↓reduceIte, zero_add]
        have e : (fun l => h (k₀ + (consistent D (a :: l)).length) *
              ((consistent D (a :: l)).count ω' : ℚ)) =
            fun l => h (k₀ + (consistent D l).length) * ((consistent D l).count ω' : ℚ) := by
          funext l
          simp only [consistent_cons, ha, ↓reduceIte]
        rw [e, ih h k₀]
    have hR : ∀ a, (FinDist.iid (priorSampler 𝔚 worlds) n).expect (fun l => h (k₀ + (consistent D (a :: l)).length) *
          ((consistent D (a :: l)).length : ℚ)) = if a ∈ D then B₁ + A₁ else B₀ := by
      intro a
      by_cases ha : a ∈ D
      · simp only [ha, ↓reduceIte]
        have e : (fun l => h (k₀ + (consistent D (a :: l)).length) *
              ((consistent D (a :: l)).length : ℚ)) =
            fun l => h (k₀ + 1 + (consistent D l).length) * ((consistent D l).length : ℚ) +
              h (k₀ + 1 + (consistent D l).length) := by
          funext l
          have hk : k₀ + ((consistent D l).length + 1) = k₀ + 1 + (consistent D l).length := by
            omega
          simp only [consistent_cons, ha, ↓reduceIte, List.length_cons, hk]
          push_cast
          ring
        rw [e, FinDist.expect_add]
      · simp only [ha, ↓reduceIte]
        have e : (fun l => h (k₀ + (consistent D (a :: l)).length) *
              ((consistent D (a :: l)).length : ℚ)) =
            fun l => h (k₀ + (consistent D l).length) * ((consistent D l).length : ℚ) := by
          funext l
          simp only [consistent_cons, ha, ↓reduceIte]
        rw [e]
    rw [iid_prior_expect_succ 𝔚 hnd hall, iid_prior_expect_succ 𝔚 hnd hall]
    simp only [hL, hR, mul_add, Finset.sum_add_distrib]
    rw [sum_mass_point 𝔚 D hω', sum_mass_ite, sum_mass_ite,
      ← posteriorMass_mul_prob 𝔚 D hω']
    ring

/-- **The expected minibatch step is a Brier step.**  For batches of `m` independent prior
samples, the expectation of `batchStep` is the Brier step towards the posterior with step size
`κ · (1 − (1 − P₀(D))^m)`. -/
theorem batchStep_expect (κ : ℚ) (w : Weights Ω) (m : ℕ) (ω' : Ω) :
    ((FinDist.iid (priorSampler 𝔚 worlds) m).map fun b => batchStep D κ b w).expect
        (fun w' => w' ω') =
      brierStep 𝔚 D (κ * (1 - (1 - 𝔚.prior.prob D) ^ m)) w ω' := by
  let e : List Ω → ℚ := fun b => if consistent D b = [] then 1 else 0
  let hK : ℕ → ℚ := fun k => ((k : ℚ))⁻¹
  -- pointwise form of the step
  have hpt : ∀ b, batchStep D κ b w ω' =
      (w ω' - κ * w ω') * 1 + (κ * w ω') * e b +
        κ * (hK (0 + (consistent D b).length) * ((consistent D b).count ω' : ℚ)) := by
    intro b
    by_cases hc : consistent D b = []
    · simp only [batchStep, hc, ↓reduceIte, e]
      simp
    · simp only [batchStep, hc, ↓reduceIte, e, empirical, hK, zero_add]
      rw [div_eq_inv_mul]
      ring
  have hlen : ∀ b, hK (0 + (consistent D b).length) * ((consistent D b).length : ℚ) =
      1 + (-1) * e b := by
    intro b
    by_cases hc : consistent D b = []
    · simp [hc, e, hK]
    · have : ((consistent D b).length : ℚ) ≠ 0 := by
        simpa using hc
      simp [hc, e, hK, this]
  have hcount : (FinDist.iid (priorSampler 𝔚 worlds) m).expect (fun b => hK (0 + (consistent D b).length) *
      ((consistent D b).count ω' : ℚ)) =
      𝔚.posteriorMass D ω' * (1 - (1 - 𝔚.prior.prob D) ^ m) := by
    by_cases hω' : ω' ∈ D
    · rw [iid_prior_expect_count 𝔚 D hnd hall hω' m hK 0]
      rw [funext hlen, FinDist.expect_add, FinDist.expect_mul_left,
        iid_prior_expect_one 𝔚 hnd hall, iid_prior_expect_empty 𝔚 D hnd hall]
      ring
    · have hz : ∀ b, ((consistent D b).count ω' : ℚ) = 0 := by
        intro b
        have : ω' ∉ consistent D b := fun hmem => hω' (by
          simpa using (List.mem_filter.mp hmem).2)
        simp [List.count_eq_zero_of_not_mem this]
      have hπ : 𝔚.posteriorMass D ω' = 0 := by simp [World.posteriorMass, hω']
      rw [hπ, zero_mul]
      simp [hz, FinDist.expect]
  rw [FinDist.expect_map]
  show (FinDist.iid (priorSampler 𝔚 worlds) m).expect (fun b => batchStep D κ b w ω') = _
  rw [funext hpt, FinDist.expect_add, FinDist.expect_add, FinDist.expect_mul_left,
    FinDist.expect_mul_left, FinDist.expect_mul_left, iid_prior_expect_one 𝔚 hnd hall,
    iid_prior_expect_empty 𝔚 D hnd hall, hcount]
  unfold brierStep
  ring

/-- The same statement for the trainer: the expected step of `sgdTrainer` from prior samples is
the Brier step with step size `κ · (1 − (1 − P₀(D))^m)`. -/
theorem sgdTrainer_step_expect (𝔔 : QueryFamily Ω) (κ : ℚ) (m : ℕ) (μ : FinDist (Weights Ω))
    (w : Weights Ω) (ω' : Ω) :
    ((sgdTrainer 𝔔 D κ (priorSampler 𝔚 worlds) m μ).step w).expect (fun w' => w' ω') =
      brierStep 𝔚 D (κ * (1 - (1 - 𝔚.prior.prob D) ^ m)) w ω' :=
  batchStep_expect 𝔚 D hnd hall κ w m ω'

end Expectation

end Tier0
