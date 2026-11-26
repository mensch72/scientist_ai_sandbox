import Tier0.BaseTrainer

/-!
# A trainer that never sees the posterior (item 5c)

`brierTrainer` is handed the exact posterior `π`.  The trainer here is not.  At every step it
draws one world `ω` from the prior `P₀`; if `ω` is inconsistent with the dataset `D` it does
nothing; otherwise it moves the weights a step of size `κ` towards the point mass at `ω`:
`w ↦ w − κ (w − δ_ω)`.  The step uses the world only through samples and the consistency test.

* `sampleStep_expect` — in expectation the step is the Brier step with step size `κ · P₀(D)`,
  so the trainer performs stochastic gradient descent on the same objective;
* `sampleTrainer_jointQueryLawInvariant` — Req. 5.4 (b) holds, by the same lifting lemma as
  before.  The only new ingredient is that the *law of the sample* is invariant under
  consequence shufflings (`priorSampler_map_eqv`): individual steps are not equivariant, the
  step distribution is.
-/

open scoped Pointwise

namespace Tier0

section Generic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V) (D : Finset Ω)

/-- One world drawn from the prior.  `worlds` is an explicit list of the sample space. -/
def priorSampler (worlds : List Ω) : FinDist Ω := ⟨worlds.map fun ω => (𝔚.prior.mass ω, ω)⟩

/-- The point mass at `ω`, as a weight vector. -/
def Weights.point (ω : Ω) : Weights Ω := fun ω' => if ω' = ω then 1 else 0

/-- **The sample step.**  If the sampled world `ω` is consistent with the dataset, move a step
of size `κ` towards the point mass at `ω`; otherwise leave the weights unchanged. -/
def sampleStep (κ : ℚ) (ω : Ω) (w : Weights Ω) : Weights Ω :=
  if ω ∈ D then fun ω' => w ω' - κ * (w ω' - Weights.point ω ω') else w

/-- **The sample-based trainer.**  Symmetrised initialisation as before; each step draws one
world from the prior and applies `sampleStep`. -/
def sampleTrainer (𝔔 : QueryFamily Ω) (κ : ℚ) (worlds : List Ω) (H : List (Equiv.Perm Ω))
    (μ₀ : FinDist (Weights Ω)) : Trainer 𝔔 (Weights Ω) where
  init := symInit H μ₀
  step := fun w => (priorSampler 𝔚 worlds).map fun ω => sampleStep D κ ω w
  readout := Weights.toPredictor 𝔔

/-- **The law of the sample is invariant**: pushing the prior sample forward along a
prior-preserving permutation gives the same distribution. -/
theorem priorSampler_map_eqv {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)
    {σ : Equiv.Perm Ω} (hσ : 𝔚.PreservesPrior σ) :
    FinDist.Eqv ((priorSampler 𝔚 worlds).map σ) (priorSampler 𝔚 worlds) := by
  have hm := (𝔚.preservesPrior_iff_mass σ).mp hσ
  have e : (priorSampler 𝔚 worlds).map σ =
      ⟨(worlds.map σ).map fun ω => (𝔚.prior.mass ω, ω)⟩ := by
    ext1
    simp [priorSampler, List.map_map, Function.comp_def, hm]
  rw [e]
  refine FinDist.eqv_of_perm (List.Perm.map _ ?_)
  exact (List.perm_ext_iff_of_nodup (hnd.map σ.injective) hnd).mpr fun ω =>
    ⟨fun _ => hall ω, fun _ => List.mem_map.mpr ⟨σ⁻¹ ω, hall _, by simp⟩⟩

omit [Fintype Ω] in
/-- A single sample step is equivariant *jointly* in the sample and the weights. -/
theorem sampleStep_shuffle {σ : Equiv.Perm Ω} (hσD : ∀ ω, σ ω ∈ D ↔ ω ∈ D) (κ : ℚ) (ω : Ω)
    (w : Weights Ω) :
    (sampleStep D κ (σ ω) w).shuffle σ = sampleStep D κ ω (w.shuffle σ) := by
  unfold sampleStep
  by_cases h : ω ∈ D
  · simp only [h, (hσD ω).mpr h, ↓reduceIte]
    funext ω'
    simp [Weights.shuffle, Weights.point, σ.injective.eq_iff]
  · simp only [h, mt (hσD ω).mp h, ↓reduceIte]

/-- Shuffling the weights by a consequence shuffling under which `H` is closed is a parameter
symmetry of the sample-based trainer. -/
theorem sampleTrainer_paramSymmetry {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) {τ : Equiv.Perm Ω} (hτ : τ ∈ 𝔚.shufflings)
    (hτH : ∀ h ∈ H, h * τ ∈ H) :
    (sampleTrainer 𝔚 D 𝔔 κ worlds H μ₀).ParamSymmetry (Weights.shuffle τ) where
  init_act := (symInit_shuffle hH μ₀ hτH).prob
  step_act := fun w => by
    have hτD : ∀ ω, τ ω ∈ D ↔ ω ∈ D := fun ω => hD _ _ (hτ.2 ω)
    have e : ((priorSampler 𝔚 worlds).map fun ω => sampleStep D κ ω w).map (Weights.shuffle τ) =
        ((priorSampler 𝔚 worlds).map (τ⁻¹ : Equiv.Perm Ω)).map
          fun ω => sampleStep D κ ω (w.shuffle τ) := by
      rw [FinDist.map_map, FinDist.map_map]
      congr 1
      funext ω
      have := sampleStep_shuffle D hτD κ (τ⁻¹ ω) w
      simpa using this
    have h1 : FinDist.Eqv
        (((priorSampler 𝔚 worlds).map fun ω => sampleStep D κ ω w).map (Weights.shuffle τ))
        ((priorSampler 𝔚 worlds).map fun ω => sampleStep D κ ω (w.shuffle τ)) := by
      rw [e]
      exact (priorSampler_map_eqv 𝔚 hnd hall (𝔚.shufflings.inv_mem hτ).1).map _
    exact h1.prob

/-- **Req. 5.4 (b) for the sample-based trainer**, joint partial-action form, under the same
hypotheses on `G` and `H` as for the Brier trainer. -/
theorem sampleTrainer_jointQueryLawInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, ∃ τ ∈ 𝔚.shufflings, (∀ h ∈ H, h * τ ∈ H) ∧
      ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = τ • q) :
    (sampleTrainer 𝔚 D 𝔔 κ worlds H μ₀).JointQueryLawInvariant G := by
  refine Trainer.jointQueryLawInvariant_of_paramSymmetry _ fun σ hσ => ?_
  obtain ⟨τ, hτ, hτH, hτq⟩ := hG σ hσ
  refine ⟨Weights.shuffle τ, sampleTrainer_paramSymmetry 𝔚 hD 𝔔 κ hnd hall hH μ₀ hτ hτH, ?_⟩
  intro w q hq hσq
  have e : σ • q = τ • q := hτq q hq hσq
  have hτq' : τ • q ∈ 𝔔.queries := e ▸ hσq
  show Weights.toPredictor 𝔔 (w.shuffle τ) ⟨q, hq⟩ = Weights.toPredictor 𝔔 w ⟨σ • q, hσq⟩
  rw [Weights.toPredictor_shuffle_apply 𝔔 τ w q hq hτq']
  exact congrArg _ (Subtype.ext e.symm)

/-- Hence its trajectory law is invariant. -/
theorem sampleTrainer_consequenceInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {worlds : List Ω} (hnd : worlds.Nodup)
    (hall : ∀ ω, ω ∈ worlds) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, ∃ τ ∈ 𝔚.shufflings, (∀ h ∈ H, h * τ ∈ H) ∧
      ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = τ • q) :
    (sampleTrainer 𝔚 D 𝔔 κ worlds H μ₀).ConsequenceInvariant G :=
  (sampleTrainer_jointQueryLawInvariant 𝔚 hD 𝔔 κ hnd hall hH μ₀ G hG).consequenceInvariant

/-! ### The sample step is an unbiased Brier step -/

theorem FinDist.expect_map {α β : Type*} (d : FinDist α) (f : α → β) (g : β → ℚ) :
    (d.map f).expect g = d.expect (g ∘ f) := by
  simp [FinDist.expect, List.map_map, Function.comp_def]

theorem priorSampler_expect {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)
    (g : Ω → ℚ) : (priorSampler 𝔚 worlds).expect g = ∑ ω, 𝔚.prior.mass ω * g ω := by
  have hfin : worlds.toFinset = Finset.univ := Finset.eq_univ_iff_forall.mpr fun ω =>
    List.mem_toFinset.mpr (hall ω)
  rw [← hfin, List.sum_toFinset _ hnd]
  simp [FinDist.expect, priorSampler, List.map_map, Function.comp_def]

/-- **In expectation, the sample step is the Brier step with step size `κ · P₀(D)`.**  The
sample-based trainer therefore performs stochastic gradient descent on the Brier distance to
the posterior, without ever being given the posterior. -/
theorem sampleStep_expect {worlds : List Ω} (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds)
    (κ : ℚ) (w : Weights Ω) (ω' : Ω) :
    ((priorSampler 𝔚 worlds).map fun ω => sampleStep D κ ω w).expect (fun w' => w' ω') =
      brierStep 𝔚 D (κ * 𝔚.prior.prob D) w ω' := by
  rw [FinDist.expect_map, priorSampler_expect 𝔚 hnd hall]
  have hterm : ∀ ω, 𝔚.prior.mass ω * ((fun w' : Weights Ω => w' ω') ∘
      fun ω => sampleStep D κ ω w) ω =
      𝔚.prior.mass ω * w ω' - κ * w ω' * (if ω ∈ D then 𝔚.prior.mass ω else 0) +
        κ * (if ω ∈ D then (if ω' = ω then 𝔚.prior.mass ω else 0) else 0) := by
    intro ω
    simp only [Function.comp, sampleStep, Weights.point]
    by_cases h : ω ∈ D <;> by_cases h' : ω' = ω <;> simp [h, h'] <;> ring
  rw [Finset.sum_congr rfl fun ω _ => hterm ω, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, 𝔚.prior.mass_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hD : (∑ ω, if ω ∈ D then 𝔚.prior.mass ω else 0) = 𝔚.prior.prob D := by
    rw [← Finset.sum_filter]; simp [FinPrior.prob]
  have hpt : (∑ ω, if ω ∈ D then (if ω' = ω then 𝔚.prior.mass ω else 0) else 0) =
      if ω' ∈ D then 𝔚.prior.mass ω' else 0 := by
    rw [Finset.sum_eq_single ω']
    · simp
    · intro ω _ hne
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ ω') h
  rw [hD, hpt]
  unfold brierStep World.posteriorMass
  by_cases hω' : ω' ∈ D
  · simp only [hω', ↓reduceIte]
    by_cases h0 : 𝔚.prior.prob D = 0
    · have hm : 𝔚.prior.mass ω' = 0 := by
        have h1 : 𝔚.prior.mass ω' ≤ 𝔚.prior.prob D :=
          Finset.single_le_sum (fun ω _ => 𝔚.prior.mass_nonneg ω) hω'
        exact le_antisymm (h0 ▸ h1) (𝔚.prior.mass_nonneg ω')
      simp [h0, hm]
    · field_simp
      ring
  · simp only [hω', ↓reduceIte]
    ring

end Generic

/-! ## The sample-based trainer on the base world -/

namespace Toy

/-- The eight worlds of the base world, listed. -/
def worlds₁ : List Ω₁ :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c =>
    ⟨a, b, c⟩

theorem worlds₁_nodup : worlds₁.Nodup := by decide

theorem mem_worlds₁ (ω : Ω₁) : ω ∈ worlds₁ := by
  rcases ω with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

/-- **The sample-based trainer on the base world**, symmetrised over `H₁ = [id, σ₀]`. -/
def sampleTrainer₁ (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) : Trainer 𝔔₁ (Weights Ω₁) :=
  sampleTrainer base D₁ 𝔔₁ κ worlds₁ H₁ μ₀

/-- Req. 5.4 (b), joint partial-action form, for the whole group `C₁`. -/
theorem sampleTrainer₁_jointQueryLawInvariant (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    (sampleTrainer₁ κ μ₀).JointQueryLawInvariant C₁ :=
  sampleTrainer_jointQueryLawInvariant base D₁_pastDetermined 𝔔₁ κ worlds₁_nodup mem_worlds₁
    H₁_nodup μ₀ C₁ fun _ hσ => C₁_effective_witness hσ

/-- **Req. 5.4 holds** for the objective `J₁` and the sample-based trainer. -/
theorem sampleTrainer₁_req54 (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    Req54 base J₁ (sampleTrainer₁ κ μ₀) :=
  ⟨J₁_objectiveInvariant, sampleTrainer₁_jointQueryLawInvariant κ μ₀⟩

/-- The law of `Q_t` is invariant at every step. -/
theorem sampleTrainer₁_lawInvariant (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) (t : ℕ) :
    (sampleTrainer₁ κ μ₀).LawInvariant C₁ t :=
  (sampleTrainer₁_jointQueryLawInvariant κ μ₀).consequenceInvariant.lawInvariant _ t

end Toy

end Tier0
