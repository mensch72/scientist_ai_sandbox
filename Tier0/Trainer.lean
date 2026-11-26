import Tier0.Invariance

/-!
# The construction: a consequence-invariant Brier trainer (generic part)

For any finite world, any dataset `D` determined by the past, and any query family, we define a
computable trainer and prove Req. 5.4 (b) for it.

* **Parameters** are rational weights on the worlds of `Ω` (`Weights Ω`).  Worlds are the atoms of
  the finest language, so this parametrises coherent predictors on *every* language over `Ω` at
  once; the predictor is read out by normalisation and ratios (`Weights.toPredictor`).
* A shuffling `σ` **acts on parameters** by permuting the worlds (`Weights.shuffle`).
* The **update** is one deterministic gradient step on the Brier (squared-error) distance to the
  posterior point masses (`brierStep`).  It commutes with every consequence shuffling.
* The **initial distribution** is any finite distribution `μ₀`, symmetrised over a finite list `H`
  of shufflings: each drawn weight vector is replaced by a uniformly chosen `H`-image (`symInit`).

**What this construction does and does not show.**  `brierStep` moves the weights towards the
*exact posterior* `π`, which is handed to the trainer.  Its equivariance is therefore nothing more
than Prop. 5.3 (`π` is invariant) together with linearity of the update in `(w, π)`; and the
invariance of the process is the invariance of the initial law carried along by an equivariant
map.  The construction shows that Req. 5.4 (b) is satisfiable by a computable process and how the
proof is organised (parameter symmetry ⇒ trajectory-law invariance); it does not show that a
trainer that only sees data satisfies it.  For a trainer that never sees `π`, see
`Tier0/SampleTrainer.lean`.

The base-world instance is in `Tier0/BaseTrainer.lean`, the two-theory instance in
`Tier0/TwoTrainer.lean`.
-/

open scoped Pointwise

namespace Tier0

variable {Ω : Type*} [DecidableEq Ω]

/-- Parameters: a rational weight for every world. -/
abbrev Weights (Ω : Type*) := Ω → ℚ

namespace Weights

/-- Total weight of an event. -/
def mass (w : Weights Ω) (E : Finset Ω) : ℚ := ∑ ω ∈ E, w ω

/-- The coherent predictor of a weight vector, by normalisation and ratios:
`Q(y | x) = w(y ∩ x) / w(x)`. -/
def toPredictor (𝔔 : QueryFamily Ω) (w : Weights Ω) : Predictor 𝔔 :=
  fun q => w.mass (q.1.2 ∩ q.1.1) / w.mass q.1.1

/-- `σ` acts on parameters by permuting the worlds. -/
def shuffle (σ : Equiv.Perm Ω) (w : Weights Ω) : Weights Ω := fun ω => w (σ ω)

/-- The mass of an event under shuffled weights is the mass of the image event. -/
theorem mass_shuffle (σ : Equiv.Perm Ω) (w : Weights Ω) (E : Finset Ω) :
    (w.shuffle σ).mass E = w.mass (σ • E) := by
  unfold mass shuffle
  rw [Finset.smul_finset_def, Finset.sum_image]
  · rfl
  · intro a _ b _ hab
    exact σ.injective hab

/-- The answer of the shuffled weights to a query `q` is the answer of the original weights to
`σq`, whenever both are queries.  No assumption that `σ` maps the whole family to itself. -/
theorem toPredictor_shuffle_apply (𝔔 : QueryFamily Ω) (σ : Equiv.Perm Ω) (w : Weights Ω)
    (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries) :
    toPredictor 𝔔 (w.shuffle σ) ⟨q, hq⟩ = toPredictor 𝔔 w ⟨σ • q, hσq⟩ := by
  show (w.shuffle σ).mass (q.2 ∩ q.1) / (w.shuffle σ).mass q.1 =
    w.mass ((σ • q).2 ∩ (σ • q).1) / w.mass (σ • q).1
  rw [mass_shuffle, mass_shuffle, Finset.smul_finset_inter]
  rfl

omit [DecidableEq Ω] in
theorem shuffle_mul (h τ : Equiv.Perm Ω) (w : Weights Ω) :
    (w.shuffle h).shuffle τ = w.shuffle (h * τ) := rfl

/-- Reading out after shuffling the parameters is applying `σ` to the predictor. -/
theorem toPredictor_shuffle (𝔔 : QueryFamily Ω) (σ : 𝔔.stabilizer) (w : Weights Ω) :
    toPredictor 𝔔 (w.shuffle σ) = (toPredictor 𝔔 w).shuffle σ := by
  ext q
  exact toPredictor_shuffle_apply 𝔔 σ w q.1 q.2 _

/-- Nonnegative weights that give positive mass to every context yield a coherent predictor. -/
theorem toPredictor_coherent (𝔔 : QueryFamily Ω) (w : Weights Ω) (hw : ∀ ω, 0 ≤ w ω)
    (hpos : ∀ q ∈ 𝔔.queries, 0 < w.mass q.1) : (toPredictor 𝔔 w).Coherent := by
  have hm : ∀ E : Finset Ω, 0 ≤ w.mass E := fun E => Finset.sum_nonneg fun ω _ => hw ω
  refine ⟨fun q => div_nonneg (hm _) (hm _), ?_, ?_, ?_, ?_⟩
  · intro x h
    show w.mass (x ∩ x) / w.mass x = 1
    rw [Finset.inter_self, div_self (hpos _ h).ne']
  · intro x y h h'
    show w.mass (y ∩ x) / w.mass x = w.mass (y ∩ x ∩ x) / w.mass x
    rw [Finset.inter_assoc, Finset.inter_self]
  · intro x y z hy hz hyz hdisj
    show w.mass ((y ∪ z) ∩ x) / w.mass x = w.mass (y ∩ x) / w.mass x + w.mass (z ∩ x) / w.mass x
    rw [Finset.union_inter_distrib_right, ← add_div]
    congr 1
    exact Finset.sum_union (hdisj.mono Finset.inter_subset_left Finset.inter_subset_left)
  · intro x z y hz hy hzy hyz hzx
    show w.mass (y ∩ x) / w.mass x = w.mass (y ∩ z) / w.mass z * (w.mass (z ∩ x) / w.mass x)
    rw [Finset.inter_eq_left.mpr (hyz.trans hzx), Finset.inter_eq_left.mpr hyz,
      Finset.inter_eq_left.mpr hzx]
    have hz0 : w.mass z ≠ 0 := (hpos _ hzy).ne'
    field_simp

end Weights

section Construction

variable [Fintype Ω] {V : Type*} (𝔚 : World Ω V) (D : Finset Ω)

/-- The posterior point masses `π(ω) = P₀(ω | D)`. -/
def World.posteriorMass : Weights Ω :=
  fun ω => if ω ∈ D then 𝔚.prior.mass ω / 𝔚.prior.prob D else 0

theorem World.posteriorMass_mass (E : Finset Ω) :
    (𝔚.posteriorMass D).mass E = 𝔚.prior.prob (E ∩ D) / 𝔚.prior.prob D := by
  unfold Weights.mass World.posteriorMass FinPrior.prob
  rw [Finset.sum_ite_mem, Finset.sum_div]

omit [DecidableEq Ω] in
theorem FinPrior.prob_nonneg (P : FinPrior Ω) (E : Finset Ω) : 0 ≤ P.prob E :=
  Finset.sum_nonneg fun ω _ => P.mass_nonneg ω

omit [DecidableEq Ω] in
theorem FinPrior.prob_mono (P : FinPrior Ω) {E F : Finset Ω} (h : E ⊆ F) : P.prob E ≤ P.prob F :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun ω _ _ => P.mass_nonneg ω

/-- The posterior predictor is the readout of the posterior point masses. -/
theorem World.posterior_eq_toPredictor (𝔔 : QueryFamily Ω) :
    𝔚.posterior D 𝔔 = Weights.toPredictor 𝔔 (𝔚.posteriorMass D) := by
  ext q
  show 𝔚.prior.prob (q.1.2 ∩ q.1.1 ∩ D) / 𝔚.prior.prob (q.1.1 ∩ D) =
    (𝔚.posteriorMass D).mass (q.1.2 ∩ q.1.1) / (𝔚.posteriorMass D).mass q.1.1
  rw [𝔚.posteriorMass_mass, 𝔚.posteriorMass_mass]
  by_cases h0 : 𝔚.prior.prob D = 0
  · have h1 : 𝔚.prior.prob (q.1.2 ∩ q.1.1 ∩ D) = 0 :=
      le_antisymm (h0 ▸ 𝔚.prior.prob_mono Finset.inter_subset_right) (𝔚.prior.prob_nonneg _)
    rw [h1, h0]
    simp
  · rw [div_div_div_cancel_right₀ h0]

/-- The posterior point masses are invariant under consequence shufflings. -/
theorem World.posteriorMass_shuffle {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    {σ : Equiv.Perm Ω} (hσ : σ ∈ 𝔚.shufflings) :
    (𝔚.posteriorMass D).shuffle σ = 𝔚.posteriorMass D := by
  funext ω
  have hmem : σ ω ∈ D ↔ ω ∈ D := hD _ _ (hσ.2 ω)
  have hmass : 𝔚.prior.mass (σ ω) = 𝔚.prior.mass ω := (𝔚.preservesPrior_iff_mass σ).mp hσ.1 ω
  simp only [Weights.shuffle, World.posteriorMass, hmem, hmass]

/-- **The update step.**  One gradient step of size `κ` on the Brier distance
`½ ∑_ω (w ω − π ω)²` to the posterior point masses: `w ↦ w − κ (w − π)`. -/
def brierStep (κ : ℚ) (w : Weights Ω) : Weights Ω :=
  fun ω => w ω - κ * (w ω - 𝔚.posteriorMass D ω)

/-- The update step is equivariant: `U (σ w) = σ (U w)` for every consequence shuffling. -/
theorem brierStep_shuffle {D : Finset Ω} (hD : 𝔚.PastDetermined D) {σ : Equiv.Perm Ω}
    (hσ : σ ∈ 𝔚.shufflings) (κ : ℚ) (w : Weights Ω) :
    brierStep 𝔚 D κ (w.shuffle σ) = (brierStep 𝔚 D κ w).shuffle σ := by
  funext ω
  have := congrFun (𝔚.posteriorMass_shuffle hD hσ) ω
  simp only [Weights.shuffle] at this
  simp only [brierStep, Weights.shuffle, this]

/-- The posterior is the fixed point of the update. -/
theorem brierStep_posteriorMass (κ : ℚ) :
    brierStep 𝔚 D κ (𝔚.posteriorMass D) = 𝔚.posteriorMass D := by
  funext ω
  simp [brierStep]

/-- **The initial distribution.**  Draw `w` from `μ₀`, then replace it by a uniformly chosen image
`w ∘ h`, `h ∈ H`. -/
def symInit (H : List (Equiv.Perm Ω)) (μ₀ : FinDist (Weights Ω)) : FinDist (Weights Ω) :=
  μ₀.bind fun w => FinDist.uniform (H.map fun h => w.shuffle h)

/-- **The trainer.**  Symmetrised initialisation, deterministic Brier step, ratio readout. -/
def brierTrainer (𝔔 : QueryFamily Ω) (κ : ℚ) (H : List (Equiv.Perm Ω))
    (μ₀ : FinDist (Weights Ω)) : Trainer 𝔔 (Weights Ω) where
  init := symInit H μ₀
  step := fun w => FinDist.pure (brierStep 𝔚 D κ w)
  readout := Weights.toPredictor 𝔔

theorem brierTrainer_isStochastic (𝔔 : QueryFamily Ω) (κ : ℚ) {H : List (Equiv.Perm Ω)}
    (hH : H ≠ []) {μ₀ : FinDist (Weights Ω)} (hμ₀ : μ₀.IsProb) :
    (brierTrainer 𝔚 D 𝔔 κ H μ₀).IsStochastic := by
  refine ⟨FinDist.IsProb.bind hμ₀ fun p _ => FinDist.isProb_uniform ?_, fun θ => FinDist.isProb_pure _⟩
  simpa using hH

omit [DecidableEq Ω] [Fintype Ω] in
/-- Right multiplication by `τ` permutes a duplicate-free list that it maps into itself. -/
theorem perm_map_mul_right {H : List (Equiv.Perm Ω)} (hH : H.Nodup) {τ : Equiv.Perm Ω}
    (hτ : ∀ h ∈ H, h * τ ∈ H) : (H.map (· * τ)).Perm H := by
  have hnd : (H.map (· * τ)).Nodup := hH.map (mul_left_injective τ)
  have hsub : H.map (· * τ) ⊆ H := by
    intro x hx
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx
    exact hτ h hh
  exact (List.subperm_of_subset hnd hsub).perm_of_length_le (by simp)

omit [DecidableEq Ω] [Fintype Ω] in
/-- The symmetrised initial distribution is invariant under every `τ` under which `H` is closed. -/
theorem symInit_shuffle {H : List (Equiv.Perm Ω)} (hH : H.Nodup) (μ₀ : FinDist (Weights Ω))
    {τ : Equiv.Perm Ω} (hτ : ∀ h ∈ H, h * τ ∈ H) :
    FinDist.Eqv ((symInit H μ₀).map (Weights.shuffle τ)) (symInit H μ₀) := by
  unfold symInit
  rw [FinDist.map_bind]
  refine FinDist.Eqv.bind (FinDist.Eqv.refl _) fun w => ?_
  rw [FinDist.uniform_map, List.map_map]
  have e : (H.map ((Weights.shuffle τ) ∘ fun h => w.shuffle h)) =
      (H.map (· * τ)).map fun h => w.shuffle h := by
    rw [List.map_map]; rfl
  rw [e]
  exact FinDist.uniform_eqv_of_perm ((perm_map_mul_right hH hτ).map _)

/-- Shuffling the weights by a consequence shuffling under which `H` is closed is a parameter
symmetry of the Brier trainer. -/
theorem brierTrainer_paramSymmetry {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) {τ : Equiv.Perm Ω} (hτ : τ ∈ 𝔚.shufflings)
    (hτH : ∀ h ∈ H, h * τ ∈ H) :
    (brierTrainer 𝔚 D 𝔔 κ H μ₀).ParamSymmetry (Weights.shuffle τ) where
  init_act := (symInit_shuffle hH μ₀ hτH).prob
  step_act := fun w w' => by
    show ((FinDist.pure (brierStep 𝔚 D κ w)).map (Weights.shuffle τ)).prob w' =
      (FinDist.pure (brierStep 𝔚 D κ (w.shuffle τ))).prob w'
    rw [FinDist.pure_map, brierStep_shuffle 𝔚 hD hτ]

/-- **Main theorem of the construction (Req. 5.4 (b), joint partial-action form).**  Let `H` be a
duplicate-free list of shufflings.  Suppose every `σ ∈ G` agrees, on all queries `q` for which
`σq` is again a query, with some consequence shuffling `τ` under which `H` is closed
(`h * τ ∈ H` for all `h ∈ H`).  Then for every such `σ` the joint law of the trained answers along
the trajectory is unchanged when each query is replaced by its `σ`-image. -/
theorem brierTrainer_jointQueryLawInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, ∃ τ ∈ 𝔚.shufflings, (∀ h ∈ H, h * τ ∈ H) ∧
      ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = τ • q) :
    (brierTrainer 𝔚 D 𝔔 κ H μ₀).JointQueryLawInvariant G := by
  refine Trainer.jointQueryLawInvariant_of_paramSymmetry _ fun σ hσ => ?_
  obtain ⟨τ, hτ, hτH, hτq⟩ := hG σ hσ
  refine ⟨Weights.shuffle τ, brierTrainer_paramSymmetry 𝔚 hD 𝔔 κ hH μ₀ hτ hτH, ?_⟩
  intro w q hq hσq
  have e : σ • q = τ • q := hτq q hq hσq
  have hτq' : τ • q ∈ 𝔔.queries := e ▸ hσq
  show Weights.toPredictor 𝔔 (w.shuffle τ) ⟨q, hq⟩ = Weights.toPredictor 𝔔 w ⟨σ • q, hσq⟩
  rw [Weights.toPredictor_shuffle_apply 𝔔 τ w q hq hτq']
  exact congrArg _ (Subtype.ext e.symm)

/-- Under the same hypotheses the trajectory law is invariant under every `σ ∈ G` that maps the
query family to itself. -/
theorem brierTrainer_consequenceInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, ∃ τ ∈ 𝔚.shufflings, (∀ h ∈ H, h * τ ∈ H) ∧
      ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = τ • q) :
    (brierTrainer 𝔚 D 𝔔 κ H μ₀).ConsequenceInvariant G := (brierTrainer_jointQueryLawInvariant 𝔚 hD 𝔔 κ hH μ₀ G hG).consequenceInvariant

/-- Hence the law of the trained predictor is invariant at every step. -/
theorem brierTrainer_lawInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {H : List (Equiv.Perm Ω)} (hH : H.Nodup)
    (μ₀ : FinDist (Weights Ω)) (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, ∃ τ ∈ 𝔚.shufflings, (∀ h ∈ H, h * τ ∈ H) ∧
      ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = τ • q) (t : ℕ) :
    (brierTrainer 𝔚 D 𝔔 κ H μ₀).LawInvariant G t := (brierTrainer_consequenceInvariant 𝔚 hD 𝔔 κ hH μ₀ G hG).lawInvariant _ t

/-! ## Variant: fixed symmetric initialisation

Instead of drawing the initial weights at random from a symmetric distribution, start from one
weight vector `w₀` that is itself fixed by the shufflings.  Training is then deterministic, and
the predictor at every step is itself consequence-invariant (Def. 5.2, first bullet) — not merely
its law. -/

/-- The weights after `t` updates from `w₀`. -/
def brierIter (κ : ℚ) (w₀ : Weights Ω) (t : ℕ) : Weights Ω := (brierStep 𝔚 D κ)^[t] w₀

/-- **The trainer with fixed initialisation `w₀`.**  Same update and readout as `brierTrainer`;
the initial distribution is the point mass at `w₀`. -/
def fixedTrainer (𝔔 : QueryFamily Ω) (κ : ℚ) (w₀ : Weights Ω) : Trainer 𝔔 (Weights Ω) where
  init := FinDist.pure w₀
  step := fun w => FinDist.pure (brierStep 𝔚 D κ w)
  readout := Weights.toPredictor 𝔔

theorem brierIter_succ (κ : ℚ) (w₀ : Weights Ω) (t : ℕ) :
    brierIter 𝔚 D κ w₀ (t + 1) = brierStep 𝔚 D κ (brierIter 𝔚 D κ w₀ t) :=
  Function.iterate_succ_apply' _ _ _

theorem fixedTrainer_paramLaw (𝔔 : QueryFamily Ω) (κ : ℚ) (w₀ : Weights Ω) (t : ℕ) :
    (fixedTrainer 𝔚 D 𝔔 κ w₀).paramLaw t = FinDist.pure (brierIter 𝔚 D κ w₀ t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Trainer.paramLaw, ih, brierIter_succ]
    ext1
    simp [FinDist.bind, FinDist.pure, fixedTrainer]

/-- Training is deterministic: the law at step `t` is the point mass at the predictor of
`brierIter … t`. -/
theorem fixedTrainer_law (𝔔 : QueryFamily Ω) (κ : ℚ) (w₀ : Weights Ω) (t : ℕ) :
    (fixedTrainer 𝔚 D 𝔔 κ w₀).law t =
      FinDist.pure (Weights.toPredictor 𝔔 (brierIter 𝔚 D κ w₀ t)) := by
  rw [Trainer.law, fixedTrainer_paramLaw]
  rfl

/-- Weights fixed by `σ` stay fixed by `σ` under training. -/
theorem brierIter_shuffle {D : Finset Ω} (hD : 𝔚.PastDetermined D) {σ : Equiv.Perm Ω}
    (hσ : σ ∈ 𝔚.shufflings) (κ : ℚ) {w₀ : Weights Ω} (hw : w₀.shuffle σ = w₀) (t : ℕ) :
    (brierIter 𝔚 D κ w₀ t).shuffle σ = brierIter 𝔚 D κ w₀ t := by
  induction t with
  | zero => exact hw
  | succ t ih => rw [brierIter_succ, ← brierStep_shuffle 𝔚 hD hσ, ih]

omit [Fintype Ω] in
/-- The predictor of weights fixed by every `σ ∈ G` is consequence-invariant under `G`.  This
uses the partial action only: `σ` need not map the query family to itself. -/
theorem Weights.toPredictor_consequenceInvariant (𝔔 : QueryFamily Ω)
    (G : Subgroup (Equiv.Perm Ω)) {w : Weights Ω} (hw : ∀ σ ∈ G, w.shuffle σ = w) :
    (Weights.toPredictor 𝔔 w).ConsequenceInvariant G := by
  intro σ hσ q hq hσq
  rw [← Weights.toPredictor_shuffle_apply 𝔔 σ w q hq hσq, hw σ hσ]

/-- **The predictor itself inherits the symmetry.**  If `G` consists of consequence shufflings
that fix the initial weights `w₀`, then the predictor after any number of steps is
consequence-invariant under `G`, on every query family. -/
theorem fixedTrainer_predictor_invariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {w₀ : Weights Ω} (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, σ ∈ 𝔚.shufflings ∧ w₀.shuffle σ = w₀) (t : ℕ) :
    (Weights.toPredictor 𝔔 (brierIter 𝔚 D κ w₀ t)).ConsequenceInvariant G := Weights.toPredictor_consequenceInvariant 𝔔 G fun σ hσ =>
    brierIter_shuffle 𝔚 hD (hG σ hσ).1 κ (hG σ hσ).2 t

/-- Consequently the fixed-initialisation trainer satisfies Req. 5.4 (b) under `G`, in the joint
partial-action form … -/
theorem fixedTrainer_jointQueryLawInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {w₀ : Weights Ω} (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, σ ∈ 𝔚.shufflings ∧ w₀.shuffle σ = w₀) :
    (fixedTrainer 𝔚 D 𝔔 κ w₀).JointQueryLawInvariant G := by
  refine Trainer.jointQueryLawInvariant_of_invariant_predictors _
    (fun w => ∀ σ ∈ G, w.shuffle σ = w) ?_ ?_ ?_
  · intro p hp σ hσ
    simp only [fixedTrainer, FinDist.pure, List.mem_singleton] at hp
    rw [hp]
    exact (hG σ hσ).2
  · intro w hw p hp σ hσ
    simp only [fixedTrainer, FinDist.pure, List.mem_singleton] at hp
    rw [hp, ← brierStep_shuffle 𝔚 hD (hG σ hσ).1, hw σ hσ]
  · intro w hw
    exact Weights.toPredictor_consequenceInvariant 𝔔 G hw

/-- … and its trajectory law is invariant. -/
theorem fixedTrainer_consequenceInvariant {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) (κ : ℚ) {w₀ : Weights Ω} (G : Subgroup (Equiv.Perm Ω))
    (hG : ∀ σ ∈ G, σ ∈ 𝔚.shufflings ∧ w₀.shuffle σ = w₀) :
    (fixedTrainer 𝔚 D 𝔔 κ w₀).ConsequenceInvariant G := (fixedTrainer_jointQueryLawInvariant 𝔚 hD 𝔔 κ G hG).consequenceInvariant

/-! ## Independence of the choice of past variables

The trainers and objectives use the world only through its prior, so they are the same for a
world and for the same world with the model variables counted as future.  These identities let
the generic theorems be applied with either group. -/

theorem brierStep_forgetModel (κ : ℚ) :
    brierStep 𝔚.forgetModel D κ = brierStep 𝔚 D κ := rfl

theorem brierIter_forgetModel (κ : ℚ) (w₀ : Weights Ω) (t : ℕ) :
    brierIter 𝔚.forgetModel D κ w₀ t = brierIter 𝔚 D κ w₀ t := rfl

theorem brierTrainer_forgetModel (𝔔 : QueryFamily Ω) (κ : ℚ) (H : List (Equiv.Perm Ω))
    (μ₀ : FinDist (Weights Ω)) :
    brierTrainer 𝔚.forgetModel D 𝔔 κ H μ₀ = brierTrainer 𝔚 D 𝔔 κ H μ₀ := rfl

theorem fixedTrainer_forgetModel (𝔔 : QueryFamily Ω) (κ : ℚ) (w₀ : Weights Ω) :
    fixedTrainer 𝔚.forgetModel D 𝔔 κ w₀ = fixedTrainer 𝔚 D 𝔔 κ w₀ := rfl

/-! ## Positivity and coherence of the trained predictors -/

/-- The weights are nonnegative, and positive on `D`. -/
def Weights.PosOn (D : Finset Ω) (w : Weights Ω) : Prop := (∀ ω, 0 ≤ w ω) ∧ ∀ ω ∈ D, 0 < w ω

omit [Fintype Ω] [DecidableEq Ω] in
theorem Weights.PosOn.mass_pos {D : Finset Ω} {w : Weights Ω} (hw : w.PosOn D) {E : Finset Ω}
    (hE : E ⊆ D) (hne : E ≠ ∅) : 0 < w.mass E :=
  Finset.sum_pos (fun ω hω => hw.2 ω (hE hω)) (Finset.nonempty_iff_ne_empty.mpr hne)

omit [Fintype Ω] [DecidableEq Ω] in
theorem Weights.PosOn.shuffle {D : Finset Ω} {w : Weights Ω} (hw : w.PosOn D)
    {σ : Equiv.Perm Ω} (hσ : ∀ ω, σ ω ∈ D ↔ ω ∈ D) : (w.shuffle σ).PosOn D :=
  ⟨fun ω => hw.1 (σ ω), fun ω hω => hw.2 (σ ω) ((hσ ω).mpr hω)⟩

omit [Fintype Ω] in
/-- Weights that are positive on `D` give a coherent predictor on every query family whose
contexts lie in `D`. -/
theorem Weights.PosOn.coherent {D : Finset Ω} {w : Weights Ω} (hw : w.PosOn D)
    (𝔔 : QueryFamily Ω) (h𝔔 : ∀ q ∈ 𝔔.queries, q.1 ⊆ D) : (Weights.toPredictor 𝔔 w).Coherent :=
  Weights.toPredictor_coherent 𝔔 w hw.1 fun q hq => hw.mass_pos (h𝔔 q hq) (𝔔.ctx_ne_bot q hq)

theorem World.posteriorMass_nonneg (ω : Ω) : 0 ≤ 𝔚.posteriorMass D ω := by
  unfold World.posteriorMass
  split_ifs
  · exact div_nonneg (𝔚.prior.mass_nonneg ω) (𝔚.prior.prob_nonneg D)
  · exact le_rfl

theorem brierStep_posOn {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {w : Weights Ω} (hw : w.PosOn D) :
    (brierStep 𝔚 D κ w).PosOn D := by
  have e : ∀ ω, brierStep 𝔚 D κ w ω = (1 - κ) * w ω + κ * 𝔚.posteriorMass D ω := fun ω => by
    unfold brierStep; ring
  refine ⟨fun ω => ?_, fun ω hω => ?_⟩
  · rw [e]
    exact add_nonneg (mul_nonneg (by linarith) (hw.1 ω))
      (mul_nonneg hκ.1 (𝔚.posteriorMass_nonneg D ω))
  · rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (hw.2 ω hω))
      (mul_nonneg hκ.1 (𝔚.posteriorMass_nonneg D ω))

theorem brierIter_posOn {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {w₀ : Weights Ω} (hw : w₀.PosOn D) (t : ℕ) :
    (brierIter 𝔚 D κ w₀ t).PosOn D := by
  induction t with
  | zero => exact hw
  | succ t ih => rw [brierIter_succ]; exact brierStep_posOn 𝔚 D hκ ih

omit [DecidableEq Ω] [Fintype Ω] in
/-- Every outcome of the symmetrised initial distribution is an `H`-image of an outcome of
`μ₀`. -/
theorem symInit_outcomes {H : List (Equiv.Perm Ω)} {μ₀ : FinDist (Weights Ω)}
    {p : ℚ × Weights Ω} (hp : p ∈ (symInit H μ₀).outcomes) :
    ∃ p₀ ∈ μ₀.outcomes, ∃ h ∈ H, p.2 = p₀.2.shuffle h := by
  simp only [symInit, FinDist.bind, FinDist.uniform, List.mem_flatMap, List.mem_map] at hp
  obtain ⟨p₀, hp₀, r, ⟨w, ⟨h, hh, rfl⟩, rfl⟩, rfl⟩ := hp
  exact ⟨p₀, hp₀, h, hh, rfl⟩

/-- Along training, the weights stay nonnegative and positive on the dataset. -/
theorem brierTrainer_paramLaw_posOn (𝔔 : QueryFamily Ω) {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1)
    {H : List (Equiv.Perm Ω)} (hH : ∀ h ∈ H, ∀ ω, h ω ∈ D ↔ ω ∈ D) {μ₀ : FinDist (Weights Ω)}
    (hμ₀ : ∀ p ∈ μ₀.outcomes, p.2.PosOn D) (t : ℕ) :
    ∀ p ∈ ((brierTrainer 𝔚 D 𝔔 κ H μ₀).paramLaw t).outcomes, p.2.PosOn D := by
  refine Trainer.paramLaw_forall _ (fun w : Weights Ω => w.PosOn D) ?_ ?_ t
  · intro p hp
    obtain ⟨p₀, hp₀, h, hh, e⟩ := symInit_outcomes hp
    rw [e]
    exact (hμ₀ p₀ hp₀).shuffle (hH h hh)
  · intro w hw p hp
    simp only [brierTrainer, FinDist.pure, List.mem_singleton] at hp
    rw [hp]
    exact brierStep_posOn 𝔚 D hκ hw

/-! ## The objective -/

/-- **The objective.**  Brier (squared-error) distance between the predictor and the posterior,
summed over a finite list `S` of training queries.  (Req. 3.34: the Bayesian posterior is the
training target.) -/
def brierObjective {𝔔 : QueryFamily Ω} (S : List {q // q ∈ 𝔔.queries}) (Q : Predictor 𝔔) : ℚ :=
  (S.map fun q => (Q q - 𝔚.posterior D 𝔔 q) ^ 2).sum

theorem brierObjective_forgetModel {𝔔 : QueryFamily Ω} (S : List {q // q ∈ 𝔔.queries}) :
    brierObjective 𝔚.forgetModel D S = brierObjective 𝔚 D S := rfl

theorem brierObjective_nonneg {𝔔 : QueryFamily Ω} (S : List {q // q ∈ 𝔔.queries})
    (Q : Predictor 𝔔) : 0 ≤ brierObjective 𝔚 D S Q := List.sum_nonneg fun x hx => by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact sq_nonneg _

theorem brierObjective_eq_zero_iff {𝔔 : QueryFamily Ω} (S : List {q // q ∈ 𝔔.queries})
    (Q : Predictor 𝔔) : brierObjective 𝔚 D S Q = 0 ↔ ∀ q ∈ S, Q q = 𝔚.posterior D 𝔔 q := by
  unfold brierObjective
  induction S with
  | nil => simp
  | cons q S ih =>
    have h1 : 0 ≤ (Q q - 𝔚.posterior D 𝔔 q) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (S.map fun q => (Q q - 𝔚.posterior D 𝔔 q) ^ 2).sum :=
      brierObjective_nonneg 𝔚 D S Q
    rw [List.map_cons, List.sum_cons, add_eq_zero_iff_of_nonneg h1 h2, ih, List.forall_mem_cons,
      pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- **Req. 5.4 (a) for the Brier objective.**  If `σ` is a consequence shuffling that acts on the
query family and permutes the training queries, then `J(σQ) = J(Q)`. -/
theorem brierObjective_shuffle {D : Finset Ω} (hD : 𝔚.PastDetermined D) {𝔔 : QueryFamily Ω}
    (S : List {q // q ∈ 𝔔.queries}) (σ : 𝔔.stabilizer) (hσ : (σ : Equiv.Perm Ω) ∈ 𝔚.shufflings)
    (hS : (S.map (𝔔.smulQuery σ)).Perm S) (Q : Predictor 𝔔) :
    brierObjective 𝔚 D S (Q.shuffle σ) = brierObjective 𝔚 D S Q := by
  have hpost := 𝔚.posterior_consequenceInvariant hD 𝔔
  have e : brierObjective 𝔚 D S (Q.shuffle σ) =
      ((S.map (𝔔.smulQuery σ)).map fun q => (Q q - 𝔚.posterior D 𝔔 q) ^ 2).sum := by
    unfold brierObjective
    rw [List.map_map]
    refine congrArg List.sum (List.map_congr_left fun q _ => ?_)
    have : 𝔚.posterior D 𝔔 q = 𝔚.posterior D 𝔔 (𝔔.smulQuery σ q) :=
      hpost σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)
    simp only [Function.comp, this]
    rfl
  rw [e]
  exact (hS.map _).sum_eq

theorem brierStep_mass (κ : ℚ) (w : Weights Ω) (E : Finset Ω) :
    (brierStep 𝔚 D κ w).mass E = (1 - κ) * w.mass E + κ * (𝔚.posteriorMass D).mass E := by
  unfold Weights.mass brierStep
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

theorem World.posteriorMass_mass_self (hD : 𝔚.prior.prob D ≠ 0) :
    (𝔚.posteriorMass D).mass D = 1 := by
  rw [𝔚.posteriorMass_mass, Finset.inter_self, div_self hD]

/-- **The update is a descent step for the objective.**  If all training queries have the dataset
as context and the weights are normalised on `D`, one step multiplies the objective by
`(1 − κ)²`. -/
theorem brierObjective_step {𝔔 : QueryFamily Ω} (S : List {q // q ∈ 𝔔.queries})
    (hS : ∀ q ∈ S, q.1.1 = D) (hD : 𝔚.prior.prob D ≠ 0) (κ : ℚ) (w : Weights Ω)
    (hw : w.mass D = 1) :
    brierObjective 𝔚 D S (Weights.toPredictor 𝔔 (brierStep 𝔚 D κ w)) =
      (1 - κ) ^ 2 * brierObjective 𝔚 D S (Weights.toPredictor 𝔔 w) := by
  unfold brierObjective
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
  have hq1 : q.1.1 = D := hS q hq
  have hπ : (𝔚.posteriorMass D).mass D = 1 := 𝔚.posteriorMass_mass_self D hD
  have h1 : Weights.toPredictor 𝔔 (brierStep 𝔚 D κ w) q =
      (1 - κ) * w.mass (q.1.2 ∩ D) + κ * (𝔚.posteriorMass D).mass (q.1.2 ∩ D) := by
    show (brierStep 𝔚 D κ w).mass (q.1.2 ∩ q.1.1) / (brierStep 𝔚 D κ w).mass q.1.1 = _
    rw [hq1, brierStep_mass, brierStep_mass, hw, hπ]
    ring
  have h2 : Weights.toPredictor 𝔔 w q = w.mass (q.1.2 ∩ D) := by
    show w.mass (q.1.2 ∩ q.1.1) / w.mass q.1.1 = _
    rw [hq1, hw, div_one]
  have h3 : 𝔚.posterior D 𝔔 q = (𝔚.posteriorMass D).mass (q.1.2 ∩ D) := by
    rw [𝔚.posterior_eq_toPredictor]
    show (𝔚.posteriorMass D).mass (q.1.2 ∩ q.1.1) / (𝔚.posteriorMass D).mass q.1.1 = _
    rw [hq1, hπ, div_one]
  rw [h1, h2, h3]
  ring

end Construction

end Tier0
