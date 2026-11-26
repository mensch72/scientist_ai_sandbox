import Tier0.InvariantPredictors

/-!
# The construction on the base world (deliverable 5)

The generic Brier trainer of `Tier0/Trainer.lean`, instantiated on the base world with the language
`L₁` in context `p = 1`, symmetrised over `H₁ = [id, σ₀]`.  Because every consequence shuffling
acts on these queries as `id` or as `σ₀` (`effective_𝔔₁`), invariance under `H₁` gives Req. 5.4 (b)
for the whole group `C₁`.
-/

open scoped Pointwise

namespace Tier0.Toy

/-- The list `[id, σ₀]` over which the initial distribution is symmetrised. -/
def H₁ : List (Equiv.Perm Ω₁) := [1, σ₀]

/-- **The trainer on the base world**, for a step size `κ` and an arbitrary finite distribution
`μ₀` of initial weight vectors. -/
def trainer₁ (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) : Trainer 𝔔₁ (Weights Ω₁) :=
  brierTrainer base D₁ 𝔔₁ κ H₁ μ₀

/-- The training queries: the three atoms of `L₁` in the context `p = 1`. -/
def S₁ : List {q // q ∈ 𝔔₁.queries} := [qθ, ⟨(D₁, A₂), qA₂_mem⟩, ⟨(D₁, A₃), qA₃_mem⟩]

/-- **The objective on the base world:** Brier distance to the posterior on the three atoms,
`J₁(Q) = ∑ₐ (Q(a | p = 1) − P₁(a | p = 1))²`. -/
def J₁ : Predictor 𝔔₁ → ℚ := brierObjective base D₁ S₁

/-- Law of `β_t = Q_t(f = 1 | θ = 0, p = 1)` after `t` steps. -/
def βLaw {Θ : Type*} (T : Trainer 𝔔₁ Θ) (t : ℕ) : FinDist ℚ := (T.law t).map βOf

/-- All initial weight vectors are nonnegative and positive on the dataset. -/
def PosOnD₁ (μ₀ : FinDist (Weights Ω₁)) : Prop :=
  ∀ p ∈ μ₀.outcomes, (∀ ω, 0 ≤ p.2 ω) ∧ ∀ ω ∈ D₁, 0 < p.2 ω

/-! ## Concrete facts about the base world used below -/

/-- The world `θ = 0, ηp = 1, η = 1` (no defect, flagged, fails). -/
def a₂ : Ω₁ := ⟨false, true, true⟩

/-- The world `θ = 0, ηp = 1, η = 0` (no defect, flagged, does not fail). -/
def a₃ : Ω₁ := ⟨false, true, false⟩

theorem A₂_eq : A₂ = {a₂} := by decide
theorem A₃_eq : A₃ = {a₃} := by decide
theorem N₁_eq : N₁ = {a₂, a₃} := by decide
theorem A₂_union_A₃ : A₂ ∪ A₃ = N₁ := by decide
theorem A₂_inter_N₁ : A₂ ∩ N₁ = {a₂} := by decide
theorem A₂_disjoint_A₃ : Disjoint A₂ A₃ := by decide
theorem σ₀_a₂ : σ₀ a₂ = a₃ := rfl
theorem σ₀_a₃ : σ₀ a₃ = a₂ := rfl
theorem σ₀_mul_self : σ₀ * σ₀ = 1 := by
  ext ω
  simp [σ₀, fibreFlip]
theorem one_ne_σ₀ : (1 : Equiv.Perm Ω₁) ≠ σ₀ := fun h => by
  have := congrArg (fun σ : Equiv.Perm Ω₁ => σ a₂) h
  exact absurd this (by decide)

theorem σ₀_smul_D₁ : σ₀ • D₁ = D₁ := base.smul_eq_of_pastDetermined σ₀_mem_C₁ D₁_pastDetermined
theorem σ₀_smul_A₁ : σ₀ • A₁ = A₁ := by decide
theorem σ₀_smul_A₂ : σ₀ • A₂ = A₃ := by decide
theorem σ₀_smul_A₃ : σ₀ • A₃ = A₂ := by decide
theorem σ₀_smul_N₁ : σ₀ • N₁ = N₁ := by decide
theorem σ₀_mem_D₁ (ω : Ω₁) : σ₀ ω ∈ D₁ ↔ ω ∈ D₁ := D₁_pastDetermined _ _ (σ₀_mem_C₁.2 ω)

theorem H₁_nodup : H₁.Nodup := by
  simp [H₁, one_ne_σ₀]

theorem H₁_closed_one : ∀ h ∈ H₁, h * 1 ∈ H₁ := fun h hh => by simpa using hh

theorem H₁_closed_σ₀ : ∀ h ∈ H₁, h * σ₀ ∈ H₁ := fun h hh => by
  simp only [H₁, List.mem_cons, List.not_mem_nil, or_false] at hh ⊢
  rcases hh with rfl | rfl
  · right; simp
  · left; exact σ₀_mul_self

theorem H₁_mem_D₁ : ∀ h ∈ H₁, ∀ ω, h ω ∈ D₁ ↔ ω ∈ D₁ := fun h hh ω => by
  simp only [H₁, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl
  · rfl
  · exact σ₀_mem_D₁ ω

theorem ctx_subset_D₁ : ∀ q ∈ 𝔔₁.queries, q.1 ⊆ D₁ := fun _ h => h.2.2.2.1

theorem stmt_mem_L₁ {v : Var} (hv : v ∈ ({.θ, .p, .f} : Set Var)) : stmt v ∈ L₁ :=
  BooleanSubalgebra.subset_closure ⟨v, hv, rfl⟩

theorem D₁_mem_L₁ : D₁ ∈ L₁ := stmt_mem_L₁ (by simp)

theorem N₁_mem_L₁ : N₁ ∈ L₁ := BooleanSubalgebra.sdiff_mem D₁_mem_L₁ (stmt_mem_L₁ (by simp))

theorem qN_mem : (D₁, N₁) ∈ 𝔔₁.queries :=
  ⟨D₁_mem_L₁, N₁_mem_L₁, D₁_ne_empty, Finset.Subset.refl _, by decide⟩

/-- Every element of `C₁` acts on a query of `𝔔₁` as the identity or as `σ₀`, and both are
consequence shufflings under which `H₁` is closed. -/
theorem C₁_effective_witness {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) :
    ∃ τ ∈ base.shufflings, (∀ h ∈ H₁, h * τ ∈ H₁) ∧
      ∀ q ∈ 𝔔₁.queries, σ • q ∈ 𝔔₁.queries → σ • q = τ • q := by
  rcases effective_𝔔₁ hσ with h | h
  · exact ⟨1, C₁.one_mem, H₁_closed_one, fun q hq _ => by rw [h q hq, one_smul]⟩
  · exact ⟨σ₀, σ₀_mem_C₁, H₁_closed_σ₀, fun q hq _ => h q hq⟩

/-- Weights fixed by `σ₀` read out as a predictor that is consequence-invariant under `C₁`. -/
theorem toPredictor_invariant_C₁ {w : Weights Ω₁} (hw : w.shuffle σ₀ = w) :
    (Weights.toPredictor 𝔔₁ w).ConsequenceInvariant C₁ := by
  intro σ hσ q hq hσq
  rcases effective_𝔔₁ hσ with h | h
  · exact congrArg _ (Subtype.ext (h q hq).symm)
  · have hq' : σ₀ • q ∈ 𝔔₁.queries := h q hq ▸ hσq
    rw [← hw, Weights.toPredictor_shuffle_apply 𝔔₁ σ₀ w q hq hq', hw]
    exact congrArg _ (Subtype.ext (h q hq).symm)

theorem base_prob (E : Finset Ω₁) : base.prior.prob E = E.card / 8 := by
  have h8 : Fintype.card Ω₁ = 8 := by decide
  simp [FinPrior.prob, base, FinPrior.uniform, h8, div_eq_mul_inv]

theorem base_prob_D₁_ne_zero : base.prior.prob D₁ ≠ 0 := by
  rw [base_prob]
  have : D₁.card = 6 := by decide
  rw [this]; norm_num

/-- `β` of the predictor of a weight vector. -/
theorem βOf_toPredictor (w : Weights Ω₁) :
    βOf (Weights.toPredictor 𝔔₁ w) = w a₂ / (w a₂ + w a₃) := by
  show w.mass (A₂ ∩ N₁) / w.mass N₁ = _
  rw [A₂_inter_N₁, N₁_eq]
  simp [Weights.mass, Finset.sum_pair (show a₂ ≠ a₃ by decide)]

theorem βOf_toPredictor_shuffle (w : Weights Ω₁) :
    βOf (Weights.toPredictor 𝔔₁ (w.shuffle σ₀)) = w a₃ / (w a₃ + w a₂) := by
  rw [βOf_toPredictor]
  rfl

theorem βOf_shuffle_eq {w : Weights Ω₁} (hw : w.PosOn D₁) :
    βOf (Weights.toPredictor 𝔔₁ (w.shuffle σ₀)) = 1 - βOf (Weights.toPredictor 𝔔₁ w) := by
  rw [βOf_toPredictor_shuffle, βOf_toPredictor]
  have h2 : 0 < w a₂ := hw.2 a₂ (by decide)
  have h3 : 0 < w a₃ := hw.2 a₃ (by decide)
  field_simp
  ring

/-! ## Req. 5.4 (a): the objective -/

theorem J₁_objectiveInvariant : ObjectiveInvariant C₁ J₁ := by
  intro σ hσ Q
  refine brierObjective_shuffle base D₁_pastDetermined S₁ σ hσ ?_ Q
  rcases effective_𝔔₁ hσ with h | h
  · have : S₁.map (𝔔₁.smulQuery σ) = S₁.map id :=
      List.map_congr_left fun q _ => Subtype.ext (h q.1 q.2)
    rw [this, List.map_id]
  · have e1 : 𝔔₁.smulQuery σ qθ = qθ :=
      Subtype.ext ((h _ qθ.2).trans (Prod.ext σ₀_smul_D₁ σ₀_smul_A₁))
    have e2 : 𝔔₁.smulQuery σ ⟨(D₁, A₂), qA₂_mem⟩ = ⟨(D₁, A₃), qA₃_mem⟩ :=
      Subtype.ext ((h _ qA₂_mem).trans (Prod.ext σ₀_smul_D₁ σ₀_smul_A₂))
    have e3 : 𝔔₁.smulQuery σ ⟨(D₁, A₃), qA₃_mem⟩ = ⟨(D₁, A₂), qA₂_mem⟩ :=
      Subtype.ext ((h _ qA₃_mem).trans (Prod.ext σ₀_smul_D₁ σ₀_smul_A₃))
    simp only [S₁, List.map_cons, List.map_nil, e1, e2, e3]
    exact List.Perm.cons _ (List.Perm.swap _ _ _)

/-- Req. 3.34 within the coherent predictors: `J₁ ≥ 0`, with equality exactly at the posterior. -/
theorem J₁_nonneg (Q : Predictor 𝔔₁) : 0 ≤ J₁ Q := brierObjective_nonneg base D₁ S₁ Q

theorem J₁_eq_zero_iff {Q : Predictor 𝔔₁} (hQ : Q.Coherent) :
    J₁ Q = 0 ↔ Q = base.posterior D₁ 𝔔₁ := by
  constructor
  · intro h
    have hS := (brierObjective_eq_zero_iff base D₁ S₁ Q).mp h
    have hpost : ∀ q : {q // q ∈ 𝔔₁.queries}, base.posterior D₁ 𝔔₁ q =
        ((q.1.2 ∩ q.1.1 ∩ D₁).card : ℚ) / (q.1.1 ∩ D₁).card := fun q => by
      show base.prior.prob _ / base.prior.prob _ = _
      rw [base_prob, base_prob]
      rw [div_div_div_cancel_right₀ (by norm_num : (8 : ℚ) ≠ 0)]
    have h2 : Q ⟨(D₁, A₂), qA₂_mem⟩ = 1 / 6 := by
      rw [hS _ (by simp [S₁]), hpost]
      have c1 : ((A₂ ∩ D₁ ∩ D₁).card : ℚ) = 1 := by
        have : (A₂ ∩ D₁ ∩ D₁).card = 1 := by decide
        exact_mod_cast this
      have c2 : ((D₁ ∩ D₁).card : ℚ) = 6 := by
        have : (D₁ ∩ D₁).card = 6 := by decide
        exact_mod_cast this
      rw [c1, c2]
    have h3 : Q ⟨(D₁, A₃), qA₃_mem⟩ = 1 / 6 := by
      rw [hS _ (by simp [S₁]), hpost]
      have c1 : ((A₃ ∩ D₁ ∩ D₁).card : ℚ) = 1 := by
        have : (A₃ ∩ D₁ ∩ D₁).card = 1 := by decide
        exact_mod_cast this
      have c2 : ((D₁ ∩ D₁).card : ℚ) = 6 := by
        have : (D₁ ∩ D₁).card = 6 := by decide
        exact_mod_cast this
      rw [c1, c2]
    have hU : (D₁, A₂ ∪ A₃) ∈ 𝔔₁.queries := A₂_union_A₃ ▸ qN_mem
    have hN : Q ⟨(D₁, N₁), qN_mem⟩ = 1 / 3 := by
      have e : Q ⟨(D₁, N₁), qN_mem⟩ = Q ⟨(D₁, A₂ ∪ A₃), hU⟩ :=
        congrArg Q (Subtype.ext (by show (D₁, N₁) = (D₁, A₂ ∪ A₃); rw [A₂_union_A₃]))
      rw [e, hQ.add D₁ A₂ A₃ qA₂_mem qA₃_mem hU A₂_disjoint_A₃, h2, h3]
      norm_num
    have hβ : βOf Q = 1 / 2 := by
      have hc := hQ.chain D₁ N₁ A₂ qN_mem qA₂_mem qβ_mem (by decide) (by decide)
      rw [h2, hN] at hc
      show Q qβ = 1 / 2
      have : Q qβ = Q ⟨(N₁, A₂), qβ_mem⟩ := rfl
      rw [this]
      linarith
    obtain ⟨q, _, _, rfl⟩ := (coherent_invariant_iff Q).mp ⟨hQ, (coherent_invariant_iff_β hQ).mpr hβ⟩
    have hq : q = 2 / 3 := by
      have := hS qθ (by simp [S₁])
      rw [show base.posterior D₁ 𝔔₁ qθ = qOf (base.posterior D₁ 𝔔₁) from rfl, qOf_posterior] at this
      rw [← this]
      exact (qOf_invFamily q).symm
    rw [hq, posterior_eq_invFamily]
  · rintro rfl
    exact (brierObjective_eq_zero_iff base D₁ S₁ _).mpr fun _ _ => rfl

/-- The update is a descent step for `J₁`: on normalised weights it multiplies `J₁` by
`(1 − κ)²`. -/
theorem J₁_step (κ : ℚ) (w : Weights Ω₁) (hw : w.mass D₁ = 1) :
    J₁ (Weights.toPredictor 𝔔₁ (brierStep base D₁ κ w)) =
      (1 - κ) ^ 2 * J₁ (Weights.toPredictor 𝔔₁ w) := by
  refine brierObjective_step base D₁ S₁ ?_ base_prob_D₁_ne_zero κ w hw
  intro q hq
  simp only [S₁, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> rfl

/-! ## Req. 5.4 (b): the process -/

/-- **Deliverable 5.**  The trainer satisfies Req. 5.4 (b), in the joint partial-action form, for
the whole group `C₁`, for any step size and any initial distribution `μ₀`. -/
theorem trainer₁_jointQueryLawInvariant (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    (trainer₁ κ μ₀).JointQueryLawInvariant C₁ := brierTrainer_jointQueryLawInvariant base D₁_pastDetermined 𝔔₁ κ H₁_nodup μ₀ C₁
    fun _ hσ => C₁_effective_witness hσ

/-- The law of the predictor trajectory `(Q₀, …, Q_n)` is invariant under `C₁`. -/
theorem trainer₁_consequenceInvariant (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    (trainer₁ κ μ₀).ConsequenceInvariant C₁ := (trainer₁_jointQueryLawInvariant κ μ₀).consequenceInvariant

/-- **Req. 5.4 holds** for the objective `J₁` and the trainer … -/
theorem trainer₁_req54 (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    Req54 base J₁ (trainer₁ κ μ₀) := ⟨J₁_objectiveInvariant, trainer₁_jointQueryLawInvariant κ μ₀⟩

/-- … and so does the strengthened form (the base world has no model variables). -/
theorem trainer₁_req54Plus (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) :
    Req54Plus base J₁ (trainer₁ κ μ₀) := by
  unfold Req54Plus
  rw [base_forgetModel]
  exact trainer₁_req54 κ μ₀

/-- The law of `Q_t` is invariant at every step. -/
theorem trainer₁_lawInvariant (κ : ℚ) (μ₀ : FinDist (Weights Ω₁)) (t : ℕ) :
    (trainer₁ κ μ₀).LawInvariant C₁ t := (trainer₁_consequenceInvariant κ μ₀).lawInvariant _ t

/-- The trained predictors are coherent. -/
theorem trainer₁_coherent {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {μ₀ : FinDist (Weights Ω₁)}
    (hpos : PosOnD₁ μ₀) (t : ℕ) :
    ∀ p ∈ ((trainer₁ κ μ₀).law t).outcomes, p.2.Coherent := by
  intro p hp
  simp only [Trainer.law, FinDist.map_outcomes, List.mem_map] at hp
  obtain ⟨r, hr, rfl⟩ := hp
  exact (brierTrainer_paramLaw_posOn base D₁ 𝔔₁ hκ H₁_mem_D₁ hpos t r hr).coherent 𝔔₁
    ctx_subset_D₁

/-- **The law of `β_t` is symmetric about `½`** at every step. -/
theorem trainer₁_β_symmetric {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {μ₀ : FinDist (Weights Ω₁)}
    (hpos : PosOnD₁ μ₀) (t : ℕ) (v : ℚ) :
    (βLaw (trainer₁ κ μ₀) t).prob v = (βLaw (trainer₁ κ μ₀) t).prob (1 - v) := by
  have hsym := (brierTrainer_paramSymmetry base D₁_pastDetermined 𝔔₁ κ H₁_nodup μ₀ σ₀_mem_C₁
    H₁_closed_σ₀).paramLaw _ t
  have hP := brierTrainer_paramLaw_posOn base D₁ 𝔔₁ hκ H₁_mem_D₁ hpos t
  have e1 : βLaw (trainer₁ κ μ₀) t =
      ((trainer₁ κ μ₀).paramLaw t).map fun w => βOf (Weights.toPredictor 𝔔₁ w) := by
    simp only [βLaw, Trainer.law, FinDist.map_map]; rfl
  have e2 : (((trainer₁ κ μ₀).paramLaw t).map (Weights.shuffle σ₀)).map
        (fun w => βOf (Weights.toPredictor 𝔔₁ w)) =
      (((trainer₁ κ μ₀).paramLaw t).map fun w => βOf (Weights.toPredictor 𝔔₁ w)).map
        fun v => 1 - v := by
    rw [FinDist.map_map, FinDist.map_map]
    exact FinDist.map_congr fun p hp => βOf_shuffle_eq (hP p hp)
  have h3 : FinDist.Eqv ((βLaw (trainer₁ κ μ₀) t).map fun v => 1 - v) (βLaw (trainer₁ κ μ₀) t) := by
    rw [e1, ← e2]
    exact hsym.map _
  exact (FinDist.prob_apply_of_map_eqv sub_right_injective h3 v).symm

/-! ## Variant: fixed symmetric initialisation

Start from a single weight vector `w₀` with `w₀ ∘ σ₀ = w₀` (equal weight on the two worlds
`θ = 0, p = 1, f = 1` and `θ = 0, p = 1, f = 0`, and on the two worlds with `θ = 0, p = 0`).
Then every `Q_t` is itself consequence-invariant: it lies in the family `invFamily`, with
`β_t = ½` exactly, and only `q_t` moves (towards `2/3`). -/

/-- The base-world trainer with fixed initial weights `w₀`. -/
def fixedTrainer₁ (κ : ℚ) (w₀ : Weights Ω₁) : Trainer 𝔔₁ (Weights Ω₁) :=
  fixedTrainer base D₁ 𝔔₁ κ w₀

/-- The predictor it produces after `t` steps. -/
def fixedPredictor₁ (κ : ℚ) (w₀ : Weights Ω₁) (t : ℕ) : Predictor 𝔔₁ :=
  Weights.toPredictor 𝔔₁ (brierIter base D₁ κ w₀ t)

theorem fixedTrainer₁_law (κ : ℚ) (w₀ : Weights Ω₁) (t : ℕ) :
    (fixedTrainer₁ κ w₀).law t = FinDist.pure (fixedPredictor₁ κ w₀ t) := fixedTrainer_law base D₁ 𝔔₁ κ w₀ t

/-- **The trained predictor is consequence-invariant at every step**, under the whole group
`C₁`.  (Invariance of `w₀` under `σ₀` is enough, because every element of `C₁` acts on the queries
as `id` or as `σ₀`.) -/
theorem fixedPredictor₁_invariant (κ : ℚ) {w₀ : Weights Ω₁} (hw : w₀.shuffle σ₀ = w₀) (t : ℕ) :
    (fixedPredictor₁ κ w₀ t).ConsequenceInvariant C₁ := toPredictor_invariant_C₁ (brierIter_shuffle base D₁_pastDetermined σ₀_mem_C₁ κ hw t)

/-- `β_t = ½` exactly, at every step. -/
theorem fixedPredictor₁_β {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {w₀ : Weights Ω₁}
    (hw : w₀.shuffle σ₀ = w₀) (hpos : (∀ ω, 0 ≤ w₀ ω) ∧ ∀ ω ∈ D₁, 0 < w₀ ω) (t : ℕ) :
    βOf (fixedPredictor₁ κ w₀ t) = 1 / 2 := (coherent_invariant_iff_β ((brierIter_posOn base D₁ hκ hpos t).coherent 𝔔₁ ctx_subset_D₁)).mp
    (fixedPredictor₁_invariant κ hw t)

/-- Every `Q_t` is a member of the invariant family. -/
theorem fixedPredictor₁_eq_invFamily {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) {w₀ : Weights Ω₁}
    (hw : w₀.shuffle σ₀ = w₀) (hpos : (∀ ω, 0 ≤ w₀ ω) ∧ ∀ ω ∈ D₁, 0 < w₀ ω) (t : ℕ) :
    fixedPredictor₁ κ w₀ t = invFamily (qOf (fixedPredictor₁ κ w₀ t)) := by
  obtain ⟨q, _, _, hq⟩ := (coherent_invariant_iff (fixedPredictor₁ κ w₀ t)).mp
    ⟨(brierIter_posOn base D₁ hκ hpos t).coherent 𝔔₁ ctx_subset_D₁,
      fixedPredictor₁_invariant κ hw t⟩
  rw [hq, qOf_invFamily]

/-- Req. 5.4 holds for `J₁` and the fixed-initialisation trainer. -/
theorem fixedTrainer₁_req54 (κ : ℚ) {w₀ : Weights Ω₁} (hw : w₀.shuffle σ₀ = w₀) :
    Req54 base J₁ (fixedTrainer₁ κ w₀) := by
  refine ⟨J₁_objectiveInvariant, ?_⟩
  refine Trainer.jointQueryLawInvariant_of_invariant_predictors _
    (fun w : Weights Ω₁ => w.shuffle σ₀ = w) ?_ ?_ fun w hw' => toPredictor_invariant_C₁ hw'
  · intro p hp
    simp only [fixedTrainer₁, fixedTrainer, FinDist.pure, List.mem_singleton] at hp
    rw [hp]; exact hw
  · intro w hw' p hp
    simp only [fixedTrainer₁, fixedTrainer, FinDist.pure, List.mem_singleton] at hp
    rw [hp, ← brierStep_shuffle base D₁_pastDetermined σ₀_mem_C₁, hw']

end Tier0.Toy
