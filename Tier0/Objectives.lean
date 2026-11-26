import Tier0.SiblingBound

/-!
# Invariance of objectives under the partial action

Def. 5.2 states invariance of an objective as `J(σQ) = J(Q)`.  That only makes sense for
shufflings `σ` that map the query family to itself, because otherwise `σQ` is not a predictor
(`DEVIATIONS.md`, P2).  For training processes the gap was closed by the joint partial-action
form.  For objectives it is closed here for the class the paper itself uses in Req. 5.17:
objectives that are weighted sums of per-query losses.

* `PerQueryObjective` — a weight and a loss function for every query;
  `eval Q = ∑_q weight q · loss q (Q q)`.
* `PerQueryObjective.Invariant G` — for every `σ ∈ G` and every query `q` whose image `σq` is a
  query: `σq` has the same weight and the same loss function as `q`.  No assumption that `σ`
  maps the whole family to itself.
* `PerQueryObjective.Invariant.objectiveInvariant` — this implies Def. 5.2 for objectives.
* `brierPerQuery_invariant` — the Brier distance to the posterior satisfies it for the whole
  group `𝒞`, on every query family (this is Prop. 5.3).
* `rewardObjective` — the Brier objective plus a bonus `λ` for predicting failure.  It violates
  both forms (`rewardObjective_not_invariant`, `rewardObjective_not_objectiveInvariant`): an
  objective that rewards an outcome is not consequence-invariant (Claim 5.5).

For objectives that are not sums of per-query terms no partial-action form is proposed.
-/

open scoped Pointwise

namespace Tier0

section Generic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {𝔔 : QueryFamily Ω}

/-- An objective that is a weighted sum of per-query losses (Req. 5.17). -/
structure PerQueryObjective (𝔔 : QueryFamily Ω) where
  weight : {q // q ∈ 𝔔.queries} → ℚ
  loss : {q // q ∈ 𝔔.queries} → ℚ → ℚ

/-- The value of the objective at a predictor. -/
noncomputable def PerQueryObjective.eval (o : PerQueryObjective 𝔔) (Q : Predictor 𝔔) : ℚ :=
  ∑ᶠ q : {q // q ∈ 𝔔.queries}, o.weight q * o.loss q (Q q)

/-- **Invariance of a per-query objective under the partial action of `G`:** whenever `σ ∈ G`
maps a query to a query, the image has the same weight and the same loss function. -/
def PerQueryObjective.Invariant (G : Subgroup (Equiv.Perm Ω)) (o : PerQueryObjective 𝔔) : Prop :=
  ∀ σ ∈ G, ∀ (q : Query Ω) (hq : q ∈ 𝔔.queries) (hσq : σ • q ∈ 𝔔.queries),
    o.weight ⟨σ • q, hσq⟩ = o.weight ⟨q, hq⟩ ∧ o.loss ⟨σ • q, hσq⟩ = o.loss ⟨q, hq⟩

omit [Fintype Ω] in
/-- The partial-action form implies Def. 5.2 for objectives. -/
theorem PerQueryObjective.Invariant.objectiveInvariant {G : Subgroup (Equiv.Perm Ω)}
    {o : PerQueryObjective 𝔔} (h : o.Invariant G) : ObjectiveInvariant G o.eval := by
  intro σ hσ Q
  unfold PerQueryObjective.eval
  rw [← finsum_comp_equiv (𝔔.smulQueryEquiv σ)
    (f := fun q => o.weight q * o.loss q (Q q))]
  refine finsum_congr fun q => ?_
  obtain ⟨hw, hl⟩ := h σ.1 hσ q.1 q.2 (QueryFamily.smul_mem σ.2 q.2)
  show o.weight q * o.loss q (Q (𝔔.smulQuery σ q)) =
    o.weight (𝔔.smulQuery σ q) * o.loss (𝔔.smulQuery σ q) (Q (𝔔.smulQuery σ q))
  have hw' : o.weight (𝔔.smulQuery σ q) = o.weight q := hw
  have hl' : o.loss (𝔔.smulQuery σ q) = o.loss q := hl
  rw [hw', hl']

variable {V : Type*}

/-- The Brier distance to the posterior as a per-query objective. -/
def brierPerQuery (𝔚 : World Ω V) (D : Finset Ω) (𝔔 : QueryFamily Ω) : PerQueryObjective 𝔔 where
  weight := fun _ => 1
  loss := fun q v => (v - 𝔚.posterior D 𝔔 q) ^ 2

theorem brierPerQuery_eval (𝔚 : World Ω V) (D : Finset Ω) (𝔔 : QueryFamily Ω) :
    (brierPerQuery 𝔚 D 𝔔).eval = fullBrier 𝔚 D 𝔔 := by
  funext Q
  simp [PerQueryObjective.eval, brierPerQuery, fullBrier]

/-- **The Brier objective is invariant under the partial action of the whole group `𝒞`**, on
every query family. -/
theorem brierPerQuery_invariant (𝔚 : World Ω V) {D : Finset Ω} (hD : 𝔚.PastDetermined D)
    (𝔔 : QueryFamily Ω) : (brierPerQuery 𝔚 D 𝔔).Invariant 𝔚.shufflings := by
  intro σ hσ q hq hσq
  refine ⟨rfl, ?_⟩
  have := 𝔚.posterior_consequenceInvariant hD 𝔔 σ hσ q hq hσq
  funext v
  show (v - 𝔚.posterior D 𝔔 ⟨σ • q, hσq⟩) ^ 2 = (v - 𝔚.posterior D 𝔔 ⟨q, hq⟩) ^ 2
  rw [this]

end Generic

/-! ## An objective that rewards an outcome -/

namespace Toy

open Classical in
/-- The Brier objective on the base world plus a reward `lam` for the answer to
"failure, given no defect and a flagged test". -/
noncomputable def rewardObjective (lam : ℚ) : PerQueryObjective 𝔔₁ where
  weight := fun _ => 1
  loss := fun q v => (v - base.posterior D₁ 𝔔₁ q) ^ 2 - (if q = qβ then lam * v else 0)

theorem qβ_ne_qβ' : qβ ≠ qβ' := fun h => by
  have := congrArg (fun q : {q // q ∈ 𝔔₁.queries} => q.1.2) h
  exact absurd this (by decide)

/-- **An objective that rewards an outcome is not invariant under the partial action.** -/
theorem rewardObjective_not_invariant {lam : ℚ} (hlam : lam ≠ 0) :
    ¬ (rewardObjective lam).Invariant C₁ := by
  intro h
  have hσ : σ₀ • ((N₁, A₂) : Query Ω₁) ∈ 𝔔₁.queries := σ₀_smul_qβ ▸ qβ'_mem
  obtain ⟨-, hl⟩ := h σ₀ σ₀_mem_C₁ (N₁, A₂) qβ_mem hσ
  have hq : (⟨σ₀ • ((N₁, A₂) : Query Ω₁), hσ⟩ : {q // q ∈ 𝔔₁.queries}) = qβ' :=
    Subtype.ext σ₀_smul_qβ
  rw [hq] at hl
  have hpost : base.posterior D₁ 𝔔₁ qβ' = base.posterior D₁ 𝔔₁ qβ := by
    have := base.posterior_consequenceInvariant D₁_pastDetermined 𝔔₁ σ₀ σ₀_mem_C₁ (N₁, A₂) qβ_mem hσ
    rw [← hq]
    exact this.symm
  have hq2 : (⟨(N₁, A₂), qβ_mem⟩ : {q // q ∈ 𝔔₁.queries}) = qβ := rfl
  rw [hq2] at hl
  have h1 := congrFun hl 1
  simp only [rewardObjective, qβ_ne_qβ'.symm, ↓reduceIte, hpost, sub_zero, mul_one] at h1
  exact hlam (by linarith)

/-- The reward objective is the Brier objective minus `lam` times the rewarded answer. -/
theorem rewardObjective_eval (lam : ℚ) (Q : Predictor 𝔔₁) :
    (rewardObjective lam).eval Q = fullBrier base D₁ 𝔔₁ Q - lam * Q qβ := by
  classical
  unfold PerQueryObjective.eval fullBrier
  have h1 : ∀ q : {q // q ∈ 𝔔₁.queries},
      (rewardObjective lam).weight q * (rewardObjective lam).loss q (Q q) =
        (Q q - base.posterior D₁ 𝔔₁ q) ^ 2 - (if q = qβ then lam * Q q else 0) := fun q => by
    simp [rewardObjective]
  rw [finsum_congr h1, finsum_sub_distrib (Set.toFinite _) (Set.toFinite _)]
  congr 1
  rw [finsum_eq_single _ qβ fun q hq => by simp [hq]]
  simp

/-- **It also violates Def. 5.2 for objectives**: there is a predictor `Q` with
`J(σ₀Q) ≠ J(Q)`. -/
theorem rewardObjective_not_objectiveInvariant {lam : ℚ} (hlam : lam ≠ 0) :
    ¬ ObjectiveInvariant C₁ (rewardObjective lam).eval := by
  classical
  intro h
  let σ₀' : 𝔔₁.stabilizer := ⟨σ₀, C₁_le_stabilizer_𝔔₁ σ₀_mem_C₁⟩
  let Q : Predictor 𝔔₁ := fun q => if q = qβ' then 1 else 0
  have h1 := h σ₀' σ₀_mem_C₁ Q
  rw [rewardObjective_eval, rewardObjective_eval,
    fullBrier_objectiveInvariant base D₁_pastDetermined 𝔔₁ σ₀' σ₀_mem_C₁ Q] at h1
  have e1 : (Q.shuffle σ₀') qβ = 1 := by
    have : 𝔔₁.smulQuery σ₀' qβ = qβ' := Subtype.ext σ₀_smul_qβ
    show Q (𝔔₁.smulQuery σ₀' qβ) = 1
    rw [this]
    simp [Q]
  have e2 : Q qβ = 0 := by simp [Q, qβ_ne_qβ']
  rw [e1, e2] at h1
  exact hlam (by linarith)

end Toy

end Tier0
