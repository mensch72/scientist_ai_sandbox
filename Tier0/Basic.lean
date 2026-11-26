import Mathlib
import Tier0.FinDist

/-!
# Tier 0 — generic definitions for finite worlds

Finite, rational-valued versions of the objects of Bengio et al. (2026),
"Safety from Honesty in a Disinterested AI Predictor" (arXiv:2606.29657v2):

* `FinPrior`              — the prior `P₀` (Def. 3.8) on a finite sample space `Ω`;
* `World`                 — sample space, Boolean variables, prior, and the set `𝒱_past` (Def. 3.17);
* `World.shufflings`      — the group `𝒞` of consequence shufflings (Def. 5.1);
* `Language`              — the statement language `ℒ` as a Boolean subalgebra of events;
* `QueryFamily`, `Predictor`, `Predictor.shuffle` — the query family `𝔔`, predictors `Q ∈ ℚ^𝔔`
  (Def. 3.19) and the transformed predictor `σQ` (Def. 5.1);
* `World.posterior`       — the Bayesian posterior `P_n` viewed as a predictor (Def. 3.8, 3.19);
* `Predictor.Coherent`    — coherence (Rényi's axioms for a conditional probability system).

Every departure from the paper is listed in `DEVIATIONS.md`.
-/

open scoped Pointwise

namespace Tier0

/-! ## Priors -/

/-- A prior on a finite sample space, given by rational point masses. -/
structure FinPrior (Ω : Type*) [Fintype Ω] where
  mass : Ω → ℚ
  mass_nonneg : ∀ ω, 0 ≤ mass ω
  mass_sum : ∑ ω, mass ω = 1

namespace FinPrior

variable {Ω : Type*} [Fintype Ω]

/-- `P(E)` for an event `E`. -/
def prob (P : FinPrior Ω) (E : Finset Ω) : ℚ := ∑ ω ∈ E, P.mass ω

/-- The uniform prior. -/
def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinPrior Ω where
  mass _ := 1 / (Fintype.card Ω : ℚ)
  mass_nonneg _ := by positivity
  mass_sum := by
    simp [Finset.card_univ]

end FinPrior

/-! ## Worlds, past variables and consequence shufflings (Def. 5.1) -/

/-- A finite world.  `Ω` is the sample space, `V` indexes the (Boolean) variables `𝒱⁺` of the
paper, `val v ω` is the value of variable `v` in world `ω`, `prior` is `P₀`, `past` is the
set `𝒱_past` of past variables (Def. 3.17) and `model` the set `𝒲` of causal-model variables. -/
structure World (Ω : Type*) [Fintype Ω] (V : Type*) where
  prior : FinPrior Ω
  val : V → Ω → Bool
  /-- `𝒱_past` as in Def. 3.17; it is meant to contain the model variables. -/
  past : Set V
  /-- The causal-model variables `𝒲`. -/
  model : Set V

namespace World

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- The event "variable `v` is true" — the statement named by `v`. -/
def stmt (v : V) : Finset Ω := Finset.univ.filter fun ω => 𝔚.val v ω = true

/-- `ω[𝒱_past] = ω'[𝒱_past]`: the two worlds have the same past. -/
def AgreeOnPast (ω ω' : Ω) : Prop := ∀ v ∈ 𝔚.past, 𝔚.val v ω = 𝔚.val v ω'

/-- The event `E` is determined by the past variables. -/
def PastDetermined (E : Finset Ω) : Prop := ∀ ω ω', 𝔚.AgreeOnPast ω ω' → (ω ∈ E ↔ ω' ∈ E)

/-- `P₀ = P₀ ∘ σ` on events. -/
def PreservesPrior (σ : Equiv.Perm Ω) : Prop :=
  ∀ E : Finset Ω, 𝔚.prior.prob (σ • E) = 𝔚.prior.prob E

/-- `∀ ω, ω[𝒱_past] = σ(ω)[𝒱_past]`. -/
def FixesPast (σ : Equiv.Perm Ω) : Prop := ∀ ω, 𝔚.AgreeOnPast (σ ω) ω

/-- **Def. 5.1.**  The group `𝒞` of consequence shufflings: bijections of `Ω` that preserve the
prior on events and leave every past variable unchanged. -/
def shufflings : Subgroup (Equiv.Perm Ω) where
  carrier := {σ | 𝔚.PreservesPrior σ ∧ 𝔚.FixesPast σ}
  mul_mem' := by
    rintro σ τ ⟨hσ, hσ'⟩ ⟨hτ, hτ'⟩
    refine ⟨fun E => ?_, fun ω v hv => ?_⟩
    · rw [mul_smul, hσ, hτ]
    · rw [Equiv.Perm.mul_apply, hσ' _ v hv, hτ' _ v hv]
  one_mem' := ⟨fun E => by rw [one_smul], fun _ _ _ => rfl⟩
  inv_mem' := by
    rintro σ ⟨hσ, hσ'⟩
    refine ⟨fun E => ?_, fun ω v hv => ?_⟩
    · rw [← hσ (σ⁻¹ • E), smul_inv_smul]
    · simpa using (hσ' (σ⁻¹ ω) v hv).symm

/-- The same world with the model variables `𝒲` counted as future, i.e. removed from the past. -/
def forgetModel : World Ω V := { 𝔚 with past := 𝔚.past \ 𝔚.model }

/-- The **strengthened** group `𝒞⁺`: shufflings that preserve the prior and fix the past variables
other than the model variables.  They may move `𝒲`. -/
def shufflingsPlus : Subgroup (Equiv.Perm Ω) := 𝔚.forgetModel.shufflings

/-- Every consequence shuffling in the sense of Def. 5.1 is one in the strengthened sense. -/
theorem shufflings_le_shufflingsPlus : 𝔚.shufflings ≤ 𝔚.shufflingsPlus :=
  fun _ hσ => ⟨hσ.1, fun ω v hv => hσ.2 ω v hv.1⟩

omit [DecidableEq Ω] in
@[simp] theorem forgetModel_prior : 𝔚.forgetModel.prior = 𝔚.prior := rfl

omit [DecidableEq Ω] in
@[simp] theorem forgetModel_val : 𝔚.forgetModel.val = 𝔚.val := rfl

omit [DecidableEq Ω] in
theorem forgetModel_past : 𝔚.forgetModel.past = 𝔚.past \ 𝔚.model := rfl

omit [DecidableEq Ω] in
/-- Being determined by the past without the model variables is stronger than being determined
by the past. -/
theorem PastDetermined.of_forgetModel {E : Finset Ω} (h : 𝔚.forgetModel.PastDetermined E) :
    𝔚.PastDetermined E :=
  fun ω ω' hω => h ω ω' fun v hv => hω v hv.1

theorem prob_smul_eq_sum (P : FinPrior Ω) (σ : Equiv.Perm Ω) (E : Finset Ω) :
    P.prob (σ • E) = ∑ ω ∈ E, P.mass (σ ω) := by
  unfold FinPrior.prob
  rw [Finset.smul_finset_def, Finset.sum_image]
  · rfl
  · intro a _ b _ hab
    exact σ.injective hab

/-- Prior preservation on events is the same as preservation of point masses. -/
theorem preservesPrior_iff_mass (σ : Equiv.Perm Ω) :
    𝔚.PreservesPrior σ ↔ ∀ ω, 𝔚.prior.mass (σ ω) = 𝔚.prior.mass ω := by
  constructor
  · intro h ω
    have := h {ω}
    rwa [prob_smul_eq_sum, FinPrior.prob, Finset.sum_singleton, Finset.sum_singleton] at this
  · intro h E
    rw [prob_smul_eq_sum]
    exact Finset.sum_congr rfl fun ω _ => h ω

theorem mem_shufflings_iff (σ : Equiv.Perm Ω) :
    σ ∈ 𝔚.shufflings ↔ 𝔚.PreservesPrior σ ∧ 𝔚.FixesPast σ := Iff.rfl

/-- The language generated by the statements of the variables in `vs`. -/
def language (vs : Set V) : BooleanSubalgebra (Finset Ω) :=
  BooleanSubalgebra.closure (𝔚.stmt '' vs)

/-- The events that depend on the world only through the variables in `vs`, as a Boolean
subalgebra. -/
def measurableWrt (vs : Set V) : BooleanSubalgebra (Finset Ω) where
  carrier := {x | ∀ ω ω', (∀ v ∈ vs, 𝔚.val v ω = 𝔚.val v ω') → (ω ∈ x ↔ ω' ∈ x)}
  supClosed' := fun x hx y hy ω ω' h => by
    simp only [Finset.mem_union, hx ω ω' h, hy ω ω' h]
  infClosed' := fun x hx y hy ω ω' h => by
    simp only [Finset.mem_inter, hx ω ω' h, hy ω ω' h]
  compl_mem' := fun {x} hx ω ω' h => by
    simp only [Finset.mem_compl, hx ω ω' h]
  bot_mem' := fun ω ω' _ => by simp

theorem stmt_mem_measurableWrt {vs : Set V} {v : V} (hv : v ∈ vs) :
    𝔚.stmt v ∈ 𝔚.measurableWrt vs := fun ω ω' h => by
  simp only [stmt, Finset.mem_filter, Finset.mem_univ, true_and, h v hv]

/-- The cell of `ω`: the worlds that agree with `ω` on all variables in the finite set `vs`. -/
noncomputable def cell {vs : Set V} (hvs : vs.Finite) (ω : Ω) : Finset Ω :=
  hvs.toFinset.inf fun v => if 𝔚.val v ω = true then 𝔚.stmt v else (𝔚.stmt v)ᶜ

theorem mem_cell {vs : Set V} (hvs : vs.Finite) (ω ω' : Ω) :
    ω' ∈ 𝔚.cell hvs ω ↔ ∀ v ∈ vs, 𝔚.val v ω = 𝔚.val v ω' := by
  simp only [cell, Finset.mem_inf, Set.Finite.mem_toFinset]
  refine forall₂_congr fun v _ => ?_
  cases h : 𝔚.val v ω <;> cases h' : 𝔚.val v ω' <;> simp [stmt, h']

theorem cell_mem_language {vs : Set V} (hvs : vs.Finite) (ω : Ω) :
    𝔚.cell hvs ω ∈ 𝔚.language vs := by
  refine Finset.inf_induction (p := (· ∈ 𝔚.language vs)) BooleanSubalgebra.top_mem
    (fun _ ha _ hb => BooleanSubalgebra.inf_mem ha hb) fun v hv => ?_
  have hmem : 𝔚.stmt v ∈ 𝔚.language vs :=
    BooleanSubalgebra.subset_closure ⟨v, hvs.mem_toFinset.mp hv, rfl⟩
  split_ifs
  · exact hmem
  · exact BooleanSubalgebra.compl_mem hmem

theorem sup_cell_eq {vs : Set V} (hvs : vs.Finite) {x : Finset Ω}
    (hx : ∀ ω ω', (∀ v ∈ vs, 𝔚.val v ω = 𝔚.val v ω') → (ω ∈ x ↔ ω' ∈ x)) :
    x.sup (𝔚.cell hvs) = x := by
  ext ω'
  simp only [Finset.mem_sup, mem_cell]
  exact ⟨fun ⟨ω, hω, h⟩ => (hx ω ω' h).mp hω, fun h => ⟨ω', h, fun _ _ => rfl⟩⟩

/-- The language generated by finitely many variables consists of exactly the events that depend
on the world only through the values of those variables. -/
theorem mem_language_iff {vs : Set V} (hvs : vs.Finite) (x : Finset Ω) :
    x ∈ 𝔚.language vs ↔
      ∀ ω ω', (∀ v ∈ vs, 𝔚.val v ω = 𝔚.val v ω') → (ω ∈ x ↔ ω' ∈ x) := by
  constructor
  · intro hx
    exact (BooleanSubalgebra.closure_le (L := 𝔚.measurableWrt vs)).mpr
      (by rintro _ ⟨v, hv, rfl⟩; exact 𝔚.stmt_mem_measurableWrt hv) hx
  · intro hx
    rw [← 𝔚.sup_cell_eq hvs hx]
    exact Finset.sup_induction (p := (· ∈ 𝔚.language vs)) (BooleanSubalgebra.bot_mem)
      (fun _ ha _ hb => BooleanSubalgebra.sup_mem ha hb) fun ω _ => 𝔚.cell_mem_language hvs ω

/-- The clause "take `σx = x` when `𝒱_past` determines `x`" of Def. 5.1 is automatic for events:
a shuffling fixes every past-determined event. -/
theorem smul_eq_of_pastDetermined {σ : Equiv.Perm Ω} (hσ : σ ∈ 𝔚.shufflings) {E : Finset Ω}
    (hE : 𝔚.PastDetermined E) : σ • E = E := by
  ext ω
  rw [← Finset.inv_smul_mem_iff]
  exact hE _ _ ((𝔚.shufflings.inv_mem hσ).2 ω)

end World

/-! ## Languages, queries and predictors -/

section Language

/-- A statement language: a Boolean subalgebra of the events of `Ω`.  A statement is identified
with the event on which it is true. -/
abbrev Language (Ω : Type*) [Fintype Ω] [DecidableEq Ω] := BooleanSubalgebra (Finset Ω)

/-- The partial action of `σ` on a language: `σ • x` is the image event, and it is *nameable* if it
is again a statement of `L`. -/
def Language.Nameable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (L : Language Ω)
    (σ : Equiv.Perm Ω) (x : Finset Ω) : Prop := σ • x ∈ L

variable {Ω : Type*} [DecidableEq Ω]

/-- A query `(x, y)`: "how probable is `y` in context `x`?".  First component is the context. -/
abbrev Query (Ω : Type*) := Finset Ω × Finset Ω

/-- A query family `𝔔` (Def. 3.19): a set of queries whose contexts are not `⊥`. -/
structure QueryFamily (Ω : Type*) [DecidableEq Ω] where
  queries : Set (Query Ω)
  ctx_ne_bot : ∀ q ∈ queries, q.1 ≠ ∅

namespace QueryFamily

/-- The shufflings that map the query family onto itself.  Only for these is `σQ` a predictor on
the same family. -/
abbrev stabilizer (𝔔 : QueryFamily Ω) : Subgroup (Equiv.Perm Ω) :=
  MulAction.stabilizer (Equiv.Perm Ω) 𝔔.queries

theorem smul_mem {𝔔 : QueryFamily Ω} {σ : Equiv.Perm Ω} (hσ : σ ∈ 𝔔.stabilizer) {q : Query Ω}
    (hq : q ∈ 𝔔.queries) : σ • q ∈ 𝔔.queries := by
  have h : σ • 𝔔.queries = 𝔔.queries := MulAction.mem_stabilizer_iff.mp hσ
  rw [← h]
  exact Set.smul_mem_smul_set hq

/-- `σ` applied to a query of the family, as a query of the family. -/
def smulQuery {𝔔 : QueryFamily Ω} (σ : 𝔔.stabilizer) (q : {q // q ∈ 𝔔.queries}) :
    {q // q ∈ 𝔔.queries} :=
  ⟨(σ : Equiv.Perm Ω) • q.1, smul_mem σ.2 q.2⟩

/-- The queries of a language `L` in the context of a dataset `D`: contexts are the non-`⊥`
statements below `D`, targets are the statements below the context. -/
def ofLanguage [Fintype Ω] (L : Language Ω) (D : Finset Ω) : QueryFamily Ω where
  queries := {q | q.1 ∈ L ∧ q.2 ∈ L ∧ q.1 ≠ ∅ ∧ q.1 ⊆ D ∧ q.2 ⊆ q.1}
  ctx_ne_bot := fun _ h => h.2.2.1

/-- The elements of a group `G` of shufflings that fix every query of `𝔔`.  The *effective group*
of `G` on `𝔔` is `G` modulo this kernel. -/
def actionKernel (𝔔 : QueryFamily Ω) (G : Subgroup (Equiv.Perm Ω)) : Subgroup G where
  carrier := {σ | ∀ q ∈ 𝔔.queries, (σ : Equiv.Perm Ω) • q = q}
  mul_mem' := fun {σ τ} hσ hτ q hq => by
    rw [Subgroup.coe_mul, mul_smul, hτ q hq, hσ q hq]
  one_mem' := fun q _ => by rw [Subgroup.coe_one, one_smul]
  inv_mem' := fun {σ} hσ q hq => by
    rw [Subgroup.coe_inv, inv_smul_eq_iff, hσ q hq]

end QueryFamily

/-- A predictor on the query family `𝔔` (Def. 3.19): a rational number `Q(y | x)` for every
query `(x, y) ∈ 𝔔`. -/
def Predictor (𝔔 : QueryFamily Ω) : Type _ := {q // q ∈ 𝔔.queries} → ℚ

noncomputable instance (𝔔 : QueryFamily Ω) : DecidableEq (Predictor 𝔔) := Classical.decEq _

namespace Predictor

variable {𝔔 : QueryFamily Ω}

@[ext] theorem ext {Q Q' : Predictor 𝔔} (h : ∀ q, Q q = Q' q) : Q = Q' := funext h

/-- **Def. 5.1**, the transformed predictor `σQ : (x, y) ↦ Q(σy | σx)`. -/
def shuffle (σ : 𝔔.stabilizer) (Q : Predictor 𝔔) : Predictor 𝔔 := fun q => Q (𝔔.smulQuery σ q)

/-- Coherence: for each context, `Q(· | x)` is a finitely additive probability on the statements,
concentrated on `x`, and the contexts are linked by the product rule.  (Rényi's axioms for a
conditional probability system, restricted to the queries that are in `𝔔`.) -/
structure Coherent (Q : Predictor 𝔔) : Prop where
  nonneg : ∀ q, 0 ≤ Q q
  self : ∀ x (h : (x, x) ∈ 𝔔.queries), Q ⟨(x, x), h⟩ = 1
  inter : ∀ x y (h : (x, y) ∈ 𝔔.queries) (h' : (x, y ∩ x) ∈ 𝔔.queries),
    Q ⟨(x, y), h⟩ = Q ⟨(x, y ∩ x), h'⟩
  add : ∀ x y z (hy : (x, y) ∈ 𝔔.queries) (hz : (x, z) ∈ 𝔔.queries)
    (hyz : (x, y ∪ z) ∈ 𝔔.queries), Disjoint y z →
    Q ⟨(x, y ∪ z), hyz⟩ = Q ⟨(x, y), hy⟩ + Q ⟨(x, z), hz⟩
  chain : ∀ x z y (hz : (x, z) ∈ 𝔔.queries) (hy : (x, y) ∈ 𝔔.queries)
    (hzy : (z, y) ∈ 𝔔.queries), y ⊆ z → z ⊆ x →
    Q ⟨(x, y), hy⟩ = Q ⟨(z, y), hzy⟩ * Q ⟨(x, z), hz⟩

end Predictor

end Language

/-! ## The posterior as a predictor -/

namespace World

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {V : Type*} (𝔚 : World Ω V)

/-- The Bayesian posterior `P_n(y | x) = P₀(y | x, D)` as a predictor on `𝔔` (Def. 3.8, 3.19).
Division by zero yields `0`, as everywhere in `ℚ`. -/
def posterior (D : Finset Ω) (𝔔 : QueryFamily Ω) : Predictor 𝔔 :=
  fun q => 𝔚.prior.prob (q.1.2 ∩ q.1.1 ∩ D) / 𝔚.prior.prob (q.1.1 ∩ D)

end World

end Tier0
