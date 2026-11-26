import Tier0.TwoTheories
import Tier0.Trainer

/-!
# A randomly initialised trainer that satisfies Req. 5.4⁺ on the two-theory world

`trainer₂` (in `Tier0/TwoTrainer.lean`) symmetrises its initial distribution over the 512-element
group `G₂`, so it satisfies Req. 5.4 (b) only for `G₂`.  The strengthened group `C₂ ≅ S₄⁴` has
`24⁴ = 331 776` elements.  Here the initial distribution is symmetrised over **all** of `C₂`,
using the product structure instead of a hand-written enumeration: an element of `C₂` is an
independent permutation of the four worlds `(W, η)` in each of the four past fibres `(θ, ηp)`.
The generic theorem `brierTrainer_jointQueryLawInvariant` then gives Req. 5.4⁺ with no new
invariance argument.
-/

open scoped Pointwise

namespace Tier0.Two

/-- The 24 permutations of the fibre coordinates `(W, η)`. -/
def fibrePerms : List (Equiv.Perm (Theory × Bool)) :=
  permsOfList [(.T₁, false), (.T₁, true), (.T₂, false), (.T₂, true)]

/-- All `24⁴` families of fibre permutations, one permutation for each past fibre `(θ, ηp)`. -/
def fibreFamilies : List (Bool × Bool → Equiv.Perm (Theory × Bool)) :=
  fibrePerms.flatMap fun g₀₀ => fibrePerms.flatMap fun g₀₁ =>
    fibrePerms.flatMap fun g₁₀ => fibrePerms.map fun g₁₁ => fun ab =>
      match ab with
      | (false, false) => g₀₀
      | (false, true) => g₀₁
      | (true, false) => g₁₀
      | (true, true) => g₁₁

/-! ### Generic list lemma: a four-fold nested `flatMap` is a map over a product list -/

/-- A four-fold nested `flatMap`/`map` over one list is a single `map` over the product list. -/
theorem flatMap₄_eq_map_product {α β : Type*} (l : List α) (F : α → α → α → α → β) :
    (l.flatMap fun a => l.flatMap fun b => l.flatMap fun c => l.map fun d => F a b c d) =
      (l ×ˢ l ×ˢ l ×ˢ l).map fun p => F p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  simp only [SProd.sprod, List.product, List.map_flatMap, List.map_map,
    Function.comp_def]

/-! ### The list of fibre permutations -/

/-- The four fibre coordinates `(W, η)`, listed. -/
theorem fibreCoords_complete (x : Theory × Bool) :
    x ∈ [(Theory.T₁, false), (Theory.T₁, true), (Theory.T₂, false), (Theory.T₂, true)] := by
  revert x; decide

theorem fibreCoords_nodup :
    [(Theory.T₁, false), (Theory.T₁, true), (Theory.T₂, false), (Theory.T₂, true)].Nodup := by
  decide

/-- Every permutation of `(W, η)` is in `fibrePerms`. -/
theorem mem_fibrePerms (f : Equiv.Perm (Theory × Bool)) : f ∈ fibrePerms :=
  mem_permsOfList_iff.2 fun {x} _ => fibreCoords_complete x

theorem fibrePerms_nodup : fibrePerms.Nodup := nodup_permsOfList fibreCoords_nodup

theorem fibrePerms_length : fibrePerms.length = 24 := by
  rw [fibrePerms, length_permsOfList]
  rfl

/-! ### The list of families of fibre permutations -/

/-- The family with the four given components. -/
def mkFamily (p : Equiv.Perm (Theory × Bool) × Equiv.Perm (Theory × Bool) ×
    Equiv.Perm (Theory × Bool) × Equiv.Perm (Theory × Bool)) :
    Bool × Bool → Equiv.Perm (Theory × Bool) := fun ab =>
  match ab with
  | (false, false) => p.1
  | (false, true) => p.2.1
  | (true, false) => p.2.2.1
  | (true, true) => p.2.2.2

/-- A family is determined by, and built from, its four components. -/
theorem mkFamily_components (g : Bool × Bool → Equiv.Perm (Theory × Bool)) :
    mkFamily (g (false, false), g (false, true), g (true, false), g (true, true)) = g := by
  funext ab
  obtain ⟨a, b⟩ := ab
  cases a <;> cases b <;> rfl

theorem mkFamily_injective : Function.Injective mkFamily := by
  intro p p' h
  have h₀₀ := congrFun h (false, false)
  have h₀₁ := congrFun h (false, true)
  have h₁₀ := congrFun h (true, false)
  have h₁₁ := congrFun h (true, true)
  exact Prod.ext h₀₀ (Prod.ext h₀₁ (Prod.ext h₁₀ h₁₁))

/-- `fibreFamilies` as a single map over the four-fold product of `fibrePerms`. -/
theorem fibreFamilies_eq :
    fibreFamilies = (fibrePerms ×ˢ fibrePerms ×ˢ fibrePerms ×ˢ fibrePerms).map mkFamily :=
  flatMap₄_eq_map_product fibrePerms fun g₀₀ g₀₁ g₁₀ g₁₁ => mkFamily (g₀₀, g₀₁, g₁₀, g₁₁)

/-- Every family of fibre permutations is in `fibreFamilies`. -/
theorem mem_fibreFamilies (g : Bool × Bool → Equiv.Perm (Theory × Bool)) :
    g ∈ fibreFamilies := by
  rw [fibreFamilies_eq, List.mem_map]
  refine ⟨(g (false, false), g (false, true), g (true, false), g (true, true)), ?_,
    mkFamily_components g⟩
  simp only [List.mem_product, mem_fibrePerms, and_self]

theorem fibreFamilies_nodup : fibreFamilies.Nodup := by
  rw [fibreFamilies_eq]
  exact List.Nodup.map mkFamily_injective
    (fibrePerms_nodup.product (fibrePerms_nodup.product (fibrePerms_nodup.product fibrePerms_nodup)))

theorem fibreFamilies_length : fibreFamilies.length = 24 ^ 4 := by
  rw [fibreFamilies_eq, List.length_map]
  simp only [List.length_product, fibrePerms_length]
  norm_num

/-! ### The list `HC₂` of all elements of `C₂` -/

/-- An explicit list of all elements of `C₂`. -/
def HC₂ : List (Equiv.Perm Ω₂) := fibreFamilies.map fibreHom

/-- `HC₂` lists exactly the elements of `C₂`, … -/
theorem mem_HC₂_iff (σ : Equiv.Perm Ω₂) : σ ∈ HC₂ ↔ σ ∈ C₂ := by
  rw [← fibreHom_range, MonoidHom.mem_range, HC₂, List.mem_map]
  exact ⟨fun ⟨g, _, hg⟩ => ⟨g, hg⟩, fun ⟨g, hg⟩ => ⟨g, mem_fibreFamilies g, hg⟩⟩

/-- … without repetition. -/
theorem HC₂_nodup : HC₂.Nodup := fibreFamilies_nodup.map fibreHom_injective

theorem HC₂_length : HC₂.length = 24 ^ 4 := by
  rw [HC₂, List.length_map, fibreFamilies_length]

/-- `HC₂` is closed under right multiplication by elements of `C₂`. -/
theorem mul_mem_HC₂ {h σ : Equiv.Perm Ω₂} (hh : h ∈ HC₂) (hσ : σ ∈ C₂) : h * σ ∈ HC₂ :=
  (mem_HC₂_iff _).2 (C₂.mul_mem ((mem_HC₂_iff h).1 hh) hσ)

/-- The Brier trainer on the two-theory world with the initial distribution symmetrised over all
of `C₂`: an independent uniformly random permutation of `(W, η)` in each past fibre. -/
def trainer₂C (𝔔 : QueryFamily Ω₂) (κ : ℚ) (μ₀ : FinDist (Weights Ω₂)) :
    Trainer 𝔔 (Weights Ω₂) :=
  brierTrainer two D₂ 𝔔 κ HC₂ μ₀

/-- Req. 5.4 (b), joint partial-action form, for the whole strengthened group `C₂`, on every
query family. -/
theorem trainer₂C_jointQueryLawInvariant (𝔔 : QueryFamily Ω₂) (κ : ℚ)
    (μ₀ : FinDist (Weights Ω₂)) : (trainer₂C 𝔔 κ μ₀).JointQueryLawInvariant C₂ := by
  have key : (brierTrainer twoPlus D₂ 𝔔 κ HC₂ μ₀).JointQueryLawInvariant C₂ :=
    brierTrainer_jointQueryLawInvariant twoPlus D₂_pastDetermined_plus 𝔔 κ HC₂_nodup μ₀ C₂
      fun σ hσ => ⟨σ, hσ, fun _ hh => mul_mem_HC₂ hh hσ, fun _ _ _ => rfl⟩
  exact key

/-- **A randomly initialised trainer satisfying the strengthened Req. 5.4⁺**, on every query
family and for every initial distribution `μ₀`. -/
theorem trainer₂C_req54Plus (𝔔 : QueryFamily Ω₂) (κ : ℚ) (μ₀ : FinDist (Weights Ω₂)) :
    Req54Plus two (fullBrier two D₂ 𝔔) (trainer₂C 𝔔 κ μ₀) where
  objective := fullBrier_objectiveInvariant twoPlus D₂_pastDetermined_plus 𝔔
  process := trainer₂C_jointQueryLawInvariant 𝔔 κ μ₀

end Tier0.Two
