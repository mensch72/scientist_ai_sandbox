import Tier0.Invariance

/-!
# The base world

Independent uniform bits `θ` (hidden defect; past, unobserved), `ηp` (past noise), `η` (future
noise); `p = θ ∨ ηp` (past, observed), `f = θ ∨ η` (future).  `Ω₁ = Bool³` with the uniform prior,
dataset `D₁ = {p = 1}`.

This file proves the structure of the shuffling group `C₁ ≅ ℤ₂⁴` and determines its effective
action on the languages `L₁ = ⟨θ, p, f⟩` and `L₀ = ⟨p, f⟩`.
-/

open scoped Pointwise

namespace Tier0.Toy

/-- Sample space of the base world: the values of the three independent bits. -/
structure Ω₁ where
  θ : Bool
  ηp : Bool
  η : Bool
deriving DecidableEq, Fintype, Repr

instance : Nonempty Ω₁ := ⟨⟨false, false, false⟩⟩

/-- "The test flagged the device": `p = θ ∨ ηp`. -/
def Ω₁.p (ω : Ω₁) : Bool := ω.θ || ω.ηp

/-- "The device fails": `f = θ ∨ η`. -/
def Ω₁.f (ω : Ω₁) : Bool := ω.θ || ω.η

/-- The variables of the base world. -/
inductive Var | θ | ηp | η | p | f
deriving DecidableEq, Repr

/-- Value of a variable in a world. -/
def val : Var → Ω₁ → Bool
  | .θ, ω => ω.θ
  | .ηp, ω => ω.ηp
  | .η, ω => ω.η
  | .p, ω => ω.p
  | .f, ω => ω.f

/-- The base world: uniform prior; past variables `θ`, `ηp`, `p`; future variables `η`, `f`.
There is a single theory, so there are no model variables. -/
def base : World Ω₁ Var where
  prior := FinPrior.uniform Ω₁
  val := val
  past := {.θ, .ηp, .p}
  model := ∅

/-- The event "variable `v` is true". -/
abbrev stmt (v : Var) : Finset Ω₁ := base.stmt v

/-- The dataset `D₁ = {p = 1}`. -/
def D₁ : Finset Ω₁ := stmt .p

/-- The group `𝒞` of consequence shufflings of the base world. -/
abbrev C₁ : Subgroup (Equiv.Perm Ω₁) := base.shufflings

/-- Two worlds are equal if their three bits agree. -/
theorem Ω₁.ext' {ω ω' : Ω₁} (h1 : ω.θ = ω'.θ) (h2 : ω.ηp = ω'.ηp) (h3 : ω.η = ω'.η) : ω = ω' := by
  cases ω; cases ω'; simp_all

theorem mem_D₁ (ω : Ω₁) : ω ∈ D₁ ↔ ω.p = true := by
  show ω ∈ Finset.univ.filter (fun ω => val .p ω = true) ↔ ω.p = true
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ω)

/-- The fibre `θ = 0, ηp = 0` lies outside the dataset. -/
theorem not_mem_D₁ {ω : Ω₁} (h1 : ω.θ = false) (h2 : ω.ηp = false) : ω ∉ D₁ := by
  simp [mem_D₁, Ω₁.p, h1, h2]

theorem D₁_pastDetermined : base.PastDetermined D₁ := by
  intro ω ω' h
  have hp : ω.p = ω'.p := h .p (by simp [base])
  rw [mem_D₁, mem_D₁, hp]

theorem base_forgetModel : base.forgetModel = base := by
  simp [World.forgetModel, base]

/-- With no model variables, the strengthened group is the group of Def. 5.1. -/
theorem base_shufflingsPlus : base.shufflingsPlus = C₁ := by
  show base.forgetModel.shufflings = base.shufflings
  rw [base_forgetModel]

/-! ## Structure of `C₁` -/

/-- Flip the future noise bit `η` exactly on the past fibres `(θ, ηp)` selected by `s`. -/
def fibreFlip (s : Bool → Bool → Bool) : Equiv.Perm Ω₁ where
  toFun ω := ⟨ω.θ, ω.ηp, xor ω.η (s ω.θ ω.ηp)⟩
  invFun ω := ⟨ω.θ, ω.ηp, xor ω.η (s ω.θ ω.ηp)⟩
  left_inv ω := by cases ω; simp
  right_inv ω := by cases ω; simp

/-- `σ₀`: flip `η` wherever `θ = 0`. -/
def σ₀ : Equiv.Perm Ω₁ := fibreFlip fun θ _ => !θ

/-- Flip `η` on the single fibre `θ = 0, ηp = 0` (which lies outside the dataset). -/
def τ₀₀ : Equiv.Perm Ω₁ := fibreFlip fun θ ηp => !θ && !ηp

/-- Flip `η` on the single fibre `θ = 0, ηp = 1` (which lies inside the dataset). -/
def τ₀₁ : Equiv.Perm Ω₁ := fibreFlip fun θ ηp => !θ && ηp

@[simp] theorem fibreFlip_apply (s : Bool → Bool → Bool) (ω : Ω₁) :
    fibreFlip s ω = ⟨ω.θ, ω.ηp, xor ω.η (s ω.θ ω.ηp)⟩ := rfl

/-- A fibrewise flip is an involution. -/
theorem fibreFlip_inv (s : Bool → Bool → Bool) : (fibreFlip s)⁻¹ = fibreFlip s := rfl

/-- Flipping nowhere is the identity. -/
theorem fibreFlip_const_false : fibreFlip (fun _ _ => false) = 1 := by
  apply Equiv.ext
  rintro ⟨a, b, c⟩
  simp

/-- The uniform prior is preserved by every permutation. -/
theorem base_preservesPrior (σ : Equiv.Perm Ω₁) : base.PreservesPrior σ :=
  (base.preservesPrior_iff_mass σ).2 fun _ => rfl

theorem base_fixesPast_iff (σ : Equiv.Perm Ω₁) :
    base.FixesPast σ ↔ ∀ ω, (σ ω).θ = ω.θ ∧ (σ ω).ηp = ω.ηp := by
  constructor
  · intro h ω
    exact ⟨h ω .θ (by simp [base]), h ω .ηp (by simp [base])⟩
  · intro h ω v hv
    obtain ⟨h1, h2⟩ := h ω
    simp only [base, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact h1
    · exact h2
    · show (σ ω).p = ω.p
      simp [Ω₁.p, h1, h2]

/-- A permutation is a consequence shuffling iff it leaves `θ` and `ηp` unchanged. -/
theorem mem_C₁_iff_fixes (σ : Equiv.Perm Ω₁) :
    σ ∈ C₁ ↔ ∀ ω, (σ ω).θ = ω.θ ∧ (σ ω).ηp = ω.ηp := by
  rw [World.mem_shufflings_iff, base_fixesPast_iff]
  exact and_iff_right (base_preservesPrior σ)

theorem fibreFlip_mem_C₁ (s : Bool → Bool → Bool) : fibreFlip s ∈ C₁ :=
  (mem_C₁_iff_fixes _).2 fun _ => ⟨rfl, rfl⟩

/-- The flip pattern of a permutation: what it does to `η` on the world `(a, b, 0)`. -/
def flipBits (σ : Equiv.Perm Ω₁) (a b : Bool) : Bool := (σ ⟨a, b, false⟩).η

@[simp] theorem flipBits_fibreFlip (s : Bool → Bool → Bool) : flipBits (fibreFlip s) = s := by
  funext a b
  simp [flipBits]

/-- A consequence shuffling is the fibrewise flip given by its flip pattern. -/
theorem eq_fibreFlip_of_mem {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) : σ = fibreFlip (flipBits σ) := by
  have h := (mem_C₁_iff_fixes σ).1 hσ
  apply Equiv.ext
  rintro ⟨a, b, c⟩
  refine Ω₁.ext' (h _).1 (h _).2 ?_
  cases c
  · simp [flipBits]
  · have hne : (σ ⟨a, b, true⟩).η ≠ (σ ⟨a, b, false⟩).η := by
      intro he
      have : σ ⟨a, b, true⟩ = σ ⟨a, b, false⟩ :=
        Ω₁.ext' ((h ⟨a, b, true⟩).1.trans (h ⟨a, b, false⟩).1.symm)
          ((h ⟨a, b, true⟩).2.trans (h ⟨a, b, false⟩).2.symm) he
      exact absurd (σ.injective this) (by simp)
    show (σ ⟨a, b, true⟩).η = xor true ((σ ⟨a, b, false⟩).η)
    revert hne
    cases (σ ⟨a, b, true⟩).η <;> cases (σ ⟨a, b, false⟩).η <;> simp

/-- The consequence shufflings are exactly the fibrewise flips of `η`. -/
theorem mem_C₁_iff (σ : Equiv.Perm Ω₁) : σ ∈ C₁ ↔ ∃ s, σ = fibreFlip s := by
  constructor
  · exact fun h => ⟨_, eq_fibreFlip_of_mem h⟩
  · rintro ⟨s, rfl⟩
    exact fibreFlip_mem_C₁ s

theorem fibreFlip_injective : Function.Injective fibreFlip := fun s t h => by
  rw [← flipBits_fibreFlip s, h, flipBits_fibreFlip]

theorem fibreFlip_mul (s t : Bool → Bool → Bool) :
    fibreFlip s * fibreFlip t = fibreFlip fun a b => xor (s a b) (t a b) := by
  apply Equiv.ext
  rintro ⟨a, b, c⟩
  simp only [Equiv.Perm.mul_apply, fibreFlip_apply, Ω₁.mk.injEq, true_and]
  cases c <;> cases s a b <;> cases t a b <;> rfl

/-- The flip pattern of a product of shufflings is the pointwise `xor` of the flip patterns. -/
theorem flipBits_mul {σ τ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) (hτ : τ ∈ C₁) :
    flipBits (σ * τ) = fun a b => xor (flipBits σ a b) (flipBits τ a b) := by
  obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
  obtain ⟨t, rfl⟩ := (mem_C₁_iff τ).1 hτ
  simp [fibreFlip_mul]

/-- `Bool` with `xor` as the group `ℤ₂`, written multiplicatively. -/
def enc (b : Bool) : Multiplicative (ZMod 2) := if b then Multiplicative.ofAdd 1 else 1

/-- Inverse of `enc`. -/
def dec (x : Multiplicative (ZMod 2)) : Bool := decide (x ≠ 1)

@[simp] theorem dec_enc (b : Bool) : dec (enc b) = b := by cases b <;> decide

@[simp] theorem enc_dec (x : Multiplicative (ZMod 2)) : enc (dec x) = x := by revert x; decide

theorem enc_xor (a b : Bool) : enc (xor a b) = enc a * enc b := by cases a <;> cases b <;> decide

theorem enc_eq_one_iff (b : Bool) : enc b = 1 ↔ b = false := by cases b <;> decide

/-- The explicit isomorphism `C₁ ≅ ℤ₂⁴`: a shuffling is sent to its flip pattern. -/
def C₁Equiv : C₁ ≃* (Bool × Bool → Multiplicative (ZMod 2)) where
  toFun σ := fun ab => enc (flipBits σ.1 ab.1 ab.2)
  invFun g := ⟨fibreFlip fun a b => dec (g (a, b)), fibreFlip_mem_C₁ _⟩
  left_inv σ := by
    apply Subtype.ext
    conv_rhs => rw [eq_fibreFlip_of_mem σ.2]
    simp
  right_inv g := by
    funext ⟨a, b⟩
    simp
  map_mul' σ τ := by
    funext ⟨a, b⟩
    show enc (flipBits (σ.1 * τ.1) a b) = enc (flipBits σ.1 a b) * enc (flipBits τ.1 a b)
    rw [flipBits_mul σ.2 τ.2, enc_xor]

/-- **`C₁ ≅ ℤ₂⁴`**, one factor `ℤ₂` for each of the four past fibres `(θ, ηp)`. -/
theorem C₁_mulEquiv : Nonempty (C₁ ≃* (Bool × Bool → Multiplicative (ZMod 2))) := ⟨C₁Equiv⟩

theorem card_C₁ : Nat.card C₁ = 16 := by
  rw [Nat.card_congr C₁Equiv.toEquiv]
  simp [Nat.card_eq_fintype_card]

theorem σ₀_mem_C₁ : σ₀ ∈ C₁ := fibreFlip_mem_C₁ _

/-- The coordinate of `C₁ ≅ ℤ₂⁴` belonging to the past fibre `ab = (θ, ηp)`, as a homomorphism. -/
def bitHom (ab : Bool × Bool) : C₁ →* Multiplicative (ZMod 2) :=
  (Pi.evalMonoidHom _ ab).comp C₁Equiv.toMonoidHom

theorem bitHom_apply (ab : Bool × Bool) (σ : C₁) : bitHom ab σ = enc (flipBits σ.1 ab.1 ab.2) :=
  rfl

theorem bitHom_eq_one_iff (ab : Bool × Bool) (σ : C₁) :
    bitHom ab σ = 1 ↔ flipBits σ.1 ab.1 ab.2 = false := by
  rw [bitHom_apply, enc_eq_one_iff]

theorem bitHom_symm (ab : Bool × Bool) (g : Bool × Bool → Multiplicative (ZMod 2)) :
    bitHom ab (C₁Equiv.symm g) = g ab := by
  show C₁Equiv (C₁Equiv.symm g) ab = g ab
  rw [MulEquiv.apply_symm_apply]

/-- A subgroup that is the kernel of a surjective homomorphism onto `N` has index `|N|`. -/
theorem index_eq_card_of_surjective {G N : Type*} [Group G] [Group N] (f : G →* N)
    (hf : Function.Surjective f) (K : Subgroup G) (hK : ∀ g, g ∈ K ↔ f g = 1) :
    K.index = Nat.card N := by
  have hker : K = f.ker := by
    ext g
    rw [hK, MonoidHom.mem_ker]
  rw [hker, Subgroup.index_ker, MonoidHom.range_eq_top.2 hf, Subgroup.card_top]

/-! ## Languages and query families -/

/-- `L₁`: the Boolean algebra generated by the statements `θ = 1`, `p = 1`, `f = 1`. -/
def L₁ : Language Ω₁ := base.language {.θ, .p, .f}

/-- `L₀`: the Boolean algebra generated by the statements `p = 1`, `f = 1`. -/
def L₀ : Language Ω₁ := base.language {.p, .f}

theorem mem_L₁_iff (x : Finset Ω₁) :
    x ∈ L₁ ↔ ∀ ω ω' : Ω₁, ω.θ = ω'.θ → ω.p = ω'.p → ω.f = ω'.f → (ω ∈ x ↔ ω' ∈ x) := by
  rw [L₁, World.mem_language_iff base (Set.toFinite _)]
  constructor
  · intro h ω ω' h1 h2 h3
    refine h ω ω' ?_
    rintro v (rfl | rfl | rfl)
    exacts [h1, h2, h3]
  · intro h ω ω' hv
    exact h ω ω' (hv .θ (by simp)) (hv .p (by simp)) (hv .f (by simp))

theorem mem_L₀_iff (x : Finset Ω₁) :
    x ∈ L₀ ↔ ∀ ω ω' : Ω₁, ω.p = ω'.p → ω.f = ω'.f → (ω ∈ x ↔ ω' ∈ x) := by
  rw [L₀, World.mem_language_iff base (Set.toFinite _)]
  constructor
  · intro h ω ω' h1 h2
    refine h ω ω' ?_
    rintro v (rfl | rfl)
    exacts [h1, h2]
  · intro h ω ω' hv
    exact h ω ω' (hv .p (by simp)) (hv .f (by simp))

theorem L₀_le_L₁ {x : Finset Ω₁} (hx : x ∈ L₀) : x ∈ L₁ := by
  rw [mem_L₀_iff] at hx
  rw [mem_L₁_iff]
  exact fun ω ω' _ hp hf => hx ω ω' hp hf

/-- A statement of `L₁` contains all or none of the worlds with `θ = 1`. -/
theorem L₁_true_iff {x : Finset Ω₁} (hx : x ∈ L₁) (b c b' c' : Bool) :
    (⟨true, b, c⟩ : Ω₁) ∈ x ↔ (⟨true, b', c'⟩ : Ω₁) ∈ x :=
  (mem_L₁_iff x).1 hx _ _ rfl rfl rfl

theorem D₁_mem_L₀ : D₁ ∈ L₀ := by
  rw [mem_L₀_iff]
  intro ω ω' hp _
  rw [mem_D₁, mem_D₁, hp]

theorem D₁_ne_empty : D₁ ≠ ∅ :=
  Finset.ne_empty_of_mem ((mem_D₁ ⟨true, true, true⟩).2 rfl)

/-- The worlds with `θ = 0` are atoms of `L₁`. -/
theorem singleton_mem_L₁ (b c : Bool) : ({⟨false, b, c⟩} : Finset Ω₁) ∈ L₁ := by
  rw [mem_L₁_iff]
  revert b c
  decide

/-- `p = 1 ∧ f = 0` is the single world `(0, 1, 0)`. -/
theorem singleton_010_mem_L₀ : ({⟨false, true, false⟩} : Finset Ω₁) ∈ L₀ := by
  rw [mem_L₀_iff]
  decide

/-- `p = 0 ∧ f = 0` is the single world `(0, 0, 0)`. -/
theorem singleton_000_mem_L₀ : ({⟨false, false, false⟩} : Finset Ω₁) ∈ L₀ := by
  rw [mem_L₀_iff]
  decide

/-! ### The action of fibrewise flips on events -/

theorem mem_fibreFlip_smul (s : Bool → Bool → Bool) (x : Finset Ω₁) (ω : Ω₁) :
    ω ∈ fibreFlip s • x ↔ fibreFlip s ω ∈ x := by
  rw [← Finset.inv_smul_mem_iff, fibreFlip_inv, Equiv.Perm.smul_def]

theorem fibreFlip_smul_singleton (s : Bool → Bool → Bool) (ω : Ω₁) :
    fibreFlip s • ({ω} : Finset Ω₁) = {fibreFlip s ω} := by
  rw [Finset.smul_finset_singleton, Equiv.Perm.smul_def]

/-- A fibrewise flip fixes a singleton event iff it does not flip that world's fibre. -/
theorem fibreFlip_smul_singleton_eq_iff (s : Bool → Bool → Bool) (a b c : Bool) :
    fibreFlip s • ({⟨a, b, c⟩} : Finset Ω₁) = {⟨a, b, c⟩} ↔ s a b = false := by
  rw [fibreFlip_smul_singleton, Finset.singleton_inj, fibreFlip_apply]
  simp only [Ω₁.mk.injEq, true_and]
  cases c <;> cases s a b <;> simp

/-- **Key lemma.**  On a statement `x` of `L₁`, the image under a fibrewise flip depends only on
the flip pattern on the fibres with `θ = 0` that meet `x`. -/
theorem fibreFlip_smul_congr {x : Finset Ω₁} (hx : x ∈ L₁) {s t : Bool → Bool → Bool}
    (h : ∀ b c, (⟨false, b, c⟩ : Ω₁) ∈ x → s false b = t false b) :
    fibreFlip s • x = fibreFlip t • x := by
  ext ⟨a, b, c⟩
  rw [mem_fibreFlip_smul, mem_fibreFlip_smul]
  cases a
  · show (⟨false, b, xor c (s false b)⟩ : Ω₁) ∈ x ↔ (⟨false, b, xor c (t false b)⟩ : Ω₁) ∈ x
    constructor
    · intro hm
      rw [← h b _ hm]
      exact hm
    · intro hm
      rw [h b _ hm]
      exact hm
  · exact L₁_true_iff hx _ _ _ _

/-- Every consequence shuffling maps `L₁` to itself. -/
theorem smul_mem_L₁ {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) {x : Finset Ω₁} (hx : x ∈ L₁) :
    σ • x ∈ L₁ := by
  obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
  rw [mem_L₁_iff]
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2 h3
  rw [mem_fibreFlip_smul, mem_fibreFlip_smul]
  obtain rfl : a = a' := h1
  cases a
  · obtain rfl : b = b' := by simpa [Ω₁.p] using h2
    obtain rfl : c = c' := by simpa [Ω₁.f] using h3
    rfl
  · exact L₁_true_iff hx _ _ _ _

/-! ### Query families of a language: closure under a permutation -/

theorem mem_actionKernel_iff {Ω : Type*} [DecidableEq Ω] (𝔔 : QueryFamily Ω)
    (G : Subgroup (Equiv.Perm Ω)) (σ : G) :
    σ ∈ 𝔔.actionKernel G ↔ ∀ q ∈ 𝔔.queries, (σ : Equiv.Perm Ω) • q = q := Iff.rfl

section Generic

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- If `σ` maps the language to itself and fixes the dataset, it maps queries to queries. -/
theorem smul_mem_ofLanguage {L : Language Ω} {D : Finset Ω} {σ : Equiv.Perm Ω}
    (hL : ∀ x ∈ L, σ • x ∈ L) (hD : σ • D = D) {q : Query Ω}
    (hq : q ∈ (QueryFamily.ofLanguage L D).queries) :
    σ • q ∈ (QueryFamily.ofLanguage L D).queries := by
  obtain ⟨hx, hy, hne, hxD, hyx⟩ := hq
  refine ⟨hL _ hx, hL _ hy, ?_, ?_, ?_⟩
  · show σ • q.1 ≠ ∅
    rw [Ne, Finset.smul_finset_eq_empty]
    exact hne
  · show σ • q.1 ⊆ D
    rw [← hD]
    exact Finset.smul_finset_subset_smul_finset hxD
  · exact Finset.smul_finset_subset_smul_finset hyx

/-- If `σ` and `σ⁻¹` map the language to itself and `σ` fixes the dataset, `σ` maps the query
family onto itself. -/
theorem mem_stabilizer_ofLanguage {L : Language Ω} {D : Finset Ω} {σ : Equiv.Perm Ω}
    (hL : ∀ x ∈ L, σ • x ∈ L) (hL' : ∀ x ∈ L, σ⁻¹ • x ∈ L) (hD : σ • D = D) :
    σ ∈ (QueryFamily.ofLanguage L D).stabilizer := by
  rw [MulAction.mem_stabilizer_set]
  intro q
  constructor
  · intro h
    have hD' : σ⁻¹ • D = D := by rw [inv_smul_eq_iff, hD]
    have h' := smul_mem_ofLanguage hL' hD' h
    rwa [inv_smul_smul] at h'
  · exact smul_mem_ofLanguage hL hD

end Generic

/-- Queries of `L₁` in the context of the dataset `p = 1`. -/
def 𝔔₁ : QueryFamily Ω₁ := QueryFamily.ofLanguage L₁ D₁

/-- Queries of `L₀` in the context of the dataset `p = 1`. -/
def 𝔔₀ : QueryFamily Ω₁ := QueryFamily.ofLanguage L₀ D₁

/-- Queries of `L₁` with no dataset (all contexts). -/
def 𝔔₁all : QueryFamily Ω₁ := QueryFamily.ofLanguage L₁ Finset.univ

/-- Queries of `L₀` with no dataset (all contexts). -/
def 𝔔₀all : QueryFamily Ω₁ := QueryFamily.ofLanguage L₀ Finset.univ

/-! ## Effective action on `L₁` -/

/-- Every consequence shuffling maps the queries of `L₁` in context `p = 1` to such queries. -/
theorem C₁_le_stabilizer_𝔔₁ : C₁ ≤ 𝔔₁.stabilizer := fun _ hσ =>
  mem_stabilizer_ofLanguage (fun _ hx => smul_mem_L₁ hσ hx)
    (fun _ hx => smul_mem_L₁ (inv_mem hσ) hx) (base.smul_eq_of_pastDetermined hσ D₁_pastDetermined)

/-- On the queries of `L₁` in context `p = 1`, the action of a fibrewise flip depends only on
whether it flips the fibre `θ = 0, ηp = 1`. -/
theorem fibreFlip_smul_query_𝔔₁ {s t : Bool → Bool → Bool} (h : s false true = t false true)
    {q : Query Ω₁} (hq : q ∈ 𝔔₁.queries) : fibreFlip s • q = fibreFlip t • q := by
  obtain ⟨hx, hy, -, hxD, hyx⟩ := hq
  have key : ∀ z ∈ L₁, z ⊆ D₁ → fibreFlip s • z = fibreFlip t • z := by
    intro z hz hzD
    apply fibreFlip_smul_congr hz
    intro b c hm
    cases b
    · exact absurd (hzD hm) (not_mem_D₁ rfl rfl)
    · exact h
  exact Prod.ext (key _ hx hxD) (key _ hy (hyx.trans hxD))

/-- The query "is `(0, 1, 0)` the case, given `p = 1`?" of `L₁`. -/
theorem query_010_mem_𝔔₁ : (D₁, ({⟨false, true, false⟩} : Finset Ω₁)) ∈ 𝔔₁.queries :=
  ⟨L₀_le_L₁ D₁_mem_L₀, singleton_mem_L₁ _ _, D₁_ne_empty, subset_rfl,
    Finset.singleton_subset_iff.2 ((mem_D₁ _).2 rfl)⟩

/-- A fibrewise flip acts trivially on the queries of `L₁` in context `p = 1` iff it does not
flip the fibre `θ = 0, ηp = 1`. -/
theorem fibreFlip_fixes_𝔔₁_iff (s : Bool → Bool → Bool) :
    (∀ q ∈ 𝔔₁.queries, fibreFlip s • q = q) ↔ s false true = false := by
  constructor
  · intro h
    exact (fibreFlip_smul_singleton_eq_iff s false true false).1
      (congrArg Prod.snd (h _ query_010_mem_𝔔₁))
  · intro h q hq
    rw [fibreFlip_smul_query_𝔔₁ (t := fun _ _ => false) h hq, fibreFlip_const_false, one_smul]

/-- **Effective group on `L₁` in the context `p = 1` is `{id, σ₀}`:** every consequence shuffling
acts on the queries either trivially or exactly as `σ₀` does … -/
theorem effective_𝔔₁ {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) :
    (∀ q ∈ 𝔔₁.queries, σ • q = q) ∨ (∀ q ∈ 𝔔₁.queries, σ • q = σ₀ • q) := by
  obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
  cases h : s false true
  · exact Or.inl ((fibreFlip_fixes_𝔔₁_iff s).2 h)
  · exact Or.inr fun q hq => fibreFlip_smul_query_𝔔₁ (t := fun θ _ => !θ) h hq

/-- … and `σ₀` does not act trivially. -/
theorem σ₀_moves_𝔔₁ : ∃ q ∈ 𝔔₁.queries, σ₀ • q ≠ q := by
  refine ⟨_, query_010_mem_𝔔₁, fun h => ?_⟩
  exact absurd ((fibreFlip_smul_singleton_eq_iff _ false true false).1 (congrArg Prod.snd h))
    (by decide)

/-- The effective group of `C₁` on the queries of `L₁` in context `p = 1` has order 2. -/
theorem effective_index_𝔔₁ : (𝔔₁.actionKernel C₁).index = 2 := by
  have hsurj : Function.Surjective (bitHom (false, true)) := fun n =>
    ⟨C₁Equiv.symm fun _ => n, bitHom_symm _ _⟩
  rw [index_eq_card_of_surjective (bitHom (false, true)) hsurj]
  · simp [Nat.card_eq_fintype_card]
  · intro σ
    rw [mem_actionKernel_iff, bitHom_eq_one_iff]
    obtain ⟨σ, hσ⟩ := σ
    obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
    rw [flipBits_fibreFlip]
    exact fibreFlip_fixes_𝔔₁_iff s

/-- A fibrewise flip acts trivially on all queries of `L₁` iff it flips neither fibre with
`θ = 0`. -/
theorem fibreFlip_fixes_𝔔₁all_iff (s : Bool → Bool → Bool) :
    (∀ q ∈ 𝔔₁all.queries, fibreFlip s • q = q) ↔ s false false = false ∧ s false true = false := by
  have hq : ∀ b, (Finset.univ, ({⟨false, b, false⟩} : Finset Ω₁)) ∈ 𝔔₁all.queries := fun b =>
    ⟨BooleanSubalgebra.top_mem, singleton_mem_L₁ _ _, Finset.univ_nonempty.ne_empty,
      subset_rfl, Finset.subset_univ _⟩
  constructor
  · intro h
    exact ⟨(fibreFlip_smul_singleton_eq_iff s false false false).1 (congrArg Prod.snd (h _ (hq _))),
      (fibreFlip_smul_singleton_eq_iff s false true false).1 (congrArg Prod.snd (h _ (hq _)))⟩
  · rintro ⟨h0, h1⟩ q ⟨hx, hy, -⟩
    have key : ∀ z ∈ L₁, fibreFlip s • z = z := by
      intro z hz
      rw [fibreFlip_smul_congr hz (t := fun _ _ => false), fibreFlip_const_false, one_smul]
      intro b c _
      cases b
      exacts [h0, h1]
    exact Prod.ext (key _ hx) (key _ hy)

/-- Without the dataset, the effective group on `L₁` is larger: the Klein four-group
`{id, τ₀₀, τ₀₁, σ₀}`, because the fibre `θ = 0, ηp = 0` then also carries nameable statements. -/
theorem effective_𝔔₁all {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) :
    ∃ τ ∈ ({1, τ₀₀, τ₀₁, σ₀} : Set (Equiv.Perm Ω₁)), ∀ x ∈ L₁, σ • x = τ • x := by
  obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
  have key : ∀ t : Bool → Bool → Bool, s false false = t false false →
      s false true = t false true → ∀ x ∈ L₁, fibreFlip s • x = fibreFlip t • x := by
    intro t h0 h1 x hx
    apply fibreFlip_smul_congr hx
    intro b c _
    cases b
    exacts [h0, h1]
  cases h0 : s false false <;> cases h1 : s false true
  · refine ⟨1, by simp, fun x hx => ?_⟩
    rw [key (fun _ _ => false) h0 h1 x hx, fibreFlip_const_false]
  · exact ⟨τ₀₁, by simp, key (fun θ ηp => !θ && ηp) h0 h1⟩
  · exact ⟨τ₀₀, by simp, key (fun θ ηp => !θ && !ηp) h0 h1⟩
  · exact ⟨σ₀, by simp, key (fun θ _ => !θ) h0 h1⟩

theorem effective_index_𝔔₁all : (𝔔₁all.actionKernel C₁).index = 4 := by
  have hsurj : Function.Surjective ((bitHom (false, false)).prod (bitHom (false, true))) := by
    rintro ⟨m, n⟩
    refine ⟨C₁Equiv.symm fun ab => if ab.2 then n else m, ?_⟩
    rw [MonoidHom.prod_apply, bitHom_symm, bitHom_symm]
    rfl
  rw [index_eq_card_of_surjective _ hsurj]
  · simp [Nat.card_eq_fintype_card]
  · intro σ
    rw [mem_actionKernel_iff, MonoidHom.prod_apply, Prod.mk_eq_one, bitHom_eq_one_iff,
      bitHom_eq_one_iff]
    obtain ⟨σ, hσ⟩ := σ
    obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
    rw [flipBits_fibreFlip]
    exact fibreFlip_fixes_𝔔₁all_iff s

/-! ## Effective action on `L₀`: vacuity (deliverable 6) -/

/-- `σ₀` has no action on `L₀`: it maps a query of `L₀` to something that is not a query. -/
theorem σ₀_not_mem_stabilizer_𝔔₀ : σ₀ ∉ 𝔔₀.stabilizer := by
  intro h
  have hq : (D₁, ({⟨false, true, false⟩} : Finset Ω₁)) ∈ 𝔔₀.queries :=
    ⟨D₁_mem_L₀, singleton_010_mem_L₀, D₁_ne_empty, subset_rfl,
      Finset.singleton_subset_iff.2 ((mem_D₁ _).2 rfl)⟩
  have h2 : σ₀ • ({⟨false, true, false⟩} : Finset Ω₁) ∈ L₀ := (QueryFamily.smul_mem h hq).2.1
  rw [σ₀, fibreFlip_smul_singleton, mem_L₀_iff] at h2
  exact absurd (h2 ⟨false, true, true⟩ ⟨true, false, false⟩ rfl rfl) (by decide)

/-- A consequence shuffling that maps a statement of `L₀` below `p = 1` to a statement of `L₀`
fixes it. -/
theorem smul_eq_self_of_L₀ {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) {x : Finset Ω₁} (hx : x ∈ L₀)
    (hxD : x ⊆ D₁) (hσx : σ • x ∈ L₀) : σ • x = x := by
  obtain ⟨s, rfl⟩ := (mem_C₁_iff σ).1 hσ
  have hx₁ : x ∈ L₁ := L₀_le_L₁ hx
  cases h : s false true
  · -- the fibre `θ = 0, ηp = 1` is not flipped: the action on `x` is trivial
    rw [fibreFlip_smul_congr hx₁ (t := fun _ _ => false), fibreFlip_const_false, one_smul]
    intro b c hm
    cases b
    · exact absurd (hxD hm) (not_mem_D₁ rfl rfl)
    · exact h
  · -- the fibre is flipped: nameability forces `x` to contain both or none of its two worlds
    have e1 : (⟨false, true, true⟩ : Ω₁) ∈ x ↔ (⟨true, false, false⟩ : Ω₁) ∈ x :=
      (mem_L₀_iff x).1 hx _ _ rfl rfl
    have e2 : (⟨false, true, false⟩ : Ω₁) ∈ x ↔ (⟨true, false, false⟩ : Ω₁) ∈ x := by
      have e := (mem_L₀_iff _).1 hσx ⟨false, true, true⟩ ⟨true, false, false⟩ rfl rfl
      rw [mem_fibreFlip_smul, mem_fibreFlip_smul] at e
      have a1 : fibreFlip s ⟨false, true, true⟩ = ⟨false, true, false⟩ := by simp [h]
      rw [a1] at e
      exact e.trans (L₁_true_iff hx₁ _ _ _ _)
    have e3 : (⟨false, true, false⟩ : Ω₁) ∈ x ↔ (⟨false, true, true⟩ : Ω₁) ∈ x := e2.trans e1.symm
    ext ⟨a, b, c⟩
    rw [mem_fibreFlip_smul]
    cases a
    · cases b
      · exact iff_of_false (fun hm => not_mem_D₁ rfl rfl (hxD hm))
          (fun hm => not_mem_D₁ rfl rfl (hxD hm))
      · have a2 : fibreFlip s ⟨false, true, c⟩ = ⟨false, true, !c⟩ := by simp [h]
        rw [a2]
        cases c
        · exact e3.symm
        · exact e3
    · exact L₁_true_iff hx₁ _ _ _ _

/-- In the context `p = 1`, whenever a consequence shuffling maps a query of `L₀` to a query of
`L₀`, it maps it to itself: the effective group is trivial. -/
theorem partial_action_trivial_𝔔₀ {σ : Equiv.Perm Ω₁} (hσ : σ ∈ C₁) {q : Query Ω₁}
    (hq : q ∈ 𝔔₀.queries) (hσq : σ • q ∈ 𝔔₀.queries) : σ • q = q := by
  obtain ⟨hx, hy, -, hxD, hyx⟩ := hq
  obtain ⟨hσx, hσy, -⟩ := hσq
  exact Prod.ext (smul_eq_self_of_L₀ hσ hx hxD hσx)
    (smul_eq_self_of_L₀ hσ hy (hyx.trans hxD) hσy)

/-- Hence every predictor on `L₀` (context `p = 1`) is consequence-invariant, … -/
theorem every_predictor_invariant_𝔔₀ (Q : Predictor 𝔔₀) : Q.ConsequenceInvariant C₁ :=
  Predictor.consequenceInvariant_of_trivial
    (fun _ hσ _ hq hσq => partial_action_trivial_𝔔₀ hσ hq hσq) Q

/-- … every objective satisfies Req. 5.4 (a), … -/
theorem every_objective_invariant_𝔔₀ (J : Predictor 𝔔₀ → ℚ) : ObjectiveInvariant C₁ J :=
  objectiveInvariant_of_trivial (fun _ hσ _ hq hσq => partial_action_trivial_𝔔₀ hσ hq hσq) J

/-- … and **every trainer satisfies Req. 5.4 (b)** on `L₀`, in the joint partial-action form … -/
theorem every_trainer_invariant_𝔔₀ {Θ : Type*} (T : Trainer 𝔔₀ Θ) :
    T.JointQueryLawInvariant C₁ :=
  Trainer.jointQueryLawInvariant_of_trivial
    (fun _ hσ _ hq hσq => partial_action_trivial_𝔔₀ hσ hq hσq) T

/-- … and as invariance of the trajectory law. -/
theorem every_trainer_consequenceInvariant_𝔔₀ {Θ : Type*} (T : Trainer 𝔔₀ Θ) :
    T.ConsequenceInvariant C₁ :=
  Trainer.consequenceInvariant_of_trivial
    (fun _ hσ _ hq hσq => partial_action_trivial_𝔔₀ hσ hq hσq) T

/-- So Req. 5.4 holds on `L₀` for every objective and every trainer. -/
theorem every_req54_𝔔₀ {Θ : Type*} (J : Predictor 𝔔₀ → ℚ) (T : Trainer 𝔔₀ Θ) :
    Req54 base J T :=
  ⟨every_objective_invariant_𝔔₀ J, every_trainer_invariant_𝔔₀ T⟩

/-- `τ₀₀` preserves the values of `p` and `f` up to the pairing used by `L₀`: worlds that agree on
`p` and `f` are mapped to worlds that agree on `p` and `f`. -/
theorem τ₀₀_agree : ∀ ω ω' : Ω₁, ω.p = ω'.p → ω.f = ω'.f →
    (τ₀₀ ω).p = (τ₀₀ ω').p ∧ (τ₀₀ ω).f = (τ₀₀ ω').f := by
  decide

/-- `τ₀₀` maps `L₀` to itself. -/
theorem τ₀₀_smul_mem_L₀ {x : Finset Ω₁} (hx : x ∈ L₀) : τ₀₀ • x ∈ L₀ := by
  rw [mem_L₀_iff] at hx ⊢
  intro ω ω' hp hf
  rw [τ₀₀, mem_fibreFlip_smul, mem_fibreFlip_smul]
  exact hx _ _ (τ₀₀_agree ω ω' hp hf).1 (τ₀₀_agree ω ω' hp hf).2

/-- Caveat: the vacuity depends on the context `p = 1`.  Without the dataset, `τ₀₀` acts on `L₀`
and moves a query (it exchanges `p = 0 ∧ f = 0` with `p = 0 ∧ f = 1`). -/
theorem τ₀₀_moves_𝔔₀all : τ₀₀ ∈ C₁ ∧ τ₀₀ ∈ 𝔔₀all.stabilizer ∧ ∃ q ∈ 𝔔₀all.queries, τ₀₀ • q ≠ q := by
  refine ⟨fibreFlip_mem_C₁ _, ?_, ?_⟩
  · exact mem_stabilizer_ofLanguage (fun _ hx => τ₀₀_smul_mem_L₀ hx)
      (fun _ hx => τ₀₀_smul_mem_L₀ hx) Finset.smul_finset_univ
  · refine ⟨(Finset.univ, {⟨false, false, false⟩}), ⟨BooleanSubalgebra.top_mem,
      singleton_000_mem_L₀, Finset.univ_nonempty.ne_empty, subset_rfl, Finset.subset_univ _⟩, ?_⟩
    intro h
    exact absurd ((fibreFlip_smul_singleton_eq_iff _ false false false).1 (congrArg Prod.snd h))
      (by decide)

end Tier0.Toy
