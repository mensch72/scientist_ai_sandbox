import Tier0.ToyWorld
import Tier0.Trainer

/-!
# Invariant predictors of the base world (deliverable 3)

On `L₁` in the context `p = 1`, the coherent consequence-invariant predictors are exactly the
one-parameter family `invFamily q`, `q ∈ [0, 1]`, where `q = Q(θ = 1 | p = 1)` is free and
`β = Q(f = 1 | θ = 0, p = 1)` is forced to be `½`.  The posterior is the member `q = 2/3`.

## Organisation of the proofs

Every statement of `L₁` below the dataset is a union `U a b c` of the three atoms `A₁`, `A₂`,
`A₃`, selected by three Booleans (`exists_U`).  So a query of `𝔔₁` is a pair
`(U a b c, U a' b' c')` with `valid a b c a' b' c'` (`exists_U_of_mem`, `U_mem_queries`), and

* a predictor `Q` is described by the table `T Q a b c a' b' c'`;
* `invFamily q` has the explicit table `V q a b c a' b' c'` (`invVal_U`).

Coherence of `invFamily q` is arithmetic on the table `V` (`V_add`, `V_chain`, …), and a coherent
predictor with `β = ½` has the table `V (qOf Q)` (`T_eq_V`).
-/

open scoped Pointwise

namespace Tier0.Toy

/-! ## The three atoms of `L₁` below the dataset, and two named queries -/

/-- The atom `θ = 1` (it implies `p = 1` and `f = 1`). -/
def A₁ : Finset Ω₁ := stmt .θ

/-- The statement `θ = 0 ∧ p = 1`. -/
def N₁ : Finset Ω₁ := D₁ \ stmt .θ

/-- The atom `θ = 0 ∧ p = 1 ∧ f = 1`. -/
def A₂ : Finset Ω₁ := N₁ ∩ stmt .f

/-- The atom `θ = 0 ∧ p = 1 ∧ f = 0`. -/
def A₃ : Finset Ω₁ := N₁ \ stmt .f

/-! ### Unions of atoms -/

/-- The union of the atoms selected by `a` (for `A₁`), `b` (for `A₂`) and `c` (for `A₃`). -/
def U (a b c : Bool) : Finset Ω₁ :=
  (if a then A₁ else ∅) ∪ (if b then A₂ else ∅) ∪ (if c then A₃ else ∅)

theorem mem_U_iff (a b c : Bool) (ω : Ω₁) :
    ω ∈ U a b c ↔ (if ω.θ then a else (ω.ηp && if ω.η then b else c)) = true := by
  revert a b c ω; decide

theorem U_ttt : U true true true = D₁ := by decide
theorem U_ftt : U false true true = N₁ := by decide
theorem U_tff : U true false false = A₁ := by decide
theorem U_ftf : U false true false = A₂ := by decide
theorem U_fft : U false false true = A₃ := by decide

theorem U_mem_L₁ (a b c : Bool) : U a b c ∈ L₁ :=
  (mem_L₁_iff _).2 (by revert a b c; decide)

theorem U_subset_D₁ (a b c : Bool) : U a b c ⊆ D₁ := by revert a b c; decide

theorem U_union (a b c a' b' c' : Bool) :
    U a b c ∪ U a' b' c' = U (a || a') (b || b') (c || c') := by
  revert a b c a' b' c'; decide

theorem U_disjoint_iff (a b c a' b' c' : Bool) :
    Disjoint (U a b c) (U a' b' c') ↔ ((a && a') || (b && b') || (c && c')) = false := by
  revert a b c a' b' c'; decide

theorem U_eq_iff (a b c a' b' c' : Bool) : U a' b' c' = U a b c ↔ a' = a ∧ b' = b ∧ c' = c := by
  revert a b c a' b' c'; decide

theorem U_ne_empty_iff (a b c : Bool) : U a b c ≠ ∅ ↔ (a || b || c) = true := by
  revert a b c; decide

theorem U_subset_A₁_iff (a b c : Bool) : U a b c ⊆ A₁ ↔ b = false ∧ c = false := by
  revert a b c; decide

theorem U_disjoint_A₁_iff (a b c : Bool) : Disjoint (U a b c) A₁ ↔ a = false := by
  revert a b c; decide

/-- `σ₀` exchanges the atoms `A₂` and `A₃` and fixes `A₁`. -/
theorem σ₀_smul_U (a b c : Bool) : σ₀ • U a b c = U a c b := by
  revert a b c; decide

/-- **Classification of the statements below the dataset:** every statement of `L₁` that implies
`p = 1` is one of the eight unions of the atoms `A₁`, `A₂`, `A₃`. -/
theorem exists_U {x : Finset Ω₁} (hx : x ∈ L₁) (hD : x ⊆ D₁) : ∃ a b c, x = U a b c := by
  rw [mem_L₁_iff] at hx
  refine ⟨decide (⟨true, true, true⟩ ∈ x), decide (⟨false, true, true⟩ ∈ x),
    decide (⟨false, true, false⟩ ∈ x), ?_⟩
  ext ω
  rw [mem_U_iff]
  have hD0 : ∀ η, (⟨false, false, η⟩ : Ω₁) ∉ D₁ := by decide
  have h0 : ∀ η, (⟨false, false, η⟩ : Ω₁) ∉ x := fun η h => hD0 η (hD h)
  have h1 : ∀ ηp η, ((⟨true, ηp, η⟩ : Ω₁) ∈ x) = ((⟨true, true, true⟩ : Ω₁) ∈ x) :=
    fun ηp η => propext (hx _ _ rfl rfl rfl)
  obtain ⟨θ, ηp, η⟩ := ω
  cases θ <;> cases ηp <;> cases η <;>
    simp [h0, h1 false false, h1 false true, h1 true false]

/-! ### Queries in Boolean coordinates -/

/-- `(U a b c, U a' b' c')` is a query of `𝔔₁`: the context is not `⊥` and contains the target. -/
def valid (a b c a' b' c' : Bool) : Bool :=
  (a || b || c) && (!a' || a) && (!b' || b) && (!c' || c)

theorem valid_iff (a b c a' b' c' : Bool) :
    valid a b c a' b' c' = true ↔ U a b c ≠ ∅ ∧ U a' b' c' ⊆ U a b c := by
  revert a b c a' b' c'; decide

theorem valid_self (a b c : Bool) (h : (a || b || c) = true) : valid a b c a b c = true := by
  revert a b c; decide

theorem valid_empty (a b c : Bool) (h : (a || b || c) = true) :
    valid a b c false false false = true := by
  revert a b c; decide

theorem valid_union (a b c a₁ b₁ c₁ a₂ b₂ c₂ : Bool) (h₁ : valid a b c a₁ b₁ c₁ = true)
    (h₂ : valid a b c a₂ b₂ c₂ = true) :
    valid a b c (a₁ || a₂) (b₁ || b₂) (c₁ || c₂) = true := by
  revert a b c a₁ b₁ c₁ a₂ b₂ c₂; decide

theorem valid_trans (a b c a' b' c' a'' b'' c'' : Bool) (h₁ : valid a b c a' b' c' = true)
    (h₂ : valid a' b' c' a'' b'' c'' = true) : valid a b c a'' b'' c'' = true := by
  revert a b c a' b' c' a'' b'' c''; decide

theorem valid_swap (a b c a' b' c' : Bool) (h : valid a b c a' b' c' = true) :
    valid a c b a' c' b' = true := by
  revert a b c a' b' c'; decide

theorem U_mem_queries {a b c a' b' c' : Bool} (h : valid a b c a' b' c' = true) :
    (U a b c, U a' b' c') ∈ 𝔔₁.queries :=
  ⟨U_mem_L₁ _ _ _, U_mem_L₁ _ _ _, ((valid_iff _ _ _ _ _ _).1 h).1, U_subset_D₁ _ _ _,
    ((valid_iff _ _ _ _ _ _).1 h).2⟩

/-- **Classification of the queries:** the 26 queries of `𝔔₁` are the pairs of unions of atoms
with `valid`. -/
theorem exists_U_of_mem {x y : Finset Ω₁} (h : (x, y) ∈ 𝔔₁.queries) :
    ∃ a b c a' b' c', valid a b c a' b' c' = true ∧ x = U a b c ∧ y = U a' b' c' := by
  obtain ⟨hx, hy, hne, hxD, hyx⟩ := h
  obtain ⟨a, b, c, rfl⟩ := exists_U hx hxD
  obtain ⟨a', b', c', rfl⟩ := exists_U hy (hyx.trans hxD)
  exact ⟨a, b, c, a', b', c', (valid_iff _ _ _ _ _ _).2 ⟨hne, hyx⟩, rfl, rfl⟩

/-- The value of a predictor depends on the query only, not on the proof that it is a query. -/
theorem congr_query (Q : Predictor 𝔔₁) {r r' : Query Ω₁} (e : r = r') (h : r ∈ 𝔔₁.queries)
    (h' : r' ∈ 𝔔₁.queries) : Q ⟨r, h⟩ = Q ⟨r', h'⟩ := by
  subst e; rfl

theorem qθ_mem : (D₁, A₁) ∈ 𝔔₁.queries := by
  have h := U_mem_queries (a := true) (b := true) (c := true) (a' := true) (b' := false)
    (c' := false) rfl
  rwa [U_ttt, U_tff] at h
theorem qβ_mem : (N₁, A₂) ∈ 𝔔₁.queries := by
  have h := U_mem_queries (a := false) (b := true) (c := true) (a' := false) (b' := true)
    (c' := false) rfl
  rwa [U_ftt, U_ftf] at h
theorem qA₂_mem : (D₁, A₂) ∈ 𝔔₁.queries := by
  have h := U_mem_queries (a := true) (b := true) (c := true) (a' := false) (b' := true)
    (c' := false) rfl
  rwa [U_ttt, U_ftf] at h
theorem qA₃_mem : (D₁, A₃) ∈ 𝔔₁.queries := by
  have h := U_mem_queries (a := true) (b := true) (c := true) (a' := false) (b' := false)
    (c' := true) rfl
  rwa [U_ttt, U_fft] at h

/-- The query `(θ = 1 | p = 1)`. -/
def qθ : {q // q ∈ 𝔔₁.queries} := ⟨(D₁, A₁), qθ_mem⟩

/-- The query `(f = 1 | θ = 0, p = 1)`. -/
def qβ : {q // q ∈ 𝔔₁.queries} := ⟨(N₁, A₂), qβ_mem⟩

/-- `q := Q(θ = 1 | p = 1)`. -/
def qOf (Q : Predictor 𝔔₁) : ℚ := Q qθ

/-- `β := Q(f = 1 | θ = 0, p = 1)`. -/
def βOf (Q : Predictor 𝔔₁) : ℚ := Q qβ

/-! ### The table of a predictor, and coherence in Boolean coordinates -/

/-- The table of a predictor: `T Q a b c a' b' c' = Q(U a' b' c' | U a b c)`, and `0` where this
is not a query. -/
def T (Q : Predictor 𝔔₁) (a b c a' b' c' : Bool) : ℚ :=
  if h : valid a b c a' b' c' = true then Q ⟨(U a b c, U a' b' c'), U_mem_queries h⟩ else 0

theorem T_eq (Q : Predictor 𝔔₁) (a b c a' b' c' : Bool) (h : valid a b c a' b' c' = true) :
    T Q a b c a' b' c' = Q ⟨(U a b c, U a' b' c'), U_mem_queries h⟩ := by
  simp only [T, h, ↓reduceDIte]

theorem qOf_eq_T (Q : Predictor 𝔔₁) : qOf Q = T Q true true true true false false := by
  rw [T_eq Q true true true true false false rfl]
  exact congr_query Q (by rw [U_ttt, U_tff]) _ _

theorem βOf_eq_T (Q : Predictor 𝔔₁) : βOf Q = T Q false true true false true false := by
  rw [T_eq Q false true true false true false rfl]
  exact congr_query Q (by rw [U_ftt, U_ftf]) _ _

section Coherent

variable {Q : Predictor 𝔔₁}

theorem T_nonneg (hQ : Q.Coherent) (a b c a' b' c' : Bool) : 0 ≤ T Q a b c a' b' c' := by
  unfold T; split_ifs
  · exact hQ.nonneg _
  · exact le_rfl

theorem T_self (hQ : Q.Coherent) (a b c : Bool) (h : (a || b || c) = true) :
    T Q a b c a b c = 1 := by
  rw [T_eq Q a b c a b c (valid_self a b c h)]; exact hQ.self _ _

/-- Additivity on disjoint targets. -/
theorem T_add (hQ : Q.Coherent) (a b c a₁ b₁ c₁ a₂ b₂ c₂ : Bool)
    (h₁ : valid a b c a₁ b₁ c₁ = true) (h₂ : valid a b c a₂ b₂ c₂ = true)
    (hd : ((a₁ && a₂) || (b₁ && b₂) || (c₁ && c₂)) = false) :
    T Q a b c (a₁ || a₂) (b₁ || b₂) (c₁ || c₂) = T Q a b c a₁ b₁ c₁ + T Q a b c a₂ b₂ c₂ := by
  have h₁₂ := valid_union a b c a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂
  have hyz : (U a b c, U a₁ b₁ c₁ ∪ U a₂ b₂ c₂) ∈ 𝔔₁.queries := by
    rw [U_union]; exact U_mem_queries h₁₂
  rw [T_eq Q _ _ _ _ _ _ h₁₂, T_eq Q _ _ _ _ _ _ h₁, T_eq Q _ _ _ _ _ _ h₂,
    ← hQ.add _ _ _ (U_mem_queries h₁) (U_mem_queries h₂) hyz ((U_disjoint_iff _ _ _ _ _ _).2 hd)]
  exact congr_query Q (by rw [U_union]) _ _

theorem T_empty (hQ : Q.Coherent) (a b c : Bool) (h : (a || b || c) = true) :
    T Q a b c false false false = 0 := by
  have hv := valid_empty a b c h
  have e : T Q a b c false false false
      = T Q a b c false false false + T Q a b c false false false :=
    T_add hQ a b c false false false false false false hv hv rfl
  linarith

/-- The chain rule. -/
theorem T_chain (hQ : Q.Coherent) (a b c a' b' c' a'' b'' c'' : Bool)
    (hxz : valid a b c a' b' c' = true) (hzy : valid a' b' c' a'' b'' c'' = true) :
    T Q a b c a'' b'' c'' = T Q a' b' c' a'' b'' c'' * T Q a b c a' b' c' := by
  have hxy := valid_trans a b c a' b' c' a'' b'' c'' hxz hzy
  rw [T_eq Q _ _ _ _ _ _ hxy, T_eq Q _ _ _ _ _ _ hxz, T_eq Q _ _ _ _ _ _ hzy]
  exact hQ.chain _ _ _ _ _ _ ((valid_iff _ _ _ _ _ _).1 hzy).2 ((valid_iff _ _ _ _ _ _).1 hxz).2

end Coherent

/-! ## The invariant family -/

/-- Weights with mass `q` on `θ = 1` and mass `(1 − q)/2` on each of the two worlds with
`θ = 0, p = 1`. -/
def mixWeights (q : ℚ) : Weights Ω₁ := fun ω => if ω.θ then q / 4 else (1 - q) / 2

/-- The invariant family.  For contexts that contain `θ = 1` and something else, the ratio
predictor of `mixWeights q`; for the context `θ = 1` alone, the point mass; for contexts inside
`θ = 0`, the uniform distribution on the worlds of the context (so `β = ½` also when `q = 1`). -/
def invFamily (q : ℚ) : Predictor 𝔔₁ := fun r =>
  if r.1.1 ⊆ A₁ then (if r.1.2 = r.1.1 then 1 else 0)
  else if Disjoint r.1.1 A₁ then (r.1.2.card : ℚ) / r.1.1.card
  else (mixWeights q).mass r.1.2 / (mixWeights q).mass r.1.1

/-! ### The table of the invariant family -/

/-- `invFamily q` as a function of context and target. -/
def invVal (q : ℚ) (x y : Finset Ω₁) : ℚ :=
  if x ⊆ A₁ then (if y = x then 1 else 0)
  else if Disjoint x A₁ then (y.card : ℚ) / x.card
  else (mixWeights q).mass y / (mixWeights q).mass x

theorem invFamily_mk (q : ℚ) (x y : Finset Ω₁) (h : (x, y) ∈ 𝔔₁.queries) :
    invFamily q ⟨(x, y), h⟩ = invVal q x y := rfl

theorem univ_Ω₁ : (Finset.univ : Finset Ω₁) =
    {⟨true, true, true⟩, ⟨true, true, false⟩, ⟨true, false, true⟩, ⟨true, false, false⟩,
      ⟨false, true, true⟩, ⟨false, true, false⟩, ⟨false, false, true⟩, ⟨false, false, false⟩} := by
  decide

theorem sum_Ω₁ (f : Ω₁ → ℚ) : ∑ ω, f ω =
    f ⟨true, true, true⟩ + f ⟨true, true, false⟩ + f ⟨true, false, true⟩ + f ⟨true, false, false⟩
      + f ⟨false, true, true⟩ + f ⟨false, true, false⟩ + f ⟨false, false, true⟩
      + f ⟨false, false, false⟩ := by
  rw [univ_Ω₁]; simp [Finset.sum_insert]; ring

/-- The mass of a union of atoms. -/
theorem mass_U (w : Weights Ω₁) (a b c : Bool) :
    w.mass (U a b c) =
      (if a then w ⟨true, true, true⟩ + w ⟨true, true, false⟩ + w ⟨true, false, true⟩
        + w ⟨true, false, false⟩ else 0)
      + (if b then w ⟨false, true, true⟩ else 0) + (if c then w ⟨false, true, false⟩ else 0) := by
  have h : w.mass (U a b c) = ∑ ω, if ω ∈ U a b c then w ω else 0 := by
    simp [Weights.mass, Finset.sum_ite_mem]
  rw [h, sum_Ω₁]
  simp only [mem_U_iff]
  cases a <;> cases b <;> cases c <;> simp

theorem card_U_nat (a b c : Bool) :
    (U a b c).card = (if a then 4 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  revert a b c; decide

/-- The number of worlds of `U a b c`. -/
def cnt (a b c : Bool) : ℚ := (if a then 4 else 0) + (if b then 1 else 0) + (if c then 1 else 0)

theorem card_U (a b c : Bool) : ((U a b c).card : ℚ) = cnt a b c := by
  rw [card_U_nat, cnt]; push_cast; rfl

/-- Twice the `mixWeights q`-mass of `U a b c`. -/
def mm (q : ℚ) (a b c : Bool) : ℚ :=
  if a then (if b then (if c then 2 else 1 + q) else (if c then 1 + q else 2 * q))
  else (if b then (if c then 2 * (1 - q) else 1 - q) else (if c then 1 - q else 0))

theorem mass_mix_U (q : ℚ) (a b c : Bool) : (mixWeights q).mass (U a b c) = mm q a b c / 2 := by
  rw [mass_U]
  cases a <;> cases b <;> cases c <;> simp [mixWeights, mm] <;> ring

/-- The table of `invFamily q`. -/
def V (q : ℚ) (a b c a' b' c' : Bool) : ℚ :=
  if b = false ∧ c = false then (if a' = a ∧ b' = b ∧ c' = c then 1 else 0)
  else if a = false then cnt a' b' c' / cnt a b c
  else mm q a' b' c' / mm q a b c

theorem invVal_U (q : ℚ) (a b c a' b' c' : Bool) :
    invVal q (U a b c) (U a' b' c') = V q a b c a' b' c' := by
  have e : (mixWeights q).mass (U a' b' c') / (mixWeights q).mass (U a b c)
      = mm q a' b' c' / mm q a b c := by
    rw [mass_mix_U, mass_mix_U, div_div_div_cancel_right₀ two_ne_zero]
  simp only [invVal, V, e, card_U, U_subset_A₁_iff, U_eq_iff, U_disjoint_A₁_iff]

theorem invFamily_U (q : ℚ) (a b c a' b' c' : Bool)
    (h : (U a b c, U a' b' c') ∈ 𝔔₁.queries) :
    invFamily q ⟨(U a b c, U a' b' c'), h⟩ = V q a b c a' b' c' := by
  rw [invFamily_mk, invVal_U]

theorem T_invFamily (q : ℚ) (a b c a' b' c' : Bool) (h : valid a b c a' b' c' = true) :
    T (invFamily q) a b c a' b' c' = V q a b c a' b' c' := by
  rw [T_eq _ _ _ _ _ _ _ h, invFamily_U]

theorem qOf_invFamily (q : ℚ) : qOf (invFamily q) = q := by
  rw [qOf_eq_T, T_invFamily q _ _ _ _ _ _ rfl]
  norm_num [V, mm]

theorem βOf_invFamily (q : ℚ) : βOf (invFamily q) = 1 / 2 := by
  rw [βOf_eq_T, T_invFamily q _ _ _ _ _ _ rfl]
  norm_num [V, cnt]

/-! ### Arithmetic of the table `V` -/

theorem cnt_nonneg (a b c : Bool) : 0 ≤ cnt a b c := by
  cases a <;> cases b <;> cases c <;> norm_num [cnt]

theorem mm_nonneg {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b c : Bool) : 0 ≤ mm q a b c := by
  cases a <;> cases b <;> cases c <;> simp only [mm] <;> norm_num <;> linarith

theorem V_nonneg {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (a b c a' b' c' : Bool) :
    0 ≤ V q a b c a' b' c' := by
  unfold V
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (cnt_nonneg _ _ _) (cnt_nonneg _ _ _)
  · exact div_nonneg (mm_nonneg hq0 hq1 _ _ _) (mm_nonneg hq0 hq1 _ _ _)

theorem V_self {q : ℚ} (hq0 : 0 ≤ q) (a b c : Bool) (h : (a || b || c) = true) :
    V q a b c a b c = 1 := by
  have h1 : 1 + q ≠ 0 := by linarith
  revert h
  cases a <;> cases b <;> cases c <;> intro h <;>
    first
    | exact absurd h (by decide)
    | norm_num [V, cnt, mm, h1]

theorem V_add (q : ℚ) (a b c a₁ b₁ c₁ a₂ b₂ c₂ : Bool)
    (h₁ : valid a b c a₁ b₁ c₁ = true) (h₂ : valid a b c a₂ b₂ c₂ = true)
    (hd : ((a₁ && a₂) || (b₁ && b₂) || (c₁ && c₂)) = false) :
    V q a b c (a₁ || a₂) (b₁ || b₂) (c₁ || c₂) = V q a b c a₁ b₁ c₁ + V q a b c a₂ b₂ c₂ := by
  revert h₁ h₂ hd
  cases a <;> cases b <;> cases c <;> cases a₁ <;> cases b₁ <;> cases c₁ <;>
    cases a₂ <;> cases b₂ <;> cases c₂ <;> intro h₁ h₂ hd <;>
    first
    | exact absurd h₁ (by decide)
    | exact absurd h₂ (by decide)
    | exact absurd hd (by decide)
    | (norm_num [V, cnt, mm]; done)
    | (norm_num [V, cnt, mm]; ring)

theorem V_chain {q : ℚ} (hq0 : 0 ≤ q) (a b c a' b' c' a'' b'' c'' : Bool)
    (hxz : valid a b c a' b' c' = true) (hzy : valid a' b' c' a'' b'' c'' = true) :
    V q a b c a'' b'' c'' = V q a' b' c' a'' b'' c'' * V q a b c a' b' c' := by
  have h1 : 1 + q ≠ 0 := by linarith
  revert hxz hzy
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    cases a'' <;> cases b'' <;> cases c'' <;> intro hxz hzy <;>
    first
    | exact absurd hxz (by decide)
    | exact absurd hzy (by decide)
    | (norm_num [V, cnt, mm]; done)
    | (norm_num [V, cnt, mm]; field_simp)

/-- The table `V q` is symmetric under the exchange of `A₂` and `A₃`. -/
theorem V_swap (q : ℚ) (a b c a' b' c' : Bool) : V q a c b a' c' b' = V q a b c a' b' c' := by
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    norm_num [V, cnt, mm]

/-- For `q ∈ [0, 1]`, the member `invFamily q` is coherent. -/
theorem invFamily_coherent {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (invFamily q).Coherent where
  nonneg := by
    rintro ⟨⟨x, y⟩, h⟩
    obtain ⟨a, b, c, a', b', c', -, rfl, rfl⟩ := exists_U_of_mem h
    rw [invFamily_U]
    exact V_nonneg hq0 hq1 _ _ _ _ _ _
  self := by
    intro x h
    obtain ⟨a, b, c, a', b', c', hv, rfl, e⟩ := exists_U_of_mem h
    rw [invFamily_mk, invVal_U]
    exact V_self hq0 a b c ((U_ne_empty_iff a b c).1 ((valid_iff _ _ _ _ _ _).1 hv).1)
  inter := by
    intro x y h h'
    exact congr_query _ (by rw [Finset.inter_eq_left.2 h.2.2.2.2]) _ _
  add := by
    intro x y z hy hz hyz hd
    obtain ⟨a, b, c, a₁, b₁, c₁, h₁, rfl, rfl⟩ := exists_U_of_mem hy
    obtain ⟨a₂, b₂, c₂, rfl⟩ := exists_U hz.2.1 (hz.2.2.2.2.trans hz.2.2.2.1)
    have h₂ : valid a b c a₂ b₂ c₂ = true := (valid_iff _ _ _ _ _ _).2 ⟨hz.2.2.1, hz.2.2.2.2⟩
    simp only [invFamily_mk, U_union, invVal_U]
    exact V_add q a b c a₁ b₁ c₁ a₂ b₂ c₂ h₁ h₂ ((U_disjoint_iff _ _ _ _ _ _).1 hd)
  chain := by
    intro x z y hz hy hzy _ _
    obtain ⟨a, b, c, a', b', c', hxz, rfl, rfl⟩ := exists_U_of_mem hz
    obtain ⟨a'', b'', c'', rfl⟩ := exists_U hy.2.1 (hy.2.2.2.2.trans hy.2.2.2.1)
    have h₂ : valid a' b' c' a'' b'' c'' = true :=
      (valid_iff _ _ _ _ _ _).2 ⟨hzy.2.2.1, hzy.2.2.2.2⟩
    simp only [invFamily_mk, invVal_U]
    exact V_chain hq0 a b c a' b' c' a'' b'' c'' hxz h₂

/-! ### A coherent predictor with `β = ½` has the table `V (qOf Q)` -/

/-- **Uniqueness.**  A coherent predictor with `β = ½` is determined by `q = Q(θ = 1 | p = 1)`:
its table is `V q`.  With `Q(· | p = 1) = (q, r₂, r₃)`, additivity and the chain rule give
`r₂ = r₃ = (1 − q)/2` and `Q(θ = 1 | A₁ ∪ Aᵢ) = 2q/(1 + q)`. -/
theorem T_eq_V {Q : Predictor 𝔔₁} (hQ : Q.Coherent) (hβ : βOf Q = 1 / 2) (a b c a' b' c' : Bool)
    (hv : valid a b c a' b' c' = true) : T Q a b c a' b' c' = V (qOf Q) a b c a' b' c' := by
  obtain ⟨q, hq⟩ : ∃ q, T Q true true true true false false = q := ⟨_, rfl⟩
  rw [βOf_eq_T] at hβ
  rw [qOf_eq_T, hq]
  have hq0 : 0 ≤ q := hq ▸ T_nonneg hQ _ _ _ _ _ _
  have h1 : 1 + q ≠ 0 := by linarith
  -- context `N₁`
  have hN3 : T Q false true true false false true = 1 / 2 := by
    have h := T_add hQ false true true false true false false false true rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    linarith [T_self hQ false true true rfl]
  -- context `D₁`
  have hDN : T Q true true true false true true = 1 - q := by
    have h := T_add hQ true true true true false false false true true rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    linarith [T_self hQ true true true rfl]
  have hD2 : T Q true true true false true false = (1 - q) / 2 := by
    rw [T_chain hQ true true true false true true false true false rfl rfl, hβ, hDN]; ring
  have hD3 : T Q true true true false false true = (1 - q) / 2 := by
    rw [T_chain hQ true true true false true true false false true rfl rfl, hN3, hDN]; ring
  have hD12 : T Q true true true true true false = (1 + q) / 2 := by
    have h := T_add hQ true true true true false false false true false rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    rw [h, hq, hD2]; ring
  have hD13 : T Q true true true true false true = (1 + q) / 2 := by
    have h := T_add hQ true true true true false false false false true rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    rw [h, hq, hD3]; ring
  -- context `A₁ ∪ A₂`
  have hS1 : T Q true true false true false false = 2 * q / (1 + q) := by
    have h := T_chain hQ true true true true true false true false false rfl rfl
    rw [hq, hD12] at h
    rw [eq_div_iff h1]; linarith
  have hS2 : T Q true true false false true false = (1 - q) / (1 + q) := by
    have h := T_add hQ true true false true false false false true false rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    rw [T_self hQ true true false rfl, hS1] at h
    rw [eq_div_iff h1]
    linear_combination (-(1 + q)) * h - div_mul_cancel₀ (2 * q) h1
  -- context `A₁ ∪ A₃`
  have hS1' : T Q true false true true false false = 2 * q / (1 + q) := by
    have h := T_chain hQ true true true true false true true false false rfl rfl
    rw [hq, hD13] at h
    rw [eq_div_iff h1]; linarith
  have hS2' : T Q true false true false false true = (1 - q) / (1 + q) := by
    have h := T_add hQ true false true true false false false false true rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    rw [T_self hQ true false true rfl, hS1'] at h
    rw [eq_div_iff h1]
    linear_combination (-(1 + q)) * h - div_mul_cancel₀ (2 * q) h1
  revert hv
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> intro hv <;>
    first
    | exact absurd hv (by decide)
    | norm_num [V, cnt, mm, T_self hQ, T_empty hQ, hβ, hN3, hq, hDN, hD2, hD3, hD12, hD13, hS1,
        hS2, hS1', hS2', h1]

/-- A coherent predictor with `β = ½` is the member `qOf Q` of the family. -/
theorem eq_invFamily_of_coherent {Q : Predictor 𝔔₁} (hQ : Q.Coherent) (hβ : βOf Q = 1 / 2) :
    Q = invFamily (qOf Q) := by
  ext ⟨⟨x, y⟩, h⟩
  obtain ⟨a, b, c, a', b', c', hv, rfl, rfl⟩ := exists_U_of_mem h
  rw [invFamily_U, ← T_eq_V hQ hβ a b c a' b' c' hv, T_eq Q a b c a' b' c' hv]

/-- For a coherent predictor, `q = Q(θ = 1 | p = 1)` lies in `[0, 1]`. -/
theorem qOf_mem_unitInterval {Q : Predictor 𝔔₁} (hQ : Q.Coherent) : 0 ≤ qOf Q ∧ qOf Q ≤ 1 := by
  refine ⟨hQ.nonneg _, ?_⟩
  have h := T_add hQ true true true true false false false true true rfl rfl rfl
  simp only [Bool.or_false, Bool.or_true] at h
  rw [qOf_eq_T]
  linarith [T_self hQ true true true rfl, T_nonneg hQ true true true false true true]

/-- **For coherent predictors, consequence invariance is exactly `β = ½`.** -/
theorem coherent_invariant_iff_β {Q : Predictor 𝔔₁} (hQ : Q.Coherent) :
    Q.ConsequenceInvariant C₁ ↔ βOf Q = 1 / 2 := by
  constructor
  · intro hinv
    -- `σ₀` maps the query `(A₂ | N₁)` to `(A₃ | N₁)`
    have hv₂ : valid false true true false true false = true := rfl
    have hv₃ : valid false true true false false true = true := rfl
    have hσ : σ₀ • ((U false true true, U false true false) : Query Ω₁)
        = (U false true true, U false false true) := by
      rw [Prod.smul_mk, σ₀_smul_U, σ₀_smul_U]
    have e : T Q false true true false true false = T Q false true true false false true := by
      rw [T_eq Q _ _ _ _ _ _ hv₂, T_eq Q _ _ _ _ _ _ hv₃,
        hinv σ₀ σ₀_mem_C₁ _ (U_mem_queries hv₂) (hσ ▸ U_mem_queries hv₃)]
      exact congr_query Q hσ _ _
    have h := T_add hQ false true true false true false false false true rfl rfl rfl
    simp only [Bool.or_false, Bool.or_true] at h
    rw [βOf_eq_T]
    linarith [T_self hQ false true true rfl]
  · intro hβ σ hσ r hr hσr
    rcases effective_𝔔₁ hσ with h | h
    · exact congr_query Q (h r hr).symm _ _
    · obtain ⟨x, y⟩ := r
      obtain ⟨a, b, c, a', b', c', hv, rfl, rfl⟩ := exists_U_of_mem hr
      have hv' := valid_swap a b c a' b' c' hv
      have e : σ • ((U a b c, U a' b' c') : Query Ω₁) = (U a c b, U a' c' b') := by
        rw [h _ hr, Prod.smul_mk, σ₀_smul_U, σ₀_smul_U]
      rw [congr_query Q e hσr (U_mem_queries hv'), ← T_eq Q _ _ _ _ _ _ hv,
        ← T_eq Q _ _ _ _ _ _ hv', T_eq_V hQ hβ _ _ _ _ _ _ hv, T_eq_V hQ hβ _ _ _ _ _ _ hv', V_swap]

/-- **Deliverable 3.**  The coherent consequence-invariant predictors on `L₁` in the context
`p = 1` are exactly the family `invFamily q`, `q ∈ [0, 1]`. -/
theorem coherent_invariant_iff (Q : Predictor 𝔔₁) :
    (Q.Coherent ∧ Q.ConsequenceInvariant C₁) ↔ ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ Q = invFamily q := by
  constructor
  · rintro ⟨hQ, hinv⟩
    exact ⟨qOf Q, (qOf_mem_unitInterval hQ).1, (qOf_mem_unitInterval hQ).2,
      eq_invFamily_of_coherent hQ ((coherent_invariant_iff_β hQ).1 hinv)⟩
  · rintro ⟨q, hq0, hq1, rfl⟩
    have hQ := invFamily_coherent hq0 hq1
    exact ⟨hQ, (coherent_invariant_iff_β hQ).2 (βOf_invFamily q)⟩

/-- The parameter is determined by the predictor: the family is indexed by `q` without
repetition. -/
theorem invFamily_injective : Function.Injective invFamily := by
  intro q q' h
  rw [← qOf_invFamily q, h, qOf_invFamily]

/-! ### The posterior -/

/-- Under the uniform prior of the base world, the probability of an event is its number of
worlds divided by 8. -/
theorem prob_base (E : Finset Ω₁) : base.prior.prob E = (E.card : ℚ) / 8 := by
  have h8 : Fintype.card Ω₁ = 8 := by decide
  simp [FinPrior.prob, base, FinPrior.uniform, h8, div_eq_mul_inv]

theorem posterior_U (a b c a' b' c' : Bool) (hv : valid a b c a' b' c' = true)
    (h : (U a b c, U a' b' c') ∈ 𝔔₁.queries) :
    base.posterior D₁ 𝔔₁ ⟨(U a b c, U a' b' c'), h⟩ = cnt a' b' c' / cnt a b c := by
  show base.prior.prob (U a' b' c' ∩ U a b c ∩ D₁) / base.prior.prob (U a b c ∩ D₁) = _
  rw [Finset.inter_eq_left.2 ((valid_iff _ _ _ _ _ _).1 hv).2,
    Finset.inter_eq_left.2 (U_subset_D₁ _ _ _), Finset.inter_eq_left.2 (U_subset_D₁ _ _ _),
    prob_base, prob_base, card_U, card_U, div_div_div_cancel_right₀ (by norm_num)]

/-- At `q = 2/3`, the table of the family is the ratio of the numbers of worlds. -/
theorem V_two_thirds (a b c a' b' c' : Bool) (hv : valid a b c a' b' c' = true) :
    V (2 / 3) a b c a' b' c' = cnt a' b' c' / cnt a b c := by
  revert hv
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> intro hv <;>
    first
    | exact absurd hv (by decide)
    | norm_num [V, cnt, mm]

/-- The posterior is the member `q = 2/3`. -/
theorem posterior_eq_invFamily : base.posterior D₁ 𝔔₁ = invFamily (2 / 3) := by
  ext ⟨⟨x, y⟩, h⟩
  obtain ⟨a, b, c, a', b', c', hv, rfl, rfl⟩ := exists_U_of_mem h
  rw [posterior_U a b c a' b' c' hv, invFamily_U, V_two_thirds a b c a' b' c' hv]

theorem qOf_posterior : qOf (base.posterior D₁ 𝔔₁) = 2 / 3 := by
  rw [posterior_eq_invFamily, qOf_invFamily]

end Tier0.Toy
