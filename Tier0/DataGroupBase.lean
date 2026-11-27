import Tier0.Ratio
import Tier0.BaseTrainer

/-!
# Fixing only the data adds nothing in the base world

In the base world with the language `L₁ = ⟨θ, p, f⟩` and the data "flagged", the data
shufflings of `Tier0/DataGroup.lean` form a much larger group than `𝒞` (every permutation of
the six worlds consistent with the data is one).  On the questions that can be asked they
nevertheless act only as the identity or as the mirror map `σ₀`.

The argument: the statements of `L₁` inside the data are the unions of three blocks, of sizes
four ("defect"), one and one (`blockSet`, `eq_blockSet`).  A relabelling preserves sizes, so it
can at most exchange the two blocks of size one.

* `Trainer.JointQueryLawInvariant.of_agree` — generic: if every `σ ∈ G` agrees, on the queries it
  maps to queries, with some `τ ∈ H`, then invariance under `H` gives invariance under `G`.
* `data_effective_𝔔₁` — every permutation that maps the dataset to itself acts on the queries of
  `𝔔₁` as `1` or as `σ₀`.
* `jointQueryLawInvariant_data_of_C₁` — hence, on `𝔔₁`, Req. 5.4 (b) for `𝒞` already gives it for
  all data shufflings.
-/

open scoped Pointwise

namespace Tier0

section Generic

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ : Type*} (T : Trainer 𝔔 Θ)

/-- If every `σ ∈ G` agrees, on the queries it maps to queries, with some `τ ∈ H`, then
Req. 5.4 (b) for `H` implies Req. 5.4 (b) for `G`. -/
theorem Trainer.JointQueryLawInvariant.of_agree {G H : Subgroup (Equiv.Perm Ω)}
    (hT : T.JointQueryLawInvariant H)
    (h : ∀ σ ∈ G, ∃ τ ∈ H, ∀ q ∈ 𝔔.queries, σ • q ∈ 𝔔.queries → σ • q = τ • q) :
    T.JointQueryLawInvariant G := by
  intro σ hσ qs qs' hqs n a
  obtain ⟨τ, hτ, hag⟩ := h σ hσ
  refine hT τ hτ qs qs' ?_ n a
  rw [hqs]
  refine List.map_congr_left fun q hq => hag q.1 q.2 ?_
  have hm : σ • q.1 ∈ qs'.map Subtype.val := by
    rw [hqs]
    exact List.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨q', _, hq'⟩ := List.mem_map.mp hm
  rw [← hq']
  exact q'.2

end Generic

namespace Toy

/-- A world with a defect (and hence a flag and a failure). -/
def r₁ : Ω₁ := ⟨true, false, false⟩

/-- The union of the chosen blocks: "defect" (`a`), "no defect, fails" (`b`), "no defect, does
not fail" (`c`), all inside the data. -/
def blockSet (a b c : Bool) : Finset Ω₁ :=
  Finset.univ.filter fun ω => ω.p = true ∧ (bif ω.θ then a else bif ω.η then b else c) = true

theorem mem_blockSet {a b c : Bool} {ω : Ω₁} :
    ω ∈ blockSet a b c ↔ ω.p = true ∧ (bif ω.θ then a else bif ω.η then b else c) = true := by
  simp [blockSet]

/-- Every statement of `L₁` inside the data is a union of blocks. -/
theorem eq_blockSet {z : Finset Ω₁} (hz : z ∈ L₁) (hD : z ⊆ D₁) :
    z = blockSet (decide (r₁ ∈ z)) (decide (a₂ ∈ z)) (decide (a₃ ∈ z)) := by
  have h := (mem_L₁_iff z).mp hz
  ext ω
  rw [mem_blockSet]
  rcases ω with ⟨θ, ηp, η⟩
  cases θ
  · cases ηp
    · have hn : (⟨false, false, η⟩ : Ω₁) ∉ z := fun hc => by
        have := hD hc
        rw [mem_D₁] at this
        simp [Ω₁.p] at this
      simp [hn, Ω₁.p]
    · cases η <;> simp [a₂, a₃, Ω₁.p] <;> exact decide_eq_true_iff.symm
  · have := h ⟨true, ηp, η⟩ r₁ rfl rfl rfl
    simp only [Ω₁.p, Bool.true_or, true_and, Bool.cond_true]
    exact this.trans decide_eq_true_iff.symm

theorem card_blockSet (a b c : Bool) :
    (blockSet a b c).card = (bif a then 4 else 0) + (bif b then 1 else 0) + (bif c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

theorem σ₀_smul_blockSet (a b c : Bool) : σ₀ • blockSet a b c = blockSet a c b := by
  cases a <;> cases b <;> cases c <;> decide

theorem blockSet_inter (a b c d e f : Bool) :
    blockSet a b c ∩ blockSet d e f = blockSet (a && d) (b && e) (c && f) := by
  ext ω
  simp only [Finset.mem_inter, mem_blockSet]
  rcases ω with ⟨θ, ηp, η⟩
  cases θ <;> cases η <;> simp <;> tauto

/-- Equal sizes: the same "defect" block, and the same number of single blocks. -/
theorem blockSet_card_eq {a b c a' b' c' : Bool}
    (h : (blockSet a' b' c').card = (blockSet a b c).card) :
    a' = a ∧ ((b' = b ∧ c' = c) ∨ (b' = c ∧ c' = b)) := by
  rw [card_blockSet, card_blockSet] at h
  revert h
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> decide

variable {σ : Equiv.Perm Ω₁}

/-- A statement of `L₁` inside the data, whose image is again a statement of `L₁`. -/
def Admissible (σ : Equiv.Perm Ω₁) (z : Finset Ω₁) : Prop := z ∈ L₁ ∧ z ⊆ D₁ ∧ σ • z ∈ L₁

/-- A relabelling that maps the dataset to itself maps each admissible statement to itself or to
its mirror image. -/
theorem smul_admissible (hσ : σ • D₁ = D₁) {z : Finset Ω₁} (hz : Admissible σ z) :
    σ • z = z ∨ σ • z = σ₀ • z := by
  obtain ⟨hL, hD, hL'⟩ := hz
  have hD' : σ • z ⊆ D₁ := hσ ▸ Finset.smul_finset_subset_smul_finset hD
  obtain ⟨a, b, c, e⟩ : ∃ a b c, z = blockSet a b c := ⟨_, _, _, eq_blockSet hL hD⟩
  obtain ⟨a', b', c', e'⟩ : ∃ a' b' c', σ • z = blockSet a' b' c' :=
    ⟨_, _, _, eq_blockSet hL' hD'⟩
  have hc : (blockSet a' b' c').card = (blockSet a b c).card := by
    rw [← e', ← e]
    exact Finset.card_smul_finset σ z
  subst e
  rw [e', σ₀_smul_blockSet]
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := blockSet_card_eq hc
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- It cannot fix one admissible statement that the mirror map moves and mirror another. -/
theorem smul_consistent {z₀ z : Finset Ω₁} (h₀ : Admissible σ z₀)
    (h : Admissible σ z) (m₀ : σ • z₀ = σ₀ • z₀) (n₀ : σ • z₀ ≠ z₀) (f₁ : σ • z = z) :
    z = σ₀ • z := by
  have e₀ := eq_blockSet h₀.1 h₀.2.1
  have e := eq_blockSet h.1 h.2.1
  have hc : (σ • (z₀ ∩ z)).card = (z₀ ∩ z).card := Finset.card_smul_finset σ _
  rw [Finset.smul_finset_inter, m₀, f₁] at hc
  generalize decide (r₁ ∈ z₀) = a at e₀
  generalize decide (a₂ ∈ z₀) = b at e₀
  generalize decide (a₃ ∈ z₀) = c at e₀
  generalize decide (r₁ ∈ z) = d at e
  generalize decide (a₂ ∈ z) = e' at e
  generalize decide (a₃ ∈ z) = f at e
  subst e₀ e
  rw [σ₀_smul_blockSet] at m₀ hc ⊢
  rw [blockSet_inter, blockSet_inter, card_blockSet, card_blockSet] at hc
  have hne : blockSet a c b ≠ blockSet a b c := fun hh => n₀ (m₀.trans hh)
  revert hc hne
  cases a <;> cases b <;> cases c <;> cases d <;> cases e' <;> cases f <;> decide

/-- **On the questions of `𝔔₁`, every relabelling that maps the dataset to itself acts as the
identity or as the mirror map.** -/
theorem data_effective_𝔔₁ (hσ : σ • D₁ = D₁) :
    ∃ τ ∈ ({1, σ₀} : Set (Equiv.Perm Ω₁)), ∀ q ∈ 𝔔₁.queries, σ • q ∈ 𝔔₁.queries →
      σ • q = τ • q := by
  have hadm : ∀ q ∈ 𝔔₁.queries, σ • q ∈ 𝔔₁.queries → Admissible σ q.1 ∧ Admissible σ q.2 :=
    fun q hq hσq => ⟨⟨hq.1, hq.2.2.2.1, hσq.1⟩, ⟨hq.2.1, hq.2.2.2.2.trans hq.2.2.2.1, hσq.2.1⟩⟩
  by_cases hall : ∀ z, Admissible σ z → σ • z = z
  · refine ⟨1, by simp, fun q hq hσq => ?_⟩
    obtain ⟨h1, h2⟩ := hadm q hq hσq
    rw [one_smul]
    exact Prod.ext (hall _ h1) (hall _ h2)
  · obtain ⟨z₀, hz₀, hne⟩ : ∃ z₀, Admissible σ z₀ ∧ σ • z₀ ≠ z₀ := by
      by_contra hcon
      exact hall fun z hz => by_contra fun hz' => hcon ⟨z, hz, hz'⟩
    have hm₀ : σ • z₀ = σ₀ • z₀ := (smul_admissible hσ hz₀).resolve_left hne
    have key : ∀ z, Admissible σ z → σ • z = σ₀ • z := fun z hz => by
      rcases smul_admissible hσ hz with h | h
      · rw [h]
        exact smul_consistent hz₀ hz hm₀ hne h
      · exact h
    refine ⟨σ₀, by simp, fun q hq hσq => ?_⟩
    obtain ⟨h1, h2⟩ := hadm q hq hσq
    exact Prod.ext (key _ h1) (key _ h2)

/-- **In the base world the data-only requirement adds nothing**: on `𝔔₁`, Req. 5.4 (b) for the
group `𝒞` of Def. 5.1 implies it for all data shufflings. -/
theorem jointQueryLawInvariant_data_of_C₁ {Θ : Type*} (T : Trainer 𝔔₁ Θ)
    (hT : T.JointQueryLawInvariant C₁) :
    T.JointQueryLawInvariant (base.dataShufflings [D₁]) := by
  refine Trainer.JointQueryLawInvariant.of_agree T hT fun σ hσ => ?_
  obtain ⟨τ, hτ, hag⟩ := data_effective_𝔔₁ (hσ.2 D₁ (by simp))
  refine ⟨τ, ?_, hag⟩
  rcases hτ with rfl | rfl
  · exact C₁.one_mem
  · exact σ₀_mem_C₁

end Toy

end Tier0
