import Tier0.SiblingBound

/-!
# A world with `m` independent future bits: the bound `2⁻ᵐ`

The sibling-counting bound gives `1/N` for `N` disjoint siblings.  In the base world `N = 2`; in
the two-theory world two independent symmetries give `N = 4`.  This file makes the exponential
scaling a theorem for every `m`.

The world has `m` independent uniform future bits and nothing else; `Ω = Fin (2^m)`, bit `i` of
a world is bit `i` of its number.  For each mask `s`, flipping the bits selected by `s` is a
consequence shuffling.  The event "the trained predictor leans towards `1` on every bit" has
`2^m` pairwise disjoint siblings — one for each pattern of leanings — so:

* `bits_bound` — for every training process that satisfies Req. 5.4 (b) for the flips and
  produces coherent predictors, that event has probability at most `2⁻ᵐ` at every step;
* `sgdTrainerBits_bound` — minibatch SGD is such a process, for every `m`.

This is the paper's sparsity intuition (a harm that needs `m` coordinated deviations is
exponentially unlikely) obtained from invariance alone, in the case where each deviation has an
independent mirror image.
-/

open scoped Pointwise

namespace Tier0.Bits

variable (m : ℕ)

/-- Sample space: the numbers below `2^m`, read as `m` bits. -/
abbrev Ωb (m : ℕ) := Fin (2 ^ m)

instance : Nonempty (Ωb m) := ⟨⟨0, Nat.two_pow_pos m⟩⟩

/-- The world with `m` independent uniform future bits.  Nothing is past. -/
def bitsWorld : World (Ωb m) (Fin m) where
  prior := FinPrior.uniform (Ωb m)
  val i ω := ω.val.testBit i
  past := ∅
  model := ∅

theorem mem_shufflings (σ : Equiv.Perm (Ωb m)) : σ ∈ (bitsWorld m).shufflings :=
  ⟨((bitsWorld m).preservesPrior_iff_mass σ).mpr fun _ => rfl,
    fun _ v hv => absurd hv (Set.notMem_empty v)⟩

theorem univ_pastDetermined : (bitsWorld m).PastDetermined Finset.univ := fun _ _ _ => by simp

/-- All events, with no dataset. -/
def 𝔔b : QueryFamily (Ωb m) := QueryFamily.ofLanguage ⊤ Finset.univ

/-- The event "bit `i` has value `b`". -/
def side (i : Fin m) (b : Bool) : Finset (Ωb m) :=
  Finset.univ.filter fun ω => ω.val.testBit i = b

theorem mem_side {i : Fin m} {b : Bool} {ω : Ωb m} : ω ∈ side m i b ↔ ω.val.testBit i = b := by
  simp [side]

theorem q_mem (y : Finset (Ωb m)) : (Finset.univ, y) ∈ (𝔔b m).queries :=
  ⟨BooleanSubalgebra.mem_top, BooleanSubalgebra.mem_top, Finset.univ_nonempty.ne_empty,
    Finset.Subset.refl _, Finset.subset_univ _⟩

/-- The query "bit `i` has value `b`". -/
def qBit (i : Fin m) (b : Bool) : {q // q ∈ (𝔔b m).queries} :=
  ⟨(Finset.univ, side m i b), q_mem m _⟩

/-! ## The flips -/

/-- Flip the bits selected by the mask `s`. -/
def flip (s : Ωb m) : Equiv.Perm (Ωb m) where
  toFun ω := ⟨ω.val ^^^ s.val, Nat.xor_lt_two_pow ω.2 s.2⟩
  invFun ω := ⟨ω.val ^^^ s.val, Nat.xor_lt_two_pow ω.2 s.2⟩
  left_inv ω := Fin.ext (by simp)
  right_inv ω := Fin.ext (by simp)

theorem flip_inv (s : Ωb m) : (flip m s)⁻¹ = flip m s := rfl

/-- A flip moves the event "bit `i` is `b`" to "bit `i` is `b` xor the mask bit". -/
theorem flip_smul_side (s : Ωb m) (i : Fin m) (b : Bool) :
    flip m s • side m i b = side m i (xor b (s.val.testBit i)) := by
  ext ω
  rw [← Finset.inv_smul_mem_iff, flip_inv, Equiv.Perm.smul_def, mem_side, mem_side]
  show (ω.val ^^^ s.val).testBit i = b ↔ _
  rw [Nat.testBit_xor]
  cases ω.val.testBit i <;> cases s.val.testBit i <;> cases b <;> simp

theorem flip_smul_qBit (s : Ωb m) (i : Fin m) (b : Bool) :
    flip m s • (qBit m i b).1 = (qBit m i (xor b (s.val.testBit i))).1 :=
  Prod.ext Finset.smul_finset_univ (flip_smul_side m s i b)

/-- Two different masks differ in one of the `m` bits. -/
theorem exists_testBit_ne {s s' : Ωb m} (h : s ≠ s') :
    ∃ i : Fin m, s.val.testBit i ≠ s'.val.testBit i := by
  by_contra hex
  have hne : ∀ i : Fin m, s.val.testBit i = s'.val.testBit i := fun i =>
    by_contra fun hi => hex ⟨i, hi⟩
  apply h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < m
  · exact hne ⟨j, hj⟩
  · have hle : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hj)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le s.2 hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le s'.2 hle)]

/-! ## Coherence -/

/-- For a coherent predictor the answers to "bit `i` is 1" and "bit `i` is 0" add up to one. -/
theorem bit_add {Q : Predictor (𝔔b m)} (hQ : Q.Coherent) (i : Fin m) :
    Q (qBit m i true) + Q (qBit m i false) = 1 := by
  have hu : side m i true ∪ side m i false = Finset.univ := by
    ext ω
    simp only [Finset.mem_union, mem_side, Finset.mem_univ, iff_true]
    cases ω.val.testBit i <;> simp
  have hd : Disjoint (side m i true) (side m i false) := by
    rw [Finset.disjoint_left]
    intro ω h1 h2
    rw [mem_side] at h1 h2
    rw [h1] at h2
    exact absurd h2 (by simp)
  have hU : (Finset.univ, side m i true ∪ side m i false) ∈ (𝔔b m).queries := q_mem m _
  have h1 := hQ.add Finset.univ _ _ (qBit m i true).2 (qBit m i false).2 hU hd
  have h2 : Q ⟨(Finset.univ, side m i true ∪ side m i false), hU⟩ =
      Q ⟨(Finset.univ, Finset.univ), q_mem m _⟩ :=
    congrArg Q (Subtype.ext (by
      show (Finset.univ, side m i true ∪ side m i false) = (Finset.univ, Finset.univ)
      rw [hu]))
  rw [h2, hQ.self Finset.univ (q_mem m _)] at h1
  exact h1.symm

/-! ## The bound -/

/-- The sibling queries for a mask `s`: for each bit, "bit `i` is `1`" if the mask bit is `0`,
"bit `i` is `0`" if the mask bit is `1`. -/
def sibQueries (s : Ωb m) : List {q // q ∈ (𝔔b m).queries} :=
  (List.finRange m).map fun i => qBit m i (xor true (s.val.testBit i))

/-- "All answers exceed `½`." -/
def allHigh : Set (List ℚ) := {l | ∀ a ∈ l, 1 / 2 < a}

theorem mem_allHigh_sib (Q : Predictor (𝔔b m)) (s : Ωb m) :
    ((sibQueries m s).map fun q => Q q) ∈ allHigh ↔
      ∀ i : Fin m, 1 / 2 < Q (qBit m i (xor true (s.val.testBit i))) := by
  simp [allHigh, sibQueries]

/-- **The bound `2⁻ᵐ`.**  Let `T` be any training process on the `m`-bit world that satisfies
Req. 5.4 (b) for a group containing all flips and whose predictors are coherent.  Then at every
step the probability that the trained predictor leans towards `1` on *every* bit is at most
`2⁻ᵐ`. -/
theorem bits_bound {Θ : Type*} (T : Trainer (𝔔b m) Θ) (hT : T.IsStochastic)
    {G : Subgroup (Equiv.Perm (Ωb m))} (hG : ∀ s, flip m s ∈ G)
    (h : T.JointQueryLawInvariant G) (t : ℕ)
    (hcoh : ∀ p ∈ (T.law t).outcomes, p.2.Coherent) :
    (2 : ℚ) ^ m * T.probAt t {Q | ∀ i : Fin m, 1 / 2 < Q (qBit m i true)} ≤ 1 := by
  have h0 : ∀ i : Fin m, xor true ((0 : Ωb m).val.testBit i) = true := fun i => by simp
  have hqs : sibQueries m 0 = (List.finRange m).map fun i => qBit m i true := by
    unfold sibQueries
    exact List.map_congr_left fun i _ => by rw [h0]
  have hsib : ∀ qs' ∈ (List.finRange (2 ^ m)).map (sibQueries m), ∃ σ ∈ G,
      qs'.map Subtype.val = (sibQueries m 0).map fun q => σ • q.1 := by
    intro qs' hqs'
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hqs'
    refine ⟨flip m s, hG s, ?_⟩
    simp only [sibQueries, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp, h0]
    exact (flip_smul_qBit m s i true).symm
  have hdisj : ((List.finRange (2 ^ m)).map (sibQueries m)).Pairwise fun a b =>
      ∀ Q : Predictor (𝔔b m), Q.Coherent →
        ¬ ((a.map fun q => Q q) ∈ allHigh ∧ (b.map fun q => Q q) ∈ allHigh) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange (2 ^ m)).imp fun {s s'} hne Q hQ hboth => ?_
    obtain ⟨i, hi⟩ := exists_testBit_ne m hne
    have h1 := (mem_allHigh_sib m Q s).mp hboth.1 i
    have h2 := (mem_allHigh_sib m Q s').mp hboth.2 i
    have hadd := bit_add m hQ i
    cases hs : s.val.testBit i <;> cases hs' : s'.val.testBit i <;>
      simp only [hs, hs', Bool.xor_false, Bool.xor_true, Bool.not_true, ne_eq,
        not_true_eq_false] at h1 h2 hi <;> linarith
  have hb := T.sibling_bound hT h t Predictor.Coherent hcoh (sibQueries m 0) allHigh
    ((List.finRange (2 ^ m)).map (sibQueries m)) hsib hdisj
  have hset : {Q : Predictor (𝔔b m) | ((sibQueries m 0).map fun q => Q q) ∈ allHigh} =
      {Q | ∀ i : Fin m, 1 / 2 < Q (qBit m i true)} := by
    ext Q
    rw [Set.mem_ofPred_eq, mem_allHigh_sib]
    simp only [h0, Set.mem_ofPred_eq]
  rw [hset] at hb
  simpa using hb

/-! ## Minibatch SGD on `m` bits -/

/-- Minibatch SGD on the `m`-bit world. -/
def sgdTrainerBits (κ : ℚ) (batch : ℕ) : Trainer (𝔔b m) (Weights (Ωb m)) :=
  sgdTrainer (𝔔b m) Finset.univ κ (priorSampler (bitsWorld m) (List.finRange (2 ^ m))) batch
    (FinDist.pure (Weights.uniformOn Finset.univ))

/-- **For every `m`:** under minibatch SGD, at every step, the probability that the trained
predictor leans towards `1` on all `m` future bits is at most `2⁻ᵐ`. -/
theorem sgdTrainerBits_bound {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (batch t : ℕ) :
    (2 : ℚ) ^ m * (sgdTrainerBits m κ batch).probAt t
      {Q | ∀ i : Fin m, 1 / 2 < Q (qBit m i true)} ≤ 1 :=
  bits_bound m _
    (sgdTrainer_isStochastic _ _ _
      (priorSampler_isProb (bitsWorld m) (List.nodup_finRange _) List.mem_finRange) batch
      (FinDist.isProb_pure _))
    (fun s => mem_shufflings m (flip m s))
    (sgdTrainer_prior_jointQueryLawInvariant (bitsWorld m) (univ_pastDetermined m) (𝔔b m) κ
      (List.nodup_finRange _) List.mem_finRange batch _
      (uniformOn_init_invariant (bitsWorld m) (univ_pastDetermined m))) t
    (sgdTrainer_coherent (𝔔b m) (fun _ _ => Finset.subset_univ _) hκ _ batch
      (fun p hp => by
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]; exact uniformOn_posOn Finset.univ) t)

end Tier0.Bits
