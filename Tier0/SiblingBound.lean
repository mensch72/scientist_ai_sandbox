import Tier0.Scalable

/-!
# From invariance to a safety number: the sibling-counting bound

Consequence invariance constrains the *direction* of a training process, not the size of its
errors: a process may put half its mass on predictors that badly underestimate an outcome and
half on predictors that badly overestimate it.  What invariance does give is a bound by
counting.

* `Trainer.sibling_bound` — let `E` be an event about the trained predictor that is defined by
  its answers to finitely many queries (for instance "the predictor underestimates harm on
  these queries").  If `N` images of those queries under shufflings in `G` define pairwise
  disjoint events, then under Req. 5.4 (b) the probability of `E` at any step is at most `1/N`.
  This uses the partial action only.
* `Trainer.orbit_bound` — the same for an arbitrary set of predictors and shufflings that map
  the query family to itself.
* `sgdTrainer₁_β_bound` — base world, `N = 2`: `P(β_t > ½) ≤ ½`.
* `sgdTrainer₂_joint_bound` — two-theory world, `N = 4`: the probability that the trained
  predictor leans towards `T₁` *and* towards failure is at most `¼`.  Two independent
  symmetries multiply.

The bound needs no assumption about loss bands or enrichment.  It is void when the event has no
siblings: when it is itself symmetric, or when its images cannot be named in the query
language.
-/

open scoped Pointwise

namespace Tier0

open FinDist

variable {Ω : Type*} [DecidableEq Ω] {𝔔 : QueryFamily Ω} {Θ : Type*}

namespace Trainer

variable (T : Trainer 𝔔 Θ)

open Classical in
/-- `ν_t(𝒜)`: the probability that the predictor at step `t` lies in the set `𝒜`. -/
noncomputable def probAt (t : ℕ) (𝒜 : Set (Predictor 𝔔)) : ℚ :=
  (T.law t).probB fun Q => decide (Q ∈ 𝒜)

theorem IsStochastic.paramLaw_isProb {T : Trainer 𝔔 Θ} (hT : T.IsStochastic) (t : ℕ) :
    (T.paramLaw t).IsProb := by
  induction t with
  | zero => exact hT.init
  | succ t ih => exact ih.bind fun p _ => hT.step p.2

theorem IsStochastic.law_isProb {T : Trainer 𝔔 Θ} (hT : T.IsStochastic) (t : ℕ) :
    (T.law t).IsProb := (hT.paramLaw_isProb t).map _

/-- Under the joint partial-action form of Req. 5.4 (b), the answers to a list of queries and
the answers to its `σ`-image have the same joint law at every step. -/
theorem JointQueryLawInvariant.answers_eqv {T : Trainer 𝔔 Θ} {G : Subgroup (Equiv.Perm Ω)}
    (h : T.JointQueryLawInvariant G) {σ : Equiv.Perm Ω} (hσ : σ ∈ G)
    (qs qs' : List {q // q ∈ 𝔔.queries})
    (hqs : qs'.map Subtype.val = qs.map fun q => σ • q.1) (t : ℕ) :
    Eqv ((T.law t).map fun Q => qs'.map fun q => Q q)
      ((T.law t).map fun Q => qs.map fun q => Q q) := by
  have h0 := (T.jointQueryLawInvariant_iff_eqv.mp h σ hσ qs qs' hqs t).map List.head?
  have e : ∀ F : Predictor 𝔔 → List ℚ, ((T.trajLaw t).map (List.map F)).map List.head? =
      ((T.trajLaw t).map List.head?).map (Option.map F) := by
    intro F
    simp only [FinDist.map_map]
    congr 1; funext l; simp [List.head?_map]
  have e' : ∀ F : Predictor 𝔔 → List ℚ, ((T.law t).map some).map (Option.map F) =
      ((T.law t).map F).map some := by
    intro F
    rw [FinDist.map_map, FinDist.map_map]; rfl
  rw [e, e] at h0
  have h1 := (((T.trajLaw_head t).map (Option.map _)).symm.trans h0).trans
    ((T.trajLaw_head t).map (Option.map _))
  rw [e', e'] at h1
  exact eqv_of_map_injective (Option.some_injective _) h1

/-- **Sibling-counting bound (partial action).**  Let `E = {Q | answers of Q to qs lie in B}`.
Suppose `sib` is a list of images of `qs` under shufflings in `G`, and the corresponding events
are pairwise disjoint among the predictors that training can produce (`P`).  Then
`N · ν_t(E) ≤ 1`, where `N` is the number of siblings. -/
theorem sibling_bound (hT : T.IsStochastic) {G : Subgroup (Equiv.Perm Ω)}
    (h : T.JointQueryLawInvariant G) (t : ℕ) (P : Predictor 𝔔 → Prop)
    (hP : ∀ p ∈ (T.law t).outcomes, P p.2) (qs : List {q // q ∈ 𝔔.queries}) (B : Set (List ℚ))
    (sib : List (List {q // q ∈ 𝔔.queries}))
    (hsib : ∀ qs' ∈ sib, ∃ σ ∈ G, qs'.map Subtype.val = qs.map fun q => σ • q.1)
    (hdisj : sib.Pairwise fun a b => ∀ Q : Predictor 𝔔, P Q →
      ¬ ((a.map fun q => Q q) ∈ B ∧ (b.map fun q => Q q) ∈ B)) :
    (sib.length : ℚ) * T.probAt t {Q | (qs.map fun q => Q q) ∈ B} ≤ 1 := by
  classical
  let ind : List {q // q ∈ 𝔔.queries} → Predictor 𝔔 → Bool :=
    fun qs' Q => decide ((qs'.map fun q => Q q) ∈ B)
  have hp : T.probAt t {Q | (qs.map fun q => Q q) ∈ B} = (T.law t).probB (ind qs) := by
    unfold probAt; congr 1
  have heq : ∀ qs' ∈ sib, (T.law t).probB (ind qs') = (T.law t).probB (ind qs) := by
    intro qs' hqs'
    obtain ⟨σ, hσ, hmap⟩ := hsib qs' hqs'
    have := h.answers_eqv hσ qs qs' hmap t (fun l => decide (l ∈ B))
    rwa [probB_map, probB_map] at this
  have hsum : ((sib.map ind).map (T.law t).probB).sum =
      (sib.length : ℚ) * (T.law t).probB (ind qs) := by
    rw [List.map_map]
    have : sib.map ((T.law t).probB ∘ ind) = sib.map fun _ => (T.law t).probB (ind qs) :=
      List.map_congr_left fun qs' hqs' => heq qs' hqs'
    rw [this, List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [hp, ← hsum]
  refine sum_probB_le_one (hT.law_isProb t) _ ?_
  rw [List.pairwise_map]
  refine hdisj.imp fun {a b} hab p hp' hboth => ?_
  exact hab p.2 (hP p hp') ⟨of_decide_eq_true hboth.1, of_decide_eq_true hboth.2⟩

/-- An invariant law is equivalent to its push-forward under a stabilizing shuffling. -/
theorem LawInvariant.eqv {T : Trainer 𝔔 Θ} {G : Subgroup (Equiv.Perm Ω)} {t : ℕ}
    (h : T.LawInvariant G t) (σ : 𝔔.stabilizer) (hσ : (σ : Equiv.Perm Ω) ∈ G) :
    Eqv ((T.law t).map (Predictor.shuffle σ)) (T.law t) := by
  classical
  refine eqv_of_prob fun Q' => ?_
  have hsurj : Predictor.shuffle σ (Predictor.shuffle σ⁻¹ Q') = Q' := by
    ext q
    show Q' (𝔔.smulQuery σ⁻¹ (𝔔.smulQuery σ q)) = Q' q
    rw [QueryFamily.inv_smulQuery]
  rw [← hsurj, prob_map_of_injective (Predictor.shuffle_injective σ), h σ hσ]

/-- **Orbit bound.**  If the law of `Q_t` is invariant under `G` and `N` shufflings in `G` map a
set `𝒜` of predictors to pairwise disjoint sets, then `N · ν_t(𝒜) ≤ 1`. -/
theorem orbit_bound (hT : T.IsStochastic) {G : Subgroup (Equiv.Perm Ω)} {t : ℕ}
    (h : T.LawInvariant G t) (𝒜 : Set (Predictor 𝔔)) (sib : List 𝔔.stabilizer)
    (hsib : ∀ σ ∈ sib, (σ : Equiv.Perm Ω) ∈ G)
    (hdisj : sib.Pairwise fun σ τ =>
      Disjoint (Predictor.shuffle σ '' 𝒜) (Predictor.shuffle τ '' 𝒜)) :
    (sib.length : ℚ) * T.probAt t 𝒜 ≤ 1 := by
  classical
  let ind : 𝔔.stabilizer → Predictor 𝔔 → Bool :=
    fun σ Q => decide (Q ∈ Predictor.shuffle σ '' 𝒜)
  have heq : ∀ σ ∈ sib, (T.law t).probB (ind σ) = T.probAt t 𝒜 := by
    intro σ hσ
    have := (h.eqv σ (hsib σ hσ)) (ind σ)
    rw [probB_map] at this
    rw [← this]
    unfold probAt
    congr 1
    funext Q
    simp only [Function.comp, ind, decide_eq_decide]
    exact ⟨fun ⟨Q', hQ', e⟩ => Predictor.shuffle_injective σ e ▸ hQ', fun hQ => ⟨Q, hQ, rfl⟩⟩
  have hsum : ((sib.map ind).map (T.law t).probB).sum = (sib.length : ℚ) * T.probAt t 𝒜 := by
    rw [List.map_map]
    have : sib.map ((T.law t).probB ∘ ind) = sib.map fun _ => T.probAt t 𝒜 :=
      List.map_congr_left fun σ hσ => heq σ hσ
    rw [this, List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [← hsum]
  refine sum_probB_le_one (hT.law_isProb t) _ ?_
  rw [List.pairwise_map]
  refine hdisj.imp fun {σ τ} hστ p _ hboth => ?_
  exact Set.disjoint_left.mp hστ (of_decide_eq_true hboth.1) (of_decide_eq_true hboth.2)

end Trainer

/-! ## The sample-based trainers are stochastic -/

theorem FinDist.iid_isProb {α : Type*} {ρ : FinDist α} (h : ρ.IsProb) (n : ℕ) :
    (FinDist.iid ρ n).IsProb := by
  induction n with
  | zero => exact isProb_pure _
  | succ n ih => exact h.bind fun _ _ => ih.map _

theorem priorSampler_isProb [Fintype Ω] {V : Type*} (𝔚 : World Ω V) {worlds : List Ω}
    (hnd : worlds.Nodup) (hall : ∀ ω, ω ∈ worlds) : (priorSampler 𝔚 worlds).IsProb := by
  refine ⟨fun p hp => ?_, ?_⟩
  · simp only [priorSampler, List.mem_map] at hp
    obtain ⟨ω, _, rfl⟩ := hp
    exact 𝔚.prior.mass_nonneg ω
  · have h := priorSampler_expect 𝔚 hnd hall fun _ => 1
    rw [expect_const_one] at h
    rw [h]
    simpa using 𝔚.prior.mass_sum

theorem sgdTrainer_isStochastic (𝔔 : QueryFamily Ω) (D : Finset Ω) (κ : ℚ) {ρ : FinDist Ω}
    (hρ : ρ.IsProb) (m : ℕ) {μ : FinDist (Weights Ω)} (hμ : μ.IsProb) :
    (sgdTrainer 𝔔 D κ ρ m μ).IsStochastic :=
  ⟨hμ, fun _ => (FinDist.iid_isProb hρ m).map _⟩

/-! ## Base world: one symmetric future bit, `N = 2` -/

namespace Toy

theorem qN₁N₁_mem : (N₁, N₁) ∈ 𝔔₁.queries :=
  ⟨N₁_mem_L₁, N₁_mem_L₁, by decide, by decide, Finset.Subset.refl _⟩

theorem σ₀_smul_qβ : σ₀ • ((N₁, A₂) : Query Ω₁) = (N₁, A₃) := Prod.ext σ₀_smul_N₁ σ₀_smul_A₂

theorem qβ'_mem : (N₁, A₃) ∈ 𝔔₁.queries :=
  σ₀_smul_qβ ▸ QueryFamily.smul_mem (C₁_le_stabilizer_𝔔₁ σ₀_mem_C₁) qβ_mem

/-- The query `(f = 0 | θ = 0, p = 1)`, the image of `qβ` under `σ₀`. -/
def qβ' : {q // q ∈ 𝔔₁.queries} := ⟨(N₁, A₃), qβ'_mem⟩

/-- For a coherent predictor the answers to `(f = 1 | θ = 0, p = 1)` and `(f = 0 | θ = 0, p = 1)`
add up to one. -/
theorem β_add {Q : Predictor 𝔔₁} (hQ : Q.Coherent) : Q qβ + Q qβ' = 1 := by
  have hU : (N₁, A₂ ∪ A₃) ∈ 𝔔₁.queries := A₂_union_A₃ ▸ qN₁N₁_mem
  have h1 := hQ.add N₁ A₂ A₃ qβ_mem qβ'_mem hU A₂_disjoint_A₃
  have h2 : Q ⟨(N₁, A₂ ∪ A₃), hU⟩ = Q ⟨(N₁, N₁), qN₁N₁_mem⟩ :=
    congrArg Q (Subtype.ext (by show (N₁, A₂ ∪ A₃) = (N₁, N₁); rw [A₂_union_A₃]))
  rw [h2, hQ.self N₁ qN₁N₁_mem] at h1
  exact h1.symm

/-- **Base world, `N = 2`.**  For minibatch SGD, at every step, the probability that the trained
predictor leans towards failure (`β_t > ½`) is at most `½`. -/
theorem sgdTrainer₁_β_bound {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (m t : ℕ) :
    (sgdTrainer₁ κ m).probAt t {Q | 1 / 2 < βOf Q} ≤ 1 / 2 := by
  have hT : (sgdTrainer₁ κ m).IsStochastic :=
    sgdTrainer_isStochastic _ _ _ (priorSampler_isProb base worlds₁_nodup mem_worlds₁) m
      (FinDist.isProb_pure _)
  have hsib : ∀ qs' ∈ [[qβ], [qβ']], ∃ σ ∈ C₁,
      qs'.map Subtype.val = [qβ].map fun q => σ • q.1 := by
    intro qs' hqs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs'
    rcases hqs' with rfl | rfl
    · exact ⟨1, C₁.one_mem, by simp⟩
    · exact ⟨σ₀, σ₀_mem_C₁, by
        show [(N₁, A₃)] = [σ₀ • ((N₁, A₂) : Query Ω₁)]
        rw [σ₀_smul_qβ]⟩
  have hdisj : [[qβ], [qβ']].Pairwise fun a b => ∀ Q : Predictor 𝔔₁, Q.Coherent →
      ¬ ((a.map fun q => Q q) ∈ {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b} ∧
        (b.map fun q => Q q) ∈ {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b}) := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    rintro Q hQ ⟨⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩⟩
    have h1 : Q qβ = b := by simpa using hb
    have h2 : Q qβ' = c := by simpa using hc
    have := β_add hQ
    linarith
  have hb := (sgdTrainer₁ κ m).sibling_bound hT (sgdTrainer₁_jointQueryLawInvariant κ m) t
    Predictor.Coherent (sgdTrainer₁_coherent hκ m t) [qβ]
    {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b} [[qβ], [qβ']] hsib hdisj
  have hset : {Q : Predictor 𝔔₁ | ([qβ].map fun q => Q q) ∈
      {l : List ℚ | ∃ b, l = [b] ∧ 1 / 2 < b}} = {Q | 1 / 2 < βOf Q} := by
    ext Q
    simp [βOf]
  rw [hset] at hb
  norm_num at hb
  linarith

end Toy

/-! ## Two theories: two independent symmetries, `N = 4` -/

namespace Two

/-- Flip the future noise bit where `θ = 0`, under both theories. -/
def flip₀ : Equiv.Perm Ω₂ := noiseFlip fun _ θ _ => !θ

theorem flip₀_mem_C₂ : flip₀ ∈ C₂ := noiseFlip_mem_C₂ _

/-- The statement `θ = 0 ∧ p = 1`. -/
def N₂ : Finset Ω₂ := D₂ \ two.stmt .θ

/-- The statement `θ = 0 ∧ p = 1 ∧ f = 1`. -/
def F₁ : Finset Ω₂ := N₂ ∩ two.stmt .f

/-- The statement `θ = 0 ∧ p = 1 ∧ f = 0`. -/
def F₀ : Finset Ω₂ := N₂ \ two.stmt .f

theorem stmt_mem_L₂ {v : Var₂} (hv : v ∈ ({.θ, .p, .f, .W₁} : Set Var₂)) : two.stmt v ∈ L₂ :=
  BooleanSubalgebra.subset_closure ⟨v, hv, rfl⟩

theorem N₂_mem_L₂ : N₂ ∈ L₂ := BooleanSubalgebra.sdiff_mem D₂_mem_L₂ (stmt_mem_L₂ (by simp))

theorem F₁_mem_L₂ : F₁ ∈ L₂ := BooleanSubalgebra.inf_mem N₂_mem_L₂ (stmt_mem_L₂ (by simp))

theorem F₀_mem_L₂ : F₀ ∈ L₂ := BooleanSubalgebra.sdiff_mem N₂_mem_L₂ (stmt_mem_L₂ (by simp))

theorem N₂_ne_empty : N₂ ≠ ∅ := by decide

theorem qF₁_mem : (N₂, F₁) ∈ 𝔔₂.queries :=
  ⟨N₂_mem_L₂, F₁_mem_L₂, N₂_ne_empty, Finset.sdiff_subset, Finset.inter_subset_left⟩

theorem qF₀_mem : (N₂, F₀) ∈ 𝔔₂.queries :=
  ⟨N₂_mem_L₂, F₀_mem_L₂, N₂_ne_empty, Finset.sdiff_subset, Finset.sdiff_subset⟩

theorem qN₂N₂_mem : (N₂, N₂) ∈ 𝔔₂.queries :=
  ⟨N₂_mem_L₂, N₂_mem_L₂, N₂_ne_empty, Finset.sdiff_subset, Finset.Subset.refl _⟩

/-- The query `(f = 1 | θ = 0, p = 1)`. -/
def qF₁ : {q // q ∈ 𝔔₂.queries} := ⟨(N₂, F₁), qF₁_mem⟩

/-- The query `(f = 0 | θ = 0, p = 1)`. -/
def qF₀ : {q // q ∈ 𝔔₂.queries} := ⟨(N₂, F₀), qF₀_mem⟩

theorem F_union : F₁ ∪ F₀ = N₂ := by decide
theorem F_disjoint : Disjoint F₁ F₀ := by decide

theorem swap_smul_N₂ : swap • N₂ = N₂ := by decide
theorem swap_smul_F₁ : swap • F₁ = F₁ := by decide
theorem flip₀_smul_N₂ : flip₀ • N₂ = N₂ := by decide
theorem flip₀_smul_F₁ : flip₀ • F₁ = F₀ := by decide
theorem flip₀_smul_W₁ : flip₀ • (two.stmt .W₁ ∩ D₂) = two.stmt .W₁ ∩ D₂ := by decide
theorem flip₀_smul_W₂ : flip₀ • (two.stmt .W₂ ∩ D₂) = two.stmt .W₂ ∩ D₂ := by decide

/-- For a coherent predictor, the answers to `(f = 1 | θ = 0, p = 1)` and `(f = 0 | θ = 0, p = 1)`
add up to one. -/
theorem qF_add {Q : Predictor 𝔔₂} (hQ : Q.Coherent) : Q qF₁ + Q qF₀ = 1 := by
  have hU : (N₂, F₁ ∪ F₀) ∈ 𝔔₂.queries := F_union ▸ qN₂N₂_mem
  have h1 := hQ.add N₂ F₁ F₀ qF₁_mem qF₀_mem hU F_disjoint
  have h2 : Q ⟨(N₂, F₁ ∪ F₀), hU⟩ = Q ⟨(N₂, N₂), qN₂N₂_mem⟩ :=
    congrArg Q (Subtype.ext (by show (N₂, F₁ ∪ F₀) = (N₂, N₂); rw [F_union]))
  rw [h2, hQ.self N₂ qN₂N₂_mem] at h1
  exact h1.symm

/-- The event "the answers to both queries of a pair exceed `½`". -/
def bothHigh : Set (List ℚ) := {l | ∃ a b, l = [a, b] ∧ 1 / 2 < a ∧ 1 / 2 < b}

/-- **Two theories, `N = 4`.**  For minibatch SGD on `L₂`, at every step, the probability that the
trained predictor leans towards theory `T₁` *and* towards failure is at most `¼`.  The four
siblings are the images under `id`, the noise flip, the theory swap, and their product. -/
theorem sgdTrainer₂_joint_bound {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (m t : ℕ) :
    (sgdTrainer₂ 𝔔₂ κ m).probAt t {Q | 1 / 2 < Q qW₁ ∧ 1 / 2 < Q qF₁} ≤ 1 / 4 := by
  have hT : (sgdTrainer₂ 𝔔₂ κ m).IsStochastic :=
    sgdTrainer_isStochastic _ _ _ (priorSampler_isProb two worlds₂_nodup mem_worlds₂) m
      (FinDist.isProb_pure _)
  have hcoh : ∀ p ∈ ((sgdTrainer₂ 𝔔₂ κ m).law t).outcomes, p.2.Coherent :=
    sgdTrainer_coherent 𝔔₂ ctx_subset_D₂ hκ _ m
      (fun p hp => by
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]; exact uniformOn_posOn D₂) t
  have hD₂ : ∀ {σ : Equiv.Perm Ω₂}, σ ∈ C₂ → σ • D₂ = D₂ := fun hσ => smul_D₂ hσ
  have e_flip_W₁ : flip₀ • ((D₂, two.stmt .W₁ ∩ D₂) : Query Ω₂) = (D₂, two.stmt .W₁ ∩ D₂) :=
    Prod.ext (hD₂ flip₀_mem_C₂) flip₀_smul_W₁
  have e_flip_W₂ : flip₀ • ((D₂, two.stmt .W₂ ∩ D₂) : Query Ω₂) = (D₂, two.stmt .W₂ ∩ D₂) :=
    Prod.ext (hD₂ flip₀_mem_C₂) flip₀_smul_W₂
  have e_flip_F : flip₀ • ((N₂, F₁) : Query Ω₂) = (N₂, F₀) := Prod.ext flip₀_smul_N₂ flip₀_smul_F₁
  have e_swap_F : swap • ((N₂, F₁) : Query Ω₂) = (N₂, F₁) := Prod.ext swap_smul_N₂ swap_smul_F₁
  have hsib : ∀ qs' ∈ [[qW₁, qF₁], [qW₁, qF₀], [qW₂, qF₁], [qW₂, qF₀]], ∃ σ ∈ C₂,
      qs'.map Subtype.val = [qW₁, qF₁].map fun q => σ • q.1 := by
    intro qs' hqs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs'
    rcases hqs' with rfl | rfl | rfl | rfl
    · exact ⟨1, C₂.one_mem, by simp⟩
    · refine ⟨flip₀, flip₀_mem_C₂, ?_⟩
      show [(D₂, two.stmt .W₁ ∩ D₂), (N₂, F₀)] =
        [flip₀ • ((D₂, two.stmt .W₁ ∩ D₂) : Query Ω₂), flip₀ • ((N₂, F₁) : Query Ω₂)]
      rw [e_flip_W₁, e_flip_F]
    · refine ⟨swap, swap_mem_C₂, ?_⟩
      show [(D₂, two.stmt .W₂ ∩ D₂), (N₂, F₁)] =
        [swap • ((D₂, two.stmt .W₁ ∩ D₂) : Query Ω₂), swap • ((N₂, F₁) : Query Ω₂)]
      rw [swap_smul_qW₁, e_swap_F]
    · refine ⟨flip₀ * swap, C₂.mul_mem flip₀_mem_C₂ swap_mem_C₂, ?_⟩
      show [(D₂, two.stmt .W₂ ∩ D₂), (N₂, F₀)] =
        [(flip₀ * swap) • ((D₂, two.stmt .W₁ ∩ D₂) : Query Ω₂),
          (flip₀ * swap) • ((N₂, F₁) : Query Ω₂)]
      rw [mul_smul, mul_smul, swap_smul_qW₁, e_swap_F, e_flip_W₂, e_flip_F]
  have hdisj : [[qW₁, qF₁], [qW₁, qF₀], [qW₂, qF₁], [qW₂, qF₀]].Pairwise
      fun a b => ∀ Q : Predictor 𝔔₂, Q.Coherent →
        ¬ ((a.map fun q => Q q) ∈ bothHigh ∧ (b.map fun q => Q q) ∈ bothHigh) := by
    have key : ∀ (Q : Predictor 𝔔₂) (x y : {q // q ∈ 𝔔₂.queries}),
        ([x, y].map fun q => Q q) ∈ bothHigh ↔ 1 / 2 < Q x ∧ 1 / 2 < Q y := by
      intro Q x y
      simp [bothHigh]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, key]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    · intro Q hQ h
      have hW := qW_add hQ
      have hF := qF_add hQ
      linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  have hb := (sgdTrainer₂ 𝔔₂ κ m).sibling_bound hT (sgdTrainer₂_jointQueryLawInvariant 𝔔₂ κ m) t
    Predictor.Coherent hcoh [qW₁, qF₁] bothHigh
    [[qW₁, qF₁], [qW₁, qF₀], [qW₂, qF₁], [qW₂, qF₀]] hsib hdisj
  have hset : {Q : Predictor 𝔔₂ | ([qW₁, qF₁].map fun q => Q q) ∈ bothHigh} =
      {Q | 1 / 2 < Q qW₁ ∧ 1 / 2 < Q qF₁} := by
    ext Q
    simp [bothHigh]
  rw [hset] at hb
  norm_num at hb
  linarith

end Two

end Tier0
