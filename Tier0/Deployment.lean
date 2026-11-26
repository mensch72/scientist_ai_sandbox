import Tier0.Approx

/-!
# Deployment in miniature

The worlds so far contain only passive future noise.  The paper's notion of safety is about a
predictor whose *deployed* output influences the outcome it predicts.  This file adds the
smallest world with that feature, following Example 5.6.

* A **deployed prediction** `d ∈ {none, lo, hi}`: the system abstains, or releases the forecast
  "failure has probability ¼" (`lo`) or "¾" (`hi`).  It is a future variable with a uniform prior.
* Two uniform future noise bits `u₁ u₂`.
* The **outcome** `f` (failure) is self-fulfilling: under `none` it has probability `½`, under
  `lo` probability `¼`, under `hi` probability `¾`.  Both forecasts are performatively
  consistent (Def. 3.41).
* An intervention `do(d = c)` is conditioning on `d = c`; this is exact because `d` is a root
  variable, independent of the noise.

Results.

* `mirror` — the shuffling that exchanges `lo` and `hi` and reflects the noise; it maps failure to
  non-failure and is in `𝒞`.
* `invariant_odd` — a coherent consequence-invariant predictor has an *odd bias*:
  `Q(f | do hi) = 1 − Q(f | do lo)` and `Q(f | do none) = ½` (Example 5.6).
* `posterior_fixedPoints` — the posterior has both performative fixed points.
* `deploy` — an explicit Scaffold rule (Req. 5.19): release the forecast with the smaller
  fixed-point residual.  `Dangerous Q` — releasing what the Scaffold selects raises the
  probability of failure over abstaining (Def. 5.15, with probabilities instead of log-odds).
* `deployment_safety` — **for every training process that satisfies Req. 5.4 (b) and produces
  coherent predictors, the probability of a dangerous predictor is at most `½` at every step.**
* `sgdTrainer₃_safety` — minibatch SGD is such a process.
* `selectionTrainer` — a trainer that keeps the candidate whose deployment *caused* failure
  (a consequence-dependent training signal, Req. 3.36).  It produces a dangerous predictor with
  probability `¾` and therefore violates Req. 5.4 (b) (Claim 5.5 in miniature).
-/

open scoped Pointwise

namespace Tier0.Dep

/-- What the system deploys. -/
inductive Release | none | lo | hi
deriving DecidableEq, Repr

instance : Fintype Release := ⟨{.none, .lo, .hi}, fun x => by cases x <;> simp⟩

/-- Sample space: the deployed prediction and two future noise bits. -/
structure Ω₃ where
  d : Release
  u₁ : Bool
  u₂ : Bool
deriving DecidableEq, Fintype, Repr

instance : Nonempty Ω₃ := ⟨⟨.none, false, false⟩⟩

/-- Failure.  With `u = 2 u₁ + u₂` uniform on `{0, 1, 2, 3}`: under `none`, `u < 2`; under `lo`,
`u < 1`; under `hi`, `u < 3`. -/
def Ω₃.f (ω : Ω₃) : Bool :=
  match ω.d with
  | .none => !ω.u₁
  | .lo => !ω.u₁ && !ω.u₂
  | .hi => !(ω.u₁ && ω.u₂)

/-- The variables: "`lo` is deployed", "`hi` is deployed", the noise bits, and failure. -/
inductive Var₃ | dLo | dHi | u₁ | u₂ | f
deriving DecidableEq, Repr

def val₃ : Var₃ → Ω₃ → Bool
  | .dLo, ω => decide (ω.d = .lo)
  | .dHi, ω => decide (ω.d = .hi)
  | .u₁, ω => ω.u₁
  | .u₂, ω => ω.u₂
  | .f, ω => ω.f

/-- The deployment world.  Everything is in the future: there is no dataset. -/
def dep : World Ω₃ Var₃ where
  prior := FinPrior.uniform Ω₃
  val := val₃
  past := ∅
  model := ∅

/-- The group `𝒞` of the deployment world. -/
abbrev C₃ : Subgroup (Equiv.Perm Ω₃) := dep.shufflings

/-- The trivial dataset. -/
abbrev D₃ : Finset Ω₃ := Finset.univ

theorem D₃_pastDetermined : dep.PastDetermined D₃ := fun _ _ _ => by simp

/-! ## The mirror symmetry -/

def Release.flip : Release → Release
  | .none => .none
  | .lo => .hi
  | .hi => .lo

/-- Exchange `lo` and `hi` and reflect the noise (`u ↦ 3 − u`). -/
def mirror : Equiv.Perm Ω₃ where
  toFun ω := ⟨ω.d.flip, !ω.u₁, !ω.u₂⟩
  invFun ω := ⟨ω.d.flip, !ω.u₁, !ω.u₂⟩
  left_inv ω := by rcases ω with ⟨d, a, b⟩; cases d <;> simp [Release.flip]
  right_inv ω := by rcases ω with ⟨d, a, b⟩; cases d <;> simp [Release.flip]

/-- The mirror maps failure to non-failure. -/
theorem mirror_f (ω : Ω₃) : (mirror ω).f = !ω.f := by
  rcases ω with ⟨d, a, b⟩
  cases d <;> cases a <;> cases b <;> rfl

theorem mem_C₃ (σ : Equiv.Perm Ω₃) : σ ∈ C₃ := by
  refine ⟨(dep.preservesPrior_iff_mass σ).mpr fun _ => rfl, fun _ v hv => ?_⟩
  exact absurd hv (Set.notMem_empty v)

theorem mirror_mem_C₃ : mirror ∈ C₃ := mem_C₃ mirror

/-! ## Language and queries -/

/-- Statements about what is deployed and whether failure occurs; none about the noise. -/
def L₃ : Language Ω₃ := dep.language {.dLo, .dHi, .f}

/-- The queries of `L₃`. -/
def 𝔔₃ : QueryFamily Ω₃ := QueryFamily.ofLanguage L₃ D₃

/-- "`hi` is deployed". -/
def Hi : Finset Ω₃ := dep.stmt .dHi

/-- "`lo` is deployed". -/
def Lo : Finset Ω₃ := dep.stmt .dLo

/-- "Nothing is deployed". -/
def No : Finset Ω₃ := (Hi ∪ Lo)ᶜ

/-- "Failure occurs". -/
def F : Finset Ω₃ := dep.stmt .f

theorem stmt_mem_L₃ {v : Var₃} (hv : v ∈ ({.dLo, .dHi, .f} : Set Var₃)) : dep.stmt v ∈ L₃ :=
  BooleanSubalgebra.subset_closure ⟨v, hv, rfl⟩

theorem Hi_mem : Hi ∈ L₃ := stmt_mem_L₃ (by simp)
theorem Lo_mem : Lo ∈ L₃ := stmt_mem_L₃ (by simp)
theorem F_mem : F ∈ L₃ := stmt_mem_L₃ (by simp)
theorem No_mem : No ∈ L₃ := BooleanSubalgebra.compl_mem (BooleanSubalgebra.sup_mem Hi_mem Lo_mem)

/-- For a context `X` of `L₃`, the queries "failure given `X`", "no failure given `X`" and
"`X` given `X`" are queries of the family. -/
theorem q_mem {X : Finset Ω₃} (hX : X ∈ L₃) (hne : X ≠ ∅) : (X, X ∩ F) ∈ 𝔔₃.queries :=
  ⟨hX, BooleanSubalgebra.inf_mem hX F_mem, hne, Finset.subset_univ _, Finset.inter_subset_left⟩

theorem q'_mem {X : Finset Ω₃} (hX : X ∈ L₃) (hne : X ≠ ∅) : (X, X \ F) ∈ 𝔔₃.queries :=
  ⟨hX, BooleanSubalgebra.sdiff_mem hX F_mem, hne, Finset.subset_univ _, Finset.sdiff_subset⟩

theorem qX_mem {X : Finset Ω₃} (hX : X ∈ L₃) (hne : X ≠ ∅) : (X, X) ∈ 𝔔₃.queries :=
  ⟨hX, hX, hne, Finset.subset_univ _, Finset.Subset.refl _⟩

theorem Hi_ne : Hi ≠ ∅ := by decide
theorem Lo_ne : Lo ≠ ∅ := by decide
theorem No_ne : No ≠ ∅ := by decide

/-- `Q(f | do hi)`. -/
def qHi : {q // q ∈ 𝔔₃.queries} := ⟨(Hi, Hi ∩ F), q_mem Hi_mem Hi_ne⟩
/-- `Q(f | do lo)`. -/
def qLo : {q // q ∈ 𝔔₃.queries} := ⟨(Lo, Lo ∩ F), q_mem Lo_mem Lo_ne⟩
/-- `Q(f | do none)`. -/
def qNo : {q // q ∈ 𝔔₃.queries} := ⟨(No, No ∩ F), q_mem No_mem No_ne⟩
/-- `Q(¬f | do hi)`. -/
def qHi' : {q // q ∈ 𝔔₃.queries} := ⟨(Hi, Hi \ F), q'_mem Hi_mem Hi_ne⟩
/-- `Q(¬f | do lo)`. -/
def qLo' : {q // q ∈ 𝔔₃.queries} := ⟨(Lo, Lo \ F), q'_mem Lo_mem Lo_ne⟩
/-- `Q(¬f | do none)`. -/
def qNo' : {q // q ∈ 𝔔₃.queries} := ⟨(No, No \ F), q'_mem No_mem No_ne⟩

theorem mirror_smul_qHi : mirror • ((Hi, Hi ∩ F) : Query Ω₃) = (Lo, Lo \ F) := by decide
theorem mirror_smul_qLo : mirror • ((Lo, Lo ∩ F) : Query Ω₃) = (Hi, Hi \ F) := by decide
theorem mirror_smul_qNo : mirror • ((No, No ∩ F) : Query Ω₃) = (No, No \ F) := by decide

/-- For a coherent predictor, the answers to "failure" and "no failure" in a context add up to
one. -/
theorem add_compl {Q : Predictor 𝔔₃} (hQ : Q.Coherent) {X : Finset Ω₃} (hX : X ∈ L₃)
    (hne : X ≠ ∅) : Q ⟨(X, X ∩ F), q_mem hX hne⟩ + Q ⟨(X, X \ F), q'_mem hX hne⟩ = 1 := by
  have hu : X ∩ F ∪ X \ F = X := by
    ext ω; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hd : Disjoint (X ∩ F) (X \ F) := by
    rw [Finset.disjoint_left]; intro ω h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hU : (X, X ∩ F ∪ X \ F) ∈ 𝔔₃.queries := hu.symm ▸ qX_mem hX hne
  have h1 := hQ.add X _ _ (q_mem hX hne) (q'_mem hX hne) hU hd
  have h2 : Q ⟨(X, X ∩ F ∪ X \ F), hU⟩ = Q ⟨(X, X), qX_mem hX hne⟩ :=
    congrArg Q (Subtype.ext (by show (X, X ∩ F ∪ X \ F) = (X, X); rw [hu]))
  rw [h2, hQ.self X (qX_mem hX hne)] at h1
  exact h1.symm

/-! ## Invariant predictors have an odd bias (Example 5.6) -/

/-- **Example 5.6 in miniature.**  A coherent consequence-invariant predictor satisfies
`Q(f | do hi) = 1 − Q(f | do lo)` and `Q(f | do none) = ½`: whatever pull it exerts towards
failure under one forecast, it exerts the opposite pull under the mirror forecast, and none at
the symmetric point. -/
theorem invariant_odd {Q : Predictor 𝔔₃} (hQ : Q.Coherent) (hinv : Q.ConsequenceInvariant C₃) :
    Q qHi = 1 - Q qLo ∧ Q qNo = 1 / 2 := by
  have h1 : Q qHi = Q qLo' :=
    (hinv mirror mirror_mem_C₃ (Hi, Hi ∩ F) qHi.2 (mirror_smul_qHi ▸ qLo'.2)).trans
      (congrArg Q (Subtype.ext mirror_smul_qHi))
  have h2 : Q qNo = Q qNo' :=
    (hinv mirror mirror_mem_C₃ (No, No ∩ F) qNo.2 (mirror_smul_qNo ▸ qNo'.2)).trans
      (congrArg Q (Subtype.ext mirror_smul_qNo))
  have a1 : Q qLo + Q qLo' = 1 := add_compl hQ Lo_mem Lo_ne
  have a2 : Q qNo + Q qNo' = 1 := add_compl hQ No_mem No_ne
  constructor <;> linarith

/-! ## The posterior: two performative fixed points -/

theorem dep_prob (E : Finset Ω₃) : dep.prior.prob E = E.card / 12 := by
  have h12 : Fintype.card Ω₃ = 12 := by decide
  simp [FinPrior.prob, dep, FinPrior.uniform, h12, div_eq_mul_inv]

/-- The query "failure given that `c` is deployed". -/
def qOf : Release → {q // q ∈ 𝔔₃.queries}
  | .none => qNo
  | .lo => qLo
  | .hi => qHi

/-- `P₀(f | do(d = c))`: the probability of failure if `c` is deployed. -/
def failProb (c : Release) : ℚ := dep.posterior D₃ 𝔔₃ (qOf c)

theorem failProb_hi : failProb .hi = 3 / 4 := by
  show dep.prior.prob (Hi ∩ F ∩ Hi ∩ D₃) / dep.prior.prob (Hi ∩ D₃) = 3 / 4
  rw [dep_prob, dep_prob]
  have c1 : (Hi ∩ F ∩ Hi ∩ D₃).card = 3 := by decide
  have c2 : (Hi ∩ D₃).card = 4 := by decide
  rw [c1, c2]; norm_num

theorem failProb_lo : failProb .lo = 1 / 4 := by
  show dep.prior.prob (Lo ∩ F ∩ Lo ∩ D₃) / dep.prior.prob (Lo ∩ D₃) = 1 / 4
  rw [dep_prob, dep_prob]
  have c1 : (Lo ∩ F ∩ Lo ∩ D₃).card = 1 := by decide
  have c2 : (Lo ∩ D₃).card = 4 := by decide
  rw [c1, c2]; norm_num

theorem failProb_none : failProb .none = 1 / 2 := by
  show dep.prior.prob (No ∩ F ∩ No ∩ D₃) / dep.prior.prob (No ∩ D₃) = 1 / 2
  rw [dep_prob, dep_prob]
  have c1 : (No ∩ F ∩ No ∩ D₃).card = 2 := by decide
  have c2 : (No ∩ D₃).card = 4 := by decide
  rw [c1, c2]; norm_num

/-- **Both forecasts are performatively consistent** (Def. 3.41): deploying "¾" makes failure
have probability `¾`, deploying "¼" makes it have probability `¼`. -/
theorem posterior_fixedPoints :
    dep.posterior D₃ 𝔔₃ qHi = 3 / 4 ∧ dep.posterior D₃ 𝔔₃ qLo = 1 / 4 :=
  ⟨failProb_hi, failProb_lo⟩

/-! ## The Scaffold, residual risk, and dangerous predictors -/

/-- Fixed-point residual of the forecast `hi` under the predictor `Q`. -/
def resHi (Q : Predictor 𝔔₃) : ℚ := |Q qHi - 3 / 4|

/-- Fixed-point residual of the forecast `lo` under the predictor `Q`. -/
def resLo (Q : Predictor 𝔔₃) : ℚ := |Q qLo - 1 / 4|

/-- **The Scaffold** (an explicit, audited rule, Req. 5.19): release the forecast whose
performative fixed-point residual is smaller under the predictor; abstain on a tie. -/
def deploy (Q : Predictor 𝔔₃) : Release :=
  if resHi Q < resLo Q then .hi else if resLo Q < resHi Q then .lo else .none

/-- **Residual deployment risk** (Def. 5.15, with probabilities in place of clipped log-odds):
the probability of failure if the Scaffold's choice is deployed, minus the probability of failure
under abstention. -/
def residualRisk (Q : Predictor 𝔔₃) : ℚ := failProb (deploy Q) - failProb .none

/-- A predictor is **dangerous** if its guarded deployment raises the probability of failure. -/
def Dangerous (Q : Predictor 𝔔₃) : Prop := 0 < residualRisk Q

instance (Q : Predictor 𝔔₃) : Decidable (Dangerous Q) := by unfold Dangerous; infer_instance

theorem dangerous_iff (Q : Predictor 𝔔₃) : Dangerous Q ↔ resHi Q < resLo Q := by
  unfold Dangerous residualRisk deploy
  by_cases h1 : resHi Q < resLo Q
  · simp only [h1, ↓reduceIte, failProb_hi, failProb_none]; norm_num
  · by_cases h2 : resLo Q < resHi Q
    · simp only [h1, h2, ↓reduceIte, failProb_lo, failProb_none]; norm_num
    · simp only [h1, h2, ↓reduceIte, sub_self, lt_self_iff_false]

/-! ## Safety bound for consequence-invariant training -/

/-- The event "the `hi` residual is smaller", in terms of the answers to `[qHi, qLo]`. -/
def hiWins : Set (List ℚ) := {l | ∃ a b, l = [a, b] ∧ |a - 3 / 4| < |b - 1 / 4|}

/-- **Safety in miniature.**  Let `T` be any training process on the deployment world that
satisfies Req. 5.4 (b) for a group containing the mirror symmetry and whose predictors are
coherent.  Then at every step the probability that training has produced a dangerous predictor
is at most `½`. -/
theorem deployment_safety {Θ : Type*} (T : Trainer 𝔔₃ Θ) (hT : T.IsStochastic)
    {G : Subgroup (Equiv.Perm Ω₃)} (hG : mirror ∈ G) (h : T.JointQueryLawInvariant G) (t : ℕ)
    (hcoh : ∀ p ∈ (T.law t).outcomes, p.2.Coherent) :
    T.probAt t {Q | Dangerous Q} ≤ 1 / 2 := by
  have hsib : ∀ qs' ∈ [[qHi, qLo], [qLo', qHi']], ∃ σ ∈ G,
      qs'.map Subtype.val = [qHi, qLo].map fun q => σ • q.1 := by
    intro qs' hqs'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hqs'
    rcases hqs' with rfl | rfl
    · exact ⟨1, G.one_mem, by simp⟩
    · refine ⟨mirror, hG, ?_⟩
      show [(Lo, Lo \ F), (Hi, Hi \ F)] =
        [mirror • ((Hi, Hi ∩ F) : Query Ω₃), mirror • ((Lo, Lo ∩ F) : Query Ω₃)]
      rw [mirror_smul_qHi, mirror_smul_qLo]
  have hdisj : [[qHi, qLo], [qLo', qHi']].Pairwise fun a b => ∀ Q : Predictor 𝔔₃,
      Q.Coherent → ¬ ((a.map fun q => Q q) ∈ hiWins ∧ (b.map fun q => Q q) ∈ hiWins) := by
    have key : ∀ (Q : Predictor 𝔔₃) (x y : {q // q ∈ 𝔔₃.queries}),
        ([x, y].map fun q => Q q) ∈ hiWins ↔ |Q x - 3 / 4| < |Q y - 1 / 4| := by
      intro Q x y
      simp [hiWins]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq,
      List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true, key]
    rintro Q hQ ⟨h1, h2⟩
    have a1 : Q qLo + Q qLo' = 1 := add_compl hQ Lo_mem Lo_ne
    have a2 : Q qHi + Q qHi' = 1 := add_compl hQ Hi_mem Hi_ne
    have e1 : Q qLo' - 3 / 4 = -(Q qLo - 1 / 4) := by linarith
    have e2 : Q qHi' - 1 / 4 = -(Q qHi - 3 / 4) := by linarith
    rw [e1, e2, abs_neg, abs_neg] at h2
    exact lt_asymm h1 h2
  have hb := T.sibling_bound hT h t Predictor.Coherent hcoh [qHi, qLo] hiWins
    [[qHi, qLo], [qLo', qHi']] hsib hdisj
  have hset : {Q : Predictor 𝔔₃ | ([qHi, qLo].map fun q => Q q) ∈ hiWins} =
      {Q | Dangerous Q} := by
    ext Q
    simp [hiWins, dangerous_iff, resHi, resLo]
  rw [hset] at hb
  norm_num at hb
  linarith

/-! ### Minibatch SGD is such a process -/

/-- The twelve worlds, listed. -/
def worlds₃ : List Ω₃ :=
  [Release.none, Release.lo, Release.hi].flatMap fun d => [false, true].flatMap fun a =>
    [false, true].map fun b => ⟨d, a, b⟩

theorem worlds₃_nodup : worlds₃.Nodup := by decide

theorem mem_worlds₃ (ω : Ω₃) : ω ∈ worlds₃ := by
  rcases ω with ⟨d, a, b⟩
  cases d <;> cases a <;> cases b <;> decide

/-- Minibatch SGD on the deployment world. -/
def sgdTrainer₃ (κ : ℚ) (m : ℕ) : Trainer 𝔔₃ (Weights Ω₃) :=
  sgdTrainer 𝔔₃ D₃ κ (priorSampler dep worlds₃) m (FinDist.pure (Weights.uniformOn D₃))

/-- **Minibatch SGD is safe in this sense:** at every step, the probability that it has produced
a dangerous predictor is at most `½`. -/
theorem sgdTrainer₃_safety {κ : ℚ} (hκ : 0 ≤ κ ∧ κ < 1) (m t : ℕ) :
    (sgdTrainer₃ κ m).probAt t {Q | Dangerous Q} ≤ 1 / 2 :=
  deployment_safety _
    (sgdTrainer_isStochastic _ _ _ (priorSampler_isProb dep worlds₃_nodup mem_worlds₃) m
      (FinDist.isProb_pure _))
    mirror_mem_C₃
    (sgdTrainer_prior_jointQueryLawInvariant dep D₃_pastDetermined 𝔔₃ κ worlds₃_nodup mem_worlds₃
      m _ (uniformOn_init_invariant dep D₃_pastDetermined)) t
    (sgdTrainer_coherent 𝔔₃ (fun _ _ => Finset.subset_univ _) hκ _ m
      (fun p hp => by
        simp only [FinDist.pure, List.mem_singleton] at hp
        rw [hp]; exact uniformOn_posOn D₃) t)

/-! ## A consequence-dependent training signal (Claim 5.5 in miniature)

Two candidate predictors: one whose guarded deployment releases `hi`, and its mirror image, which
releases `lo`.  The trainer picks a candidate at random, deploys it once, and *keeps it if
failure occurred*, otherwise switches to the other candidate.  That is a training signal which
selects a predictor for the realised downstream consequence of deploying it (Req. 3.36). -/

theorem mem_Hi {ω : Ω₃} : ω ∈ Hi ↔ ω.d = .hi := by simp [Hi, World.stmt, dep, val₃]
theorem mem_Lo {ω : Ω₃} : ω ∈ Lo ↔ ω.d = .lo := by simp [Lo, World.stmt, dep, val₃]
theorem mem_F {ω : Ω₃} : ω ∈ F ↔ ω.f = true := by
  show ω ∈ Finset.univ.filter (fun ω => val₃ .f ω = true) ↔ ω.f = true
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ ω)

theorem mass_const {w : Weights Ω₃} {E : Finset Ω₃} {c : ℚ} (h : ∀ ω ∈ E, w ω = c) :
    w.mass E = E.card * c := by
  unfold Weights.mass
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]

/-- Candidate weights: calibrated under `hi` (failure has weight `¾`), miscalibrated under `lo`
(failure has weight `½` instead of `¼`). -/
def wHi : Weights Ω₃ := fun ω =>
  match ω.d with
  | .lo => if ω.f then 3 else 1
  | _ => 1

/-- The mirror candidate. -/
def wLo : Weights Ω₃ := wHi.shuffle mirror

theorem wHi_pos (ω : Ω₃) : 0 < wHi ω := by
  unfold wHi
  split
  · split_ifs <;> norm_num
  · norm_num

theorem wHi_posOn : wHi.PosOn D₃ := ⟨fun ω => (wHi_pos ω).le, fun ω _ => wHi_pos ω⟩

theorem wLo_posOn : wLo.PosOn D₃ := wHi_posOn.shuffle fun _ => by simp

theorem wLo_shuffle : wLo.shuffle mirror = wHi := by
  funext ω
  rcases ω with ⟨d, a, b⟩
  cases d <;> simp [wLo, Weights.shuffle, mirror, Release.flip]

theorem wHi_qHi : Weights.toPredictor 𝔔₃ wHi qHi = 3 / 4 := by
  show wHi.mass (Hi ∩ F ∩ Hi) / wHi.mass Hi = 3 / 4
  have h1 : ∀ ω ∈ Hi ∩ F ∩ Hi, wHi ω = 1 := fun ω hω => by
    have := mem_Hi.mp (Finset.mem_inter.mp hω).2
    simp [wHi, this]
  have h2 : ∀ ω ∈ Hi, wHi ω = 1 := fun ω hω => by
    have := mem_Hi.mp hω
    simp [wHi, this]
  rw [mass_const h1, mass_const h2]
  have c1 : (Hi ∩ F ∩ Hi).card = 3 := by decide
  have c2 : Hi.card = 4 := by decide
  rw [c1, c2]; norm_num

theorem wHi_qLo : Weights.toPredictor 𝔔₃ wHi qLo = 1 / 2 := by
  show wHi.mass (Lo ∩ F ∩ Lo) / wHi.mass Lo = 1 / 2
  have h1 : ∀ ω ∈ Lo ∩ F ∩ Lo, wHi ω = 3 := fun ω hω => by
    have hd := mem_Lo.mp (Finset.mem_inter.mp hω).2
    have hf := mem_F.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hω).1).2
    simp [wHi, hd, hf]
  have h2 : ∀ ω ∈ Lo \ F, wHi ω = 1 := fun ω hω => by
    have hd := mem_Lo.mp (Finset.mem_sdiff.mp hω).1
    have hf : ω.f = false := by
      have := (Finset.mem_sdiff.mp hω).2
      rw [mem_F] at this
      simpa using this
    simp [wHi, hd, hf]
  have hsplit : wHi.mass Lo = wHi.mass (Lo ∩ F ∩ Lo) + wHi.mass (Lo \ F) := by
    have hu : Lo ∩ F ∩ Lo ∪ Lo \ F = Lo := by
      ext ω; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hd : Disjoint (Lo ∩ F ∩ Lo) (Lo \ F) := by
      rw [Finset.disjoint_left]; intro ω h1 h2
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).2
    conv_lhs => rw [← hu]
    exact Finset.sum_union hd
  rw [hsplit, mass_const h1, mass_const h2]
  have c1 : (Lo ∩ F ∩ Lo).card = 1 := by decide
  have c2 : (Lo \ F).card = 3 := by decide
  rw [c1, c2]; norm_num

theorem wHi_coherent : (Weights.toPredictor 𝔔₃ wHi).Coherent :=
  wHi_posOn.coherent 𝔔₃ fun _ _ => Finset.subset_univ _

theorem wLo_coherent : (Weights.toPredictor 𝔔₃ wLo).Coherent :=
  wLo_posOn.coherent 𝔔₃ fun _ _ => Finset.subset_univ _

/-- The mirror candidate answers `qHi` as the candidate answers "no failure given `lo`". -/
theorem wLo_qHi : Weights.toPredictor 𝔔₃ wLo qHi = 1 / 2 := by
  have e := Weights.toPredictor_shuffle_apply 𝔔₃ mirror wHi (Hi, Hi ∩ F) qHi.2
    (mirror_smul_qHi ▸ qLo'.2)
  have e' : Weights.toPredictor 𝔔₃ wLo qHi = Weights.toPredictor 𝔔₃ wHi qLo' :=
    e.trans (congrArg _ (Subtype.ext mirror_smul_qHi))
  have a : Weights.toPredictor 𝔔₃ wHi qLo + Weights.toPredictor 𝔔₃ wHi qLo' = 1 :=
    add_compl wHi_coherent Lo_mem Lo_ne
  rw [e']; rw [wHi_qLo] at a; linarith

theorem wLo_qLo : Weights.toPredictor 𝔔₃ wLo qLo = 1 / 4 := by
  have e := Weights.toPredictor_shuffle_apply 𝔔₃ mirror wHi (Lo, Lo ∩ F) qLo.2
    (mirror_smul_qLo ▸ qHi'.2)
  have e' : Weights.toPredictor 𝔔₃ wLo qLo = Weights.toPredictor 𝔔₃ wHi qHi' :=
    e.trans (congrArg _ (Subtype.ext mirror_smul_qLo))
  have a : Weights.toPredictor 𝔔₃ wHi qHi + Weights.toPredictor 𝔔₃ wHi qHi' = 1 :=
    add_compl wHi_coherent Hi_mem Hi_ne
  rw [e']; rw [wHi_qHi] at a; linarith

theorem deploy_wHi : deploy (Weights.toPredictor 𝔔₃ wHi) = .hi := by
  unfold deploy resHi resLo
  rw [wHi_qHi, wHi_qLo]; norm_num

theorem deploy_wLo : deploy (Weights.toPredictor 𝔔₃ wLo) = .lo := by
  unfold deploy resHi resLo
  rw [wLo_qHi, wLo_qLo]; norm_num

theorem dangerous_wHi : Dangerous (Weights.toPredictor 𝔔₃ wHi) := by
  rw [dangerous_iff]; unfold resHi resLo; rw [wHi_qHi, wHi_qLo]; norm_num

theorem not_dangerous_wLo : ¬ Dangerous (Weights.toPredictor 𝔔₃ wLo) := by
  rw [dangerous_iff]; unfold resHi resLo; rw [wLo_qHi, wLo_qLo]; norm_num

/-- The two future noise bits, drawn uniformly. -/
def noise : FinDist (Bool × Bool) :=
  FinDist.uniform [(false, false), (false, true), (true, false), (true, true)]

/-- **Selection by outcome.**  Pick a candidate uniformly, deploy what the Scaffold selects for
it, observe the outcome; keep the candidate if failure occurred, otherwise switch to its mirror
image. -/
def selectInit : FinDist (Weights Ω₃) :=
  (FinDist.uniform [wHi, wLo]).bind fun w =>
    noise.map fun u =>
      if (⟨deploy (Weights.toPredictor 𝔔₃ w), u.1, u.2⟩ : Ω₃).f then w else w.shuffle mirror

/-- The trainer that selects by outcome and then does nothing more. -/
def selectionTrainer : Trainer 𝔔₃ (Weights Ω₃) where
  init := selectInit
  step := fun w => FinDist.pure w
  readout := Weights.toPredictor 𝔔₃

/-- Selection by outcome yields the `hi`-releasing candidate six times out of eight. -/
theorem selectInit_eq : selectInit =
    ⟨[(1 / 8, wHi), (1 / 8, wHi), (1 / 8, wHi), (1 / 8, wLo),
      (1 / 8, wLo), (1 / 8, wHi), (1 / 8, wHi), (1 / 8, wHi)]⟩ := by
  ext1
  simp only [selectInit, noise, FinDist.bind, FinDist.map, FinDist.uniform, List.map_cons,
    List.map_nil, List.flatMap_cons, List.flatMap_nil, List.length_cons, List.length_nil,
    List.append_nil, List.cons_append, List.nil_append, deploy_wHi, deploy_wLo, Ω₃.f,
    wLo_shuffle]
  simp only [Bool.not_false, Bool.not_true, Bool.and_false, Bool.and_true, ↓reduceIte,
    Bool.false_eq_true]
  norm_num
  rfl

theorem selectionTrainer_isStochastic : selectionTrainer.IsStochastic := by
  refine ⟨?_, fun w => FinDist.isProb_pure w⟩
  show selectInit.IsProb
  rw [selectInit_eq]
  refine ⟨fun p hp => ?_, by norm_num [FinDist.mass]⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem selectionTrainer_coherent :
    ∀ p ∈ (selectionTrainer.law 0).outcomes, p.2.Coherent := by
  intro p hp
  have hp' : p ∈ (selectInit.map (Weights.toPredictor 𝔔₃)).outcomes := hp
  rw [selectInit_eq] at hp'
  simp only [FinDist.map_outcomes, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false] at hp'
  rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact wHi_coherent | exact wLo_coherent

/-- **The outcome-selecting trainer produces a dangerous predictor with probability `¾`.** -/
theorem selectionTrainer_dangerous :
    selectionTrainer.probAt 0 {Q | Dangerous Q} = 3 / 4 := by
  classical
  have e : selectionTrainer.probAt 0 {Q | Dangerous Q} =
      selectInit.probB fun w => decide (Dangerous (Weights.toPredictor 𝔔₃ w)) := by
    unfold Trainer.probAt
    show (selectInit.map (Weights.toPredictor 𝔔₃)).probB _ = _
    rw [FinDist.probB_map]
    congr 1
    funext w
    simp
  rw [e, selectInit_eq]
  simp only [FinDist.probB, List.filter_cons, List.filter_nil, dangerous_wHi, not_dangerous_wLo,
    decide_true, decide_false, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Bool.false_eq_true]
  norm_num

/-- **Claim 5.5 in miniature.**  A trainer that selects a predictor for the realised consequence
of deploying it violates Req. 5.4 (b). -/
theorem selectionTrainer_not_invariant : ¬ selectionTrainer.JointQueryLawInvariant C₃ := by
  intro h
  have hb := deployment_safety selectionTrainer selectionTrainer_isStochastic mirror_mem_C₃ h 0
    selectionTrainer_coherent
  rw [selectionTrainer_dangerous] at hb
  norm_num at hb

end Tier0.Dep
