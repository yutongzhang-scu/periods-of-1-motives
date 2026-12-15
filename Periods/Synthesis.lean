import Periods.FlatComparison
import Periods.PolynomialFrame
import Periods.MovingLie
import Periods.FormalRestriction
import Periods.PolynomialSpace
import Periods.CocharacterTangent

/-!
# Conditional synthesis in a fixed marking

This is a reduction with geometric obligations. The hypotheses below are
stronger than merely naming the external theorems (A1)–(A3). In particular,
the existence of a family of comparisons and compatible intersection jets
for an arbitrary motive is not established here.
-/
noncomputable section
open Filter Module Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport

variable {m : Type} [Fintype m] [DecidableEq m]
    {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {D : B →L[ℂ] Sq m}
    {N L d vars : ℕ} {graph : Jets.Equations} {α C bits : ℝ} {ι : Type}

local notation "AutV" => (End ℂ (m → ℂ))ˣ

open PolynomialSpace

/-- A selected point after spreading, before any equality tests are
resolved. Membership in J is required to use the chart at this point. -/
structure Point (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x : B) (ι : Type) (N L d vars : ℕ) (graph : Jets.Equations) (K α C bits : ℝ) where
  y : B
  coordinate : Fin vars → ℂ
  g : AutV
  value : Φ y = LinearMap.toMatrix' g.val
  J : Subgroup AutV
  actions : B → ι → Sq m
  regular : ∀ a, ContinuousAt (fun z => actions z a) y
  dense : ∃ᶠ z in 𝓝 y, IsMarked J (actions z)
  blocks : Packet.TestData K α C J g
  first : ι
  step : Packet.HodgeStep blocks.w
  deligne : LinearMap.toMatrix' step.Y = actions y first
  central : Packet.PolynomialFrame coordinate bits blocks.w J g step
  ambient : Fintype.card m ^ 2 ≤ N
  sourceDim : ℕ
  expansion : MatrixLocus.Pol m →ₐ[ℂ] Jets.Series sourceDim
  centered : ∀ f, MvPowerSeries.constantCoeff (expansion f) = MatrixLocus.atMatrix 1 f
  completed : Jets.Completion (groupRelations J) expansion
  equations : Jets.GraphData graph completed
  chart : g ∈ J → Chart E B (Sq m) Φ x
  tangent : ∀ h, MatrixLocus.tangent (groupRelations J) = (chart h).J.toLinearMap.range
  z : E
  inside : ∀ h, z ∈ (chart h).U
  marked : ∀ h, (chart h).ψ z = Φ y
  graphCriterion : ∀ h, (∀ i, graph.specialized (dimension (groupRelations J)) equations.ev i = 0) →
    Φ ∘ (chart h).lift =ᶠ[𝓝 z] (chart h).ψ

namespace Point
variable {K : ℝ} (p : Point E Φ x ι N L d vars graph K α C bits)
def rational := HodgeWords.rationalPart (MatrixLocus.tangent (groupRelations p.J))

theorem rational_eq : complexify p.rational = MatrixLocus.tangent (groupRelations p.J) := by
  obtain ⟨z,hz⟩ := p.dense.exists
  unfold rational
  rw [hz.relations]
  exact HodgeWords.rational_lie _

def action := p.actions p.y

theorem contained (i : ι) : p.action i ∈ complexify p.rational := by
  rw [p.rational_eq]
  apply (MatrixLocus.tangent (groupRelations p.J)).closed_of_finiteDimensional.mem_of_frequently_of_tendsto
    _ (p.regular i)
  exact p.dense.mono fun z hz => by
    rw [hz.relations]
    exact HodgeWords.cocharacter _ _

theorem represented (h : p.g ∈ p.J) : complexify p.rational = (p.chart h).J.toLinearMap.range :=
  p.rational_eq.trans (p.tangent h)

theorem irreducible : (groupRelations p.J).IsPrime := by
  obtain ⟨z,hz⟩ := p.dense.exists
  rw [hz.relations]
  obtain ⟨w,_,e,_⟩ := HodgeWords.parametrization (p.actions z)
  rw [e]
  exact RingHom.ker_isPrime _

def dim := dimension (groupRelations p.J)
theorem bounded : p.dim ≤ N := by
  have := p.irreducible
  exact (size (groupRelations p.J)).2.trans p.ambient
def q := finrank ℂ (quotient (groupRelations p.J) d)
def flag := PolynomialSpace.flag (groupRelations p.J) p.expansion d
def f (j : ℕ) := finrank ℂ (p.flag j)
theorem lower : (d+p.dim).choose p.dim ≤ p.q := by
  have := p.irreducible
  exact class_bound (groupRelations p.J) d
theorem positive : 0 < p.q :=
  lt_of_lt_of_le (Nat.choose_pos (by omega : p.dim ≤ d+p.dim)) p.lower

theorem member {γ : ℝ} (one : 1 ≤ bits) (big : Packet.Adequate m K bits)
    (gap : Sheet.Gap K γ (Packet.enlarged m (Sheet.costAt bits (Packet.sums m))) p.coordinate) (e : Packet.Exact K α C) (hK : 1 < K) (hγ : γ < 1)
    (close : ‖Φ p.y - 1‖ ≤ Real.exp (-4*K)) : p.g ∈ p.J := by
  rw [p.value] at close
  obtain ⟨_,marked⟩ := p.dense.exists
  apply p.blocks.member p.step (p.central.coefficients one big) marked _ (Sheet.cost_step one _) gap e hK hγ close
  change LinearMap.toMatrix' p.step.Y ∈ MatrixLocus.tangent (groupRelations p.J)
  rw [p.deligne,← p.rational_eq]
  exact p.contained p.first

theorem generatedIdeal (e : Elimination.Uniform) (hd : Packet.degree m e ≤ d) :
    Elimination.byDegree (groupRelations p.J) d := by
  obtain ⟨z,hz⟩ := p.dense.exists
  rw [hz.relations]
  exact Packet.generates e _ hd

def sample (h : p.g ∈ p.J) (e : Elimination.Uniform) (hd : Packet.degree m e ≤ d)
    (lo : 2 * (∑ i ∈ Finset.range (L*d), p.f (i+1)) < L*d*p.q) : Sample E Φ x N L (graph.bound N) d where
  chart := p.chart h
  z := p.z
  inside := p.inside h
  rational := p.rational
  represented := p.represented h
  dim := p.dim
  q := p.q
  flag := p.f
  bounded := p.bounded
  hilbert := p.lower
  jets := by
    intro bad
    have hbad := not_forall.mp (mt (p.graphCriterion h) bad)
    let data := p.completed.chart (L*d) p.equations (p.generatedIdeal e hd) hbad
    obtain ⟨pos, jets⟩ := data.restricted.truncations p.bounded
    refine ⟨pos, ?_⟩
    intro j hj hjL
    obtain ⟨a⟩ := jets j hj hjL
    exact a.bound
  mean := lo
end Point

/-- The scales are fixed first. The auxiliary degree can then be any
sufficiently large integer. No point selection is needed in the proof
after applying the supplied mean-order estimate. -/
structure Family (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x : B) (Y : ι → Sq m) where
  scale : ℕ → ℝ
  grows : Tendsto scale atTop atTop
  α : ℝ
  γ : ℝ
  C : ℝ
  ha : α < 1
  hg : γ < 1
  hc : 0 < C
  N : ℕ
  hn : 0 < N
  graph : Jets.Equations
  c : ℝ
  L : ℕ
  hL : 2*c < L
  start : ℕ
  /-- The estimates may start at a different scale for each fixed degree. -/
  offset : ℕ → ℕ
  vars : ℕ
  bits : ∀ d, start ≤ d → ℕ → ℝ
  one : ∀ d h i, 1 ≤ bits d h i
  subpower : ∀ d h, Sheet.Subpower (fun i => scale (i + offset d)) (bits d h)
  points : ∀ d h, ∀ i, Point E Φ x ι N L d vars graph (scale (i + offset d)) α C (bits d h i)
  gap : ∀ d h, Sheet.SequenceGap (fun i => scale (i + offset d)) γ
    (fun i => (points d h i).coordinate)
  rapid : ∀ d h, Sheet.Rapid (fun i => scale (i + offset d)) (fun i => (points d h i).y) x
  hodge : B → ι → Sq m
  atBase : hodge x = Y
  continuous : ∀ a, ContinuousAt (fun z => hodge z a) x
  marking : ∀ d h i, (points d h i).actions = hodge
  meanOrder : ∀ d h, limsup (mean L d (fun i => (points d h i).q)
    (fun i => (points d h i).f)) atTop ≤ c*d

theorem Family.inclusion {Y : ι → Sq m} (p : Family E Φ x Y)
    (ω : MaurerCartanForm ℚ ℂ m) (identity : Φ x = 1) (dΦ : HasFDerivAt Φ D x)
    (tangent : D.toLinearMap.range = ω.form.range)
    {A : Submodule ℂ (Sq m)} (minimal : generated Y A) :
    A ≤ ω.form.range := by
  have elim := (p.points p.start le_rfl 0).blocks.elimination
  obtain ⟨d, hd, hstart, hdpos, hdeg⟩ := ((jet_transport (E := E) p.N p.L (p.graph.bound p.N) p.hn dΦ).and
    ((eventually_ge_atTop p.start).and ((eventually_gt_atTop 0).and
      (eventually_ge_atTop (Packet.degree m elim))))).exists
  let t := p.points d hstart
  have low := mean_eventually (fun i => (t i).positive)
    (fun i j => show (t i).f j ≤ (t i).q from Submodule.finrank_le _)
    hdpos p.hL (p.meanOrder d hstart)
  have grow : Tendsto (fun i => p.scale (i + p.offset d)) atTop atTop :=
    p.grows.comp (tendsto_add_atTop_nat (p.offset d))
  have lim (a : ι) : Tendsto (fun i => (t i).action a) atTop (𝓝 (Y a)) := by
    have e := (p.continuous a).tendsto.comp ((p.rapid d hstart).converges grow)
    simp only [Point.action,t,p.marking,← p.atBase]
    exact e
  apply limit_inclusion ω minimal (fun i => (t i).action) lim
    (fun i => (t i).rational) _ (Eventually.of_forall fun i => (t i).contained)
  have close := ((p.rapid d hstart).compare grow dΦ.differentiableAt).rate 4 (by norm_num)
  rw [identity] at close
  have large := Packet.eventually_adequate (m := m) (p.subpower d hstart) (p.one d hstart) grow
  have costs := (p.subpower d hstart).costAt (p.one d hstart) grow (Packet.sums m)
  have lower (i) := Sheet.cost_step (p.one d hstart i) (Packet.sums m)
  have gaps := (p.gap d hstart).uniform
    (costs.costAt lower grow (Sheet.operations (Fintype.card (Packet.Frame.Rows m))))
    (fun i => Sheet.cost_step (lower i) _)
  filter_upwards [grow.eventually (Packet.eventually_exact p.ha p.hc),
    grow.eventually (eventually_gt_atTop 1), low, close, gaps, large] with i e hk lo hclose gap big
  let a := (t i).sample ((t i).member (p.one d hstart i) big gap e hk p.hg hclose) elim hdeg lo
  change complexify a.rational ≤ _
  rw [a.represented, ← tangent]
  exact (hd _ _ a.inside _ _ a.bounded a.hilbert _ a.jets a.mean).2

/-- A conditional route to both conclusions, for a tensor subquotient
given in bases. Inspect Family and Point for the remaining hypotheses. -/
theorem Family.period_inequality {Y : ι → Sq m} (p : Family E Φ x Y)
    {F : Ground} {P : Sq m} {r n k : Type}
    [Fintype r] [DecidableEq r] [Fintype n] [DecidableEq n] [Fintype k]
    {T : Tensor P r} {A : Submodule ℂ (Sq m)}
    (S : Subquotient F T A n k) (hp : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (ω : MaurerCartanForm ℚ ℂ m) (form : ω.form = theta F P dC)
    (identity : Φ x = 1) (dΦ : HasFDerivAt Φ D x) (tangent : D.toLinearMap.range = ω.form.range)
    (minimal : generated Y A) :
    A ≤ D.toLinearMap.range ∧
      (finrank ℂ S.action.range : Cardinal) ≤ Algebra.trdeg ℚ (periodField F S.periods) := by
  have inc := p.inclusion ω identity dΦ tangent minimal
  exact ⟨inc.trans_eq tangent.symm, S.period_bound hp dC (inc.trans_eq (congrArg LinearMap.range form))⟩

end Periods.Transport
