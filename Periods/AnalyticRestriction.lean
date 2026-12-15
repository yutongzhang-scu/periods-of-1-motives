import Periods.ConnectedChart

/-! # From Taylor coefficients to the translated analytic germ

Analyticity is used in the form of convergent multivariate Taylor
expansions on one common neighborhood. In the image chart the
equations are normalized by left multiplication by the inverse of g.
Only the retraction in the fixed chart and smooth local coordinates
are needed, and the connected chart is constructed by exponentiation.
-/
noncomputable section
open Module Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace Periods.Transport.LogChart
open MatrixLocus HodgeWords PolynomialSpace Jets

variable {m ι : Type} [Fintype m] [DecidableEq m]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x y : B} {Y : ι → Sq m} {d : ℕ}
    {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
    {c : Image Φ x} {graph : Equations}

local notation "AutV" => (End ℂ (m → ℂ))ˣ

def value (g : AutV) : Sq m := LinearMap.toMatrix' g.val

theorem inverse (g : AutV) : value g⁻¹ * value g = 1 := by
  unfold value
  rw [← LinearMap.toMatrix'_mul]
  exact (congrArg LinearMap.toMatrix' g.inv_val).trans LinearMap.toMatrix'_one

def term {q : ℕ} (f : Series q) (v : Fin q → ℂ) (a : Multi q) :=
  MvPowerSeries.coeff a f * a.prod (fun j n => (v j)^n)

theorem zero_of_taylor {q : ℕ} {f : Series q} {v : Fin q → ℂ} {b : ℂ}
    (hz : f = 0) (ht : HasSum (term f v) b) : b = 0 := by
  subst f
  have zero : term (0 : Series q) v = fun _ => 0 := by ext; simp [term]
  rw [zero] at ht
  exact ht.unique hasSum_zero

/-- Smooth source and group completions together with the convergent
expansion of the image graph in the local coordinates of the group. -/
structure AnalyticData (c : Image Φ x) (J : Subgroup AutV) (g : AutV) (graph : Equations) where
  l : ℕ
  expansion : Pol m →ₐ[ℂ] Series l
  centered : ∀ f, MvPowerSeries.constantCoeff (expansion f) = atMatrix 1 f
  completed : Completion (groupRelations J) expansion
  equations : GraphData graph completed
  functions : graph.ι → Sq m → ℂ
  coords : Sq m → Fin (dimension (groupRelations J)) → ℂ
  taylor : ∀ᶠ A in 𝓝 (1 : Sq m), (∀ f ∈ groupRelations J, atMatrix A f = 0) →
    ∀ i, HasSum (term (completed.group (equations.graph i)) (coords A)) (functions i A)
  image : ∀ᶠ A in 𝓝 (value g), (∀ i, functions i (value g⁻¹ * A) = 0) → Φ (c.r A) = A

namespace AnalyticData
variable (p : AnalyticData c J g graph)

theorem translated (mark : IsMarked J Y) (hg : g ∈ J)
    (zero : ∀ i, graph.specialized (dimension (groupRelations J)) p.equations.ev i = 0) :
    ∀ᶠ A in 𝓝 (value g), (∀ f ∈ groupRelations J, atMatrix A f = 0) → Φ (c.r A) = A := by
  have cont : ContinuousAt (fun A => value g⁻¹ * A) (value g) := by fun_prop
  have t : Tendsto (fun A => value g⁻¹ * A) (𝓝 (value g)) (𝓝 1) := by
    have ht := cont.tendsto
    rw [inverse] at ht
    exact ht
  filter_upwards [t.eventually p.taylor,p.image] with A ht hi hA
  have hc : ∀ f ∈ groupRelations J, atMatrix (value g⁻¹ * A) f = 0 := by
    rw [mark.relations] at hA ⊢
    have e := J.inv_mem hg
    rw [mark.1,marked_mem] at e
    exact mul_satisfies (Y := Y) e hA
  apply hi
  intro i
  exact zero_of_taylor ((p.equations.restrict i).trans (zero i)) (ht hc i)

def localModel (car : Carlson) (mark : IsMarked J Y)
    (gen : Elimination.byDegree (groupRelations J) d)
    (short : c.Short d (value g)) (point : Φ y = value g) :
    LocalModel (Sq m) Φ x y J g graph := by
  let Z := short.choose
  have he : exp Z = value g := short.choose_spec.1
  have mem (h : g ∈ J) : Z ∈ tangent (groupRelations J) :=
    Image.logarithm car gen he short.choose_spec.2.2 h
  exact {
    sourceDim := p.l
    expansion := p.expansion
    centered := p.centered
    completed := p.completed
    equations := p.equations
    chart := fun _ => c.chart (tangent (groupRelations J))
    tangent := fun _ => (Image.proj_range _).symm
    z := Z
    inside := by
      intro h
      change Image.proj (tangent (groupRelations J)) Z ∈ Metric.ball (0 : Sq m) c.radius
      rw [Image.fixed (mem h),Metric.mem_ball,dist_zero_right]
      exact short.choose_spec.2.1
    marked := by
      intro h
      change exp (Image.proj (tangent (groupRelations J)) Z) = Φ y
      rw [Image.fixed (mem h),he,point]
    graphCriterion := by
      intro h van
      apply c.germ mark (mem h)
      rw [he]
      exact p.translated mark h van }

end AnalyticData
end Periods.Transport.LogChart
