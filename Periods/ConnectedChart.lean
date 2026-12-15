import Periods.ExponentialGerm
import Periods.ComponentFiber

/-! # Connected analytic charts for the moving subgroups

The parameter space is a fixed space of all matrices. We retract it
linearly onto the moving Lie algebra and use the inverse image of a ball
under this projection. This avoids an estimate on projection norms. -/
noncomputable section
open Module Filter Topology NormedSpace
open scoped Matrix.Norms.Operator
namespace Periods.Transport.LogChart
open MatrixLocus HodgeWords

variable {m ι : Type} [Fintype m] [DecidableEq m]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {Y : ι → Sq m} {d : ℕ}
    {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}

/-- Retraction from a constant-rank image chart, extended by
projection. It is fixed before any algebraic subgroup is chosen. -/
structure Image (Φ : B → Sq m) (x : B) where
  r : Sq m → B
  base : r 1 = x
  regular : AnalyticAt ℂ r 1
  image : AnalyticAt ℂ (Φ ∘ r) 1

namespace Image
variable (c : Image Φ x)

theorem radius_exists :
    ∃ r : ℝ, 0 < r ∧ ∀ A : Sq m, ‖A‖ < r → AnalyticAt ℂ (Φ ∘ c.r) (exp A) := by
  have h : Tendsto (exp : Sq m → Sq m) (𝓝 0) (𝓝 1) := by
    have t := (exp_analytic (𝕂 := ℂ) (0 : Sq m)).continuousAt.tendsto
    rw [exp_zero] at t
    exact t
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp (h.eventually c.image.eventually_analyticAt)
  exact ⟨r,hr,fun A ha => e (by simpa using ha : A ∈ Metric.ball (0 : Sq m) r)⟩

def radius := c.radius_exists.choose
theorem pos : 0 < c.radius := c.radius_exists.choose_spec.1

def complement (L : Submodule ℂ (Sq m)) := L.exists_isCompl.choose
def proj (L : Submodule ℂ (Sq m)) : Sq m →L[ℂ] Sq m :=
  LinearMap.toContinuousLinearMap (L.projection (complement L) L.exists_isCompl.choose_spec)

omit [DecidableEq m] in
theorem proj_range (L : Submodule ℂ (Sq m)) :
    (proj L).toLinearMap.range = L := Submodule.range_projection L.exists_isCompl.choose_spec

omit [DecidableEq m] in
theorem proj_mem (L : Submodule ℂ (Sq m)) (A : Sq m) : proj L A ∈ L := by
  have h : proj L A ∈ (proj L).toLinearMap.range := ⟨A,rfl⟩
  rwa [proj_range] at h

omit [DecidableEq m] in
theorem fixed {L : Submodule ℂ (Sq m)} {A : Sq m} (h : A ∈ L) : proj L A = A :=
  Submodule.projection_apply_of_mem_left L.exists_isCompl.choose_spec h

def ψ (L : Submodule ℂ (Sq m)) := (exp : Sq m → Sq m) ∘ proj L

theorem dψ (L : Submodule ℂ (Sq m)) : HasFDerivAt (ψ L) (proj L) 0 := by
  have hd : HasFDerivAt exp (1 : Sq m →L[ℂ] Sq m) (proj L 0) := by
    rw [map_zero]
    exact hasFDerivAt_exp_zero
  exact hd.comp _ (proj L).hasFDerivAt

theorem analytic (L : Submodule ℂ (Sq m)) (z : Sq m) : AnalyticAt ℂ (ψ L) z :=
  (exp_analytic _).comp ((proj L).analyticAt z)

def chart (L : Submodule ℂ (Sq m)) : Chart (Sq m) B (Sq m) Φ x where
  ψ := ψ L
  lift := c.r ∘ ψ L
  base := by simp [ψ,c.base]
  U := proj L ⁻¹' Metric.ball (0 : Sq m) c.radius
  connected := ((convex_ball (0 : Sq m) c.radius).linear_preimage
    ((proj L).toLinearMap.restrictScalars ℝ)).isPreconnected
  neighborhood := (proj L).continuous.continuousAt.preimage_mem_nhds
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ c.pos)
  residual := by
    intro z hz
    have h : ‖proj L z‖ < c.radius := by simpa using hz
    have an : AnalyticAt ℂ (Φ ∘ c.r) (ψ L z) := c.radius_exists.choose_spec.2 _ h
    exact (an.comp (analytic L z)).sub (analytic L z)
  R := (fderiv ℂ c.r 1).comp (proj L)
  J := proj L
  dr := by
    have h : HasFDerivAt c.r (fderiv ℂ c.r 1) (ψ L 0) := by
      simp only [ψ,Function.comp_apply,map_zero,exp_zero]
      exact c.regular.differentiableAt.hasFDerivAt
    exact h.comp _ (dψ L)
  dψ := dψ L

def Short (d : ℕ) (A : Sq m) : Prop :=
  ∃ Z : Sq m, exp Z = A ∧ ‖Z‖ < c.radius ∧ d * ‖Z‖ ≤ 1

theorem near (d : ℕ) : ∀ᶠ A in 𝓝 (1 : Sq m), c.Short d A := short d _ c.pos

theorem logarithm (car : Carlson) (gen : Elimination.byDegree (groupRelations J) d)
    {Z : Sq m} (eq : exp Z = LinearMap.toMatrix' g.val) (small : d * ‖Z‖ ≤ 1)
    (hg : g ∈ J) : Z ∈ tangent (groupRelations J) := by
  apply tangent_log car gen _ small
  intro n f hf
  apply MatrixLocus.mem.mp hf
  refine ⟨g^n,J.pow_mem hg n,?_⟩
  rw [eq]
  change LinearMap.toMatrix' (↑(g^n) : End ℂ (m → ℂ)) = _
  rw [Units.val_pow_eq_pow_val]
  exact map_pow (LinearMap.toMatrixAlgEquiv' : End ℂ (m → ℂ) ≃ₐ[ℂ] Sq m) _ _

theorem all_equations (h : IsMarked J Y) (z : Sq m) :
    ∀ f ∈ groupRelations J, atMatrix (ψ (tangent (groupRelations J)) z) f = 0 := by
  rw [h.relations]
  exact exponentiate (Y := Y) (A := proj (Lie Y) z) (proj_mem _ _)

/-- Every local relation at the receiving point holds in the chart. -/
theorem germ (h : IsMarked J Y) {Z : Sq m}
    (hz : Z ∈ tangent (groupRelations J))
    (inc : ∀ᶠ A in 𝓝 (exp Z), (∀ f ∈ groupRelations J, atMatrix A f = 0) → Φ (c.r A) = A) :
    Φ ∘ (c.chart (tangent (groupRelations J))).lift =ᶠ[𝓝 Z]
      (c.chart (tangent (groupRelations J))).ψ := by
  have eq : ψ (tangent (groupRelations J)) Z = exp Z := by
    unfold ψ
    rw [Function.comp_apply,fixed hz]
  have t := (analytic (tangent (groupRelations J)) Z).continuousAt.tendsto
  rw [eq] at t
  show ∀ᶠ z in 𝓝 Z, Φ (c.r (ψ (tangent (groupRelations J)) z)) =
      ψ (tangent (groupRelations J)) z
  exact (t.eventually inc).mono fun z he => he (all_equations h z)

end Image
end Periods.Transport.LogChart
