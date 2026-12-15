import Periods.ParameterTuple

/-! # Restricting a finite tuple of definition along an analytic arc

Only the pointwise Betti functor at each field embedding will be used.
An arc in the rational locus of the tuple admits an embedding at every
point outside a countable family of proper analytic subsets. At the
marked point its velocity is prescribed by an ambient derivation.
-/
noncomputable section
open Matrix Filter Topology MvPolynomial
namespace Periods.Realization.Affine
open Branch
variable {F : Ground} {p : Parameters F} {D : AmbientDer}

/-- The differential data are first-order conditions on the original
tuple, including the entries of the chosen de Rham maps. -/
structure Arc (p : Parameters F) (D : AmbientDer) where
  t : ℂ → p.index → ℂ
  base : t 0 = asComplex p.b
  analytic : ∀ i, AnalyticAt ℂ (fun z => t z i) 0
  velocity : ∀ i, HasDerivAt (fun z => t z i) (D (p.b i : ℂ)) 0
  locus : ∀ᶠ z in 𝓝 0, p.InLocus (t z)

namespace Arc
variable (a : Arc p D)

def Bad (p : Parameters F) :=
  {g : MvPolynomial p.index ℚ // aeval (asComplex p.b) g ≠ 0}

instance : Countable (Bad p) := by
  have : Countable (MvPolynomial p.index ℚ) := Cardinal.mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans
      (sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  unfold Bad
  infer_instance

def bad (g : Bad p) (z : ℂ) : ℂ := aeval (a.t z) g.val

theorem good (g : Bad p) : a.bad g 0 ≠ 0 := by
  rw [bad,a.base]
  exact g.property

theorem hol {U : Set ℂ} (h : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun y => a.t y i) z)
    (g : Bad p) : AnalyticOnNhd ℂ (a.bad g) U := by
  intro z hz
  suffices ∀ f : MvPolynomial p.index ℚ, AnalyticAt ℂ (fun y => aeval (a.t y) f) z from this _
  intro f
  induction f using MvPolynomial.induction_on with
  | C c => simp only [aeval_C]; exact analyticAt_const
  | add u v hu hv => simp only [map_add]; exact hu.add hv
  | mul_X u i hu => simp only [map_mul,aeval_X]; exact hu.mul (h z hz i)

theorem at_generic {U : Set ℂ} (locus : ∀ z ∈ U, p.InLocus (a.t z))
    {z : ℂ} (hz : Outside U a.bad z) :
    ∃ e : F →+* ℂ, ∀ i, e (p.b i) = a.t z i :=
  p.extends_to_embedding _ (locus z hz.1) fun g hg => hz.2 ⟨g,hg⟩

theorem open_near {W : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ), W z) :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ 0 ∈ U ∧
      (∀ z ∈ U, W z) ∧ (∀ z ∈ U, p.InLocus (a.t z)) ∧
      (∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun y => a.t y i) z) := by
  have q : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i, AnalyticAt ℂ (fun y => a.t y i) z :=
    eventually_all.mpr fun i => (a.analytic i).eventually_analyticAt
  obtain ⟨r,pos,sub⟩ := Metric.mem_nhds_iff.mp (h.and (a.locus.and q))
  exact ⟨_,Metric.isOpen_ball,(convex_ball _ r).isPreconnected,Metric.mem_ball_self pos,
    fun _ hz => (sub hz).1,fun _ hz => (sub hz).2.1,fun _ hz => (sub hz).2.2⟩

variable {m n : Type}

def read (s : m → n → p.index) (z : ℂ) : Matrix m n ℂ :=
  Matrix.of (fun i j => a.t z (s i j))

theorem read_hol {U : Set ℂ} (h : ∀ z ∈ U, ∀ i, AnalyticAt ℂ (fun y => a.t y i) z)
    (s : m → n → p.index) : Hol U (a.read s) :=
  fun i j z hz => h z hz (s i j)

theorem read_base {s : m → n → p.index} {M : Matrix m n F}
    (h : ∀ i j, p.b (s i j) = M i j) : a.read s 0 = deRham M := by
  ext i j
  change a.t 0 (s i j) = (M i j : ℂ)
  rw [a.base,asComplex,h]

theorem read_velocity {s : m → n → p.index} {M : Matrix m n F}
    (h : ∀ i j, p.b (s i j) = M i j) : Velocity (a.read s) (δ (deRham M) D) := by
  intro i j
  have u := a.velocity (s i j)
  rw [h] at u
  exact u

theorem read_fiber {s : m → n → p.index} {M : Matrix m n F}
    (h : ∀ i j, p.b (s i j) = M i j)
    {e : F →+* ℂ} {z : ℂ} (hz : ∀ i, e (p.b i) = a.t z i) :
    a.read s z = M.map e := by
  ext i j
  change a.t z (s i j) = e (M i j)
  rw [← hz,h]

end Arc
end Periods.Realization.Affine
