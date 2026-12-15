import Periods.ArcGraph
import Mathlib.Topology.Germ
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-! # Rational functions on a prescribed tangent arc

Realize the transcendence variables by affine functions of one
complex variable. The resulting map on polynomials extends to their
field of fractions in the ring of germs at zero, since all nonzero
denominators have nonzero value at the center.
-/
noncomputable section
open Filter Topology MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Periods.Realization.ArcLift

abbrev R := Germ (𝓝 (0 : ℂ)) ℂ

def germ : (ℂ → ℂ) →+* R := Germ.coeRingHom _
def value : R →+* ℂ := Germ.valueRingHom

theorem same {f g : ℂ → ℂ} : germ f = germ g ↔ f =ᶠ[𝓝 0] g := Germ.coe_eq

/-- A germ together with its value and prescribed first derivative. -/
def Jet (D : AmbientDer) (x : ℂ) (v : R) : Prop :=
  ∃ f : ℂ → ℂ, germ f = v ∧ AnalyticAt ℂ f 0 ∧ f 0 = x ∧ HasDerivAt f (D x) 0

variable {D : AmbientDer} {x y : ℂ} {u v : R}

namespace Jet

theorem base (h : Jet D x u) : value u = x := by
  obtain ⟨f,rfl,_,h,_⟩ := h
  exact h

theorem linear (D : AmbientDer) (x : ℂ) :
    Jet D x (germ fun z => x + z * D x) := by
  refine ⟨_,rfl,analyticAt_const.add (analyticAt_id.mul analyticAt_const),by simp,?_⟩
  simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (D x)).const_add x)

theorem rational (D : AmbientDer) (x : ℚ) :
    Jet D (algebraMap ℚ ℂ x) (germ fun _ => algebraMap ℚ ℂ x) := by
  refine ⟨_,rfl,analyticAt_const,rfl,?_⟩
  rw [D.map_algebraMap]
  exact hasDerivAt_const _ _

theorem zero : Jet D 0 0 := by
  exact ⟨0,map_zero _,analyticAt_const,rfl,by rw [map_zero]; exact hasDerivAt_const _ _⟩

theorem one : Jet D 1 1 := by
  exact ⟨1,map_one _,analyticAt_const,rfl,by rw [D.map_one_eq_zero]; exact hasDerivAt_const _ _⟩

theorem add (h : Jet D x u) (k : Jet D y v) : Jet D (x+y) (u+v) := by
  obtain ⟨f,rfl,a,rfl,hf⟩ := h
  obtain ⟨g,rfl,b,rfl,hg⟩ := k
  exact ⟨f+g,map_add _ _ _,a.add b,rfl,by rw [map_add]; exact hf.add hg⟩

theorem mul (h : Jet D x u) (k : Jet D y v) : Jet D (x*y) (u*v) := by
  obtain ⟨f,rfl,a,rfl,hf⟩ := h
  obtain ⟨g,rfl,b,rfl,hg⟩ := k
  refine ⟨f*g,map_mul _ _ _,a.mul b,rfl,?_⟩
  rw [D.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm (g 0)]
  exact hf.mul hg

theorem unit (h : Jet D x u) (hx : x ≠ 0) : IsUnit u := by
  obtain ⟨f,rfl,a,rfl,_⟩ := h
  refine ⟨⟨germ f,germ f⁻¹,?_,?_⟩,rfl⟩
  · rw [← map_mul,← map_one germ]
    exact same.mpr ((a.continuousAt.eventually_ne hx).mono fun z hz => mul_inv_cancel₀ hz)
  rw [mul_comm]
  rw [← map_mul,← map_one germ]
  exact same.mpr ((a.continuousAt.eventually_ne hx).mono fun z hz => mul_inv_cancel₀ hz)

theorem inv (h : Jet D x u) (hx : x ≠ 0) (hu : u * v = 1) : Jet D x⁻¹ v := by
  obtain ⟨f,rfl,a,rfl,hf⟩ := h
  have eq : germ f * germ f⁻¹ = 1 := by
    rw [← map_mul,← map_one germ]
    exact same.mpr ((a.continuousAt.eventually_ne hx).mono fun z hz => mul_inv_cancel₀ hz)
  have e : D (f 0)⁻¹ = -D (f 0) / f 0 ^ 2 := by
    have t := D.leibniz (f 0) (f 0)⁻¹
    rw [mul_inv_cancel₀ hx,D.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at t
    field_simp at t ⊢
    linear_combination -t
  refine ⟨f⁻¹,?_,a.inv hx,rfl,by rw [e]; exact hf.inv hx⟩
  rw [← one_mul (germ f⁻¹),← hu,mul_right_comm,eq,one_mul]

end Jet

variable {K : Ground} {ι : Type} {b : ι → K}

def move (D : AmbientDer) (b : ι → K) : MvPolynomial ι ℚ →+* R :=
  eval₂Hom (germ.comp (Pi.constRingHom ℂ ℂ |>.comp (algebraMap ℚ ℂ)))
    (fun i => germ fun z => (b i : ℂ) + z * D (b i : ℂ))

theorem moved (D : AmbientDer) (p : MvPolynomial ι ℚ) :
    Jet D (aeval b p : K) (move D b p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,move,eval₂Hom_C]
    exact Jet.rational D c
  | add u v h k => rw [map_add,map_add]; exact h.add k
  | mul_X u i h =>
    rw [map_mul,aeval_X,map_mul]
    apply h.mul
    rw [move,eval₂Hom_X']
    exact Jet.linear _ _

theorem fractions (D : AmbientDer) (hb : AlgebraicIndependent ℚ b) :
    ∃ φ : (IntermediateField.adjoin ℚ (Set.range b)) →+* R, ∀ z, Jet D (z.val : ℂ) (φ z) := by
  let A := Algebra.adjoin ℚ (Set.range b)
  let L := IntermediateField.adjoin ℚ (Set.range b)
  let ψ : A →+* R := (move D b).comp hb.repr.toRingHom
  have fit (x : A) : Jet D (x.val : ℂ) (ψ x) := by
    have t := moved (b := b) D (hb.repr x)
    rw [hb.aeval_repr] at t
    exact t
  have unit (y : nonZeroDivisors A) : IsUnit (ψ y.val) := by
    apply (fit y.val).unit
    exact fun h => (nonZeroDivisors.ne_zero y.property) (Subtype.ext (Subtype.ext h))
  let φ : L →+* R := IsLocalization.lift unit
  refine ⟨φ,fun z => ?_⟩
  have eq (x : A) : φ (algebraMap A L x) = ψ x := IsLocalization.lift_eq unit x
  obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective A z
  have nz : (y.val : ℂ) ≠ 0 :=
    fun h => (nonZeroDivisors.ne_zero hy) (Subtype.ext (Subtype.ext h))
  have nL : algebraMap A L y ≠ 0 := fun h => nz (congrArg (fun t : L => (t.val : ℂ)) h)
  rw [div_eq_mul_inv,map_mul,eq]
  refine (fit x).mul ((fit y).inv nz ?_)
  rw [← eq,← map_mul,mul_inv_cancel₀ nL,map_one]

end Periods.Realization.ArcLift
