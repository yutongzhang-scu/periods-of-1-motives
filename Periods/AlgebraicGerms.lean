import Periods.SimpleRootArc
import Mathlib.FieldTheory.PrimitiveElement

/-! # Extending the prescribed arc across a finite extension

A primitive element is a simple root. The bivariate analytic equation
is obtained from representatives of polynomial coefficients as germs.
The condition on the derivative follows from the Leibniz rule, before
applying the analytic implicit function construction.
-/
noncomputable section
open Filter Topology Polynomial
namespace Periods.Realization.ArcLift

variable {K : Type} [Field K] [Algebra K ℂ] [Algebra K R] {D : AmbientDer}

def Compatible (K : Type) [Field K] [Algebra K ℂ] [Algebra K R] (D : AmbientDer) : Prop :=
  ∀ c : K, Jet D (algebraMap K ℂ c) (algebraMap K R c)

theorem polynomial_jet (k : Compatible K D) {x : ℂ} {v : R} (h : Jet D x v)
    (p : K[X]) : Jet D (aeval x p) (aeval v p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [aeval_C,aeval_C]
    exact k a
  | add p q hp hq => rw [map_add,map_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul (aeval x),map_mul (aeval v),aeval_X,aeval_X]
    exact ih.mul h

theorem representative (k : Compatible K D) (p : K[X]) (x : ℂ) :
    ∃ f : Pair → ℂ, AnalyticAt ℂ f (0,x) ∧ (∀ w, f (0,w) = aeval w p) ∧
      ∀ g : ℂ → ℂ, germ (fun z => f (z,g z)) = aeval (germ g) p := by
  induction p using Polynomial.induction_on with
  | C c =>
    obtain ⟨a,ha,an,val,_⟩ := k c
    refine ⟨fun y => a y.1,an.comp (f := Prod.fst) ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _),
      fun w => ?_,fun g => ?_⟩
    · rw [aeval_C]; exact val
    · rw [aeval_C]; exact ha
  | add p q hp hq =>
    obtain ⟨a,aa,ba,ga⟩ := hp
    obtain ⟨b,ab,bb,gb⟩ := hq
    refine ⟨fun y => a y + b y,aa.add ab,fun w => ?_,fun g => ?_⟩
    · simp only [map_add,ba,bb]
    · rw [map_add,← ga,← gb,← map_add]; rfl
  | monomial n c ih =>
    obtain ⟨a,aa,ba,ga⟩ := ih
    refine ⟨fun y => a y * y.2,aa.mul ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _),
      fun w => ?_,fun g => ?_⟩
    · rw [pow_succ,← mul_assoc,map_mul,aeval_X]; exact congrArg (· * w) (ba w)
    · rw [pow_succ,← mul_assoc,map_mul,aeval_X,← ga,← map_mul]; rfl

theorem root (k : Compatible K D) {p : K[X]} (sep : p.Separable)
    (x : ℂ) (hx : aeval x p = 0) :
    ∃ v : R, Jet D x v ∧ aeval v p = 0 := by
  obtain ⟨f,hf,at0,rep⟩ := representative k p x
  have vert : HasDerivAt (fun w => f (0,w)) (aeval x (derivative p)) x := by
    simp_rw [at0]
    exact p.hasDerivAt_aeval x
  have first : HasDerivAt (fun z => f (z,x+z*D x)) 0 0 := by
    obtain ⟨g,hg,_,_,dg⟩ := polynomial_jet k (Jet.linear D x) p
    rw [hx,map_zero] at dg
    exact dg.congr_of_eventuallyEq (same.mp ((rep (fun z => x+z*D x)).trans hg.symm))
  obtain ⟨g,ag,bg,dg,hg⟩ := implicit_root hf ((at0 x).trans hx) vert
    (sep.aeval_derivative_ne_zero hx) first
  refine ⟨germ g,⟨g,rfl,ag,bg,dg⟩,?_⟩
  rw [← rep,← map_zero germ]
  exact same.mpr hg

variable {E : Type} [Field E] [Algebra K E] [Algebra E ℂ] [IsScalarTower K E ℂ]

theorem finite_extension [FiniteDimensional K E] [Algebra.IsSeparable K E]
    (k : Compatible K D) :
    ∃ φ : E →+* R, ∀ y, Jet D (algebraMap E ℂ y) (φ y) := by
  let b := Field.powerBasisOfFiniteOfSeparable K E
  have hx : aeval (algebraMap E ℂ b.gen) (minpoly K b.gen) = 0 := by
    rw [aeval_algebraMap_apply,minpoly.aeval,map_zero]
  obtain ⟨v,h,eq⟩ := root k (Algebra.IsSeparable.isSeparable K b.gen) _ hx
  refine ⟨(b.lift v eq).toRingHom,fun y => ?_⟩
  obtain ⟨p,rfl⟩ := b.exists_eq_aeval' y
  change Jet D _ (b.lift v eq (aeval b.gen p))
  rw [← aeval_algebraMap_apply,← Polynomial.aeval_algHom_apply,b.lift_gen]
  exact polynomial_jet k h p

end Periods.Realization.ArcLift
