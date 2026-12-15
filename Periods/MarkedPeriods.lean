import Periods.ParameterArcs
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Local comparisons, with arbitrary rational Betti bases

The de Rham frame stays fixed at each embedding. The comparison in
a local marking is represented by holomorphic functions of a tuple of
definition. These may be local extensions off the smooth locus. Their
derivatives on tangent vectors are computed by evaluation on the
parameter derivation. No connection matrix is required.
-/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Affine

variable {F : Ground} {ι : Type} {m : Type} {P : Sq m}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {x : B}

abbrev Fibers (F : Ground) (m : Type) := (F →+* ℂ) → Set (Sq m)

/-- Coordinates of one comparison on a parameter chart. The fiber
condition concerns a single embedding at a time. -/
structure Marked (F : Ground) (P : Sq m) (fiber : Fibers F m) where
  I : Type
  [finite : Fintype I]
  coeff : I → F
  C : (I → ℂ) → Sq m
  base : C (asComplex coeff) = P
  analytic : ∀ i j, AnalyticAt ℂ (fun z => C z i j) (asComplex coeff)
  recognized : ∀ᶠ y in 𝓝 (asComplex coeff), ∀ e : F →+* ℂ, (∀ i, e (coeff i) = y i) → C y ∈ fiber e

attribute [instance] Marked.finite

namespace Marked
variable {fiber : Fibers F m} (c : Marked F P fiber)

def change : Differential F m where
  toFun D := Matrix.of (fun i j => fderiv ℂ (fun z => c.C z i j) (asComplex c.coeff)
    (onTuple c.coeff D))
  map_add' := by intro D E; ext i j; simp
  map_smul' := by intro r D; ext i j; simp

def over (t : B → c.I → ℂ) : B → Sq m := c.C ∘ t

theorem chain (t : B → c.I → ℂ) (base : t x = asComplex c.coeff)
    (v : B) (D : AmbientDer) (dt : ∀ i, DifferentiableAt ℂ (fun z => t z i) x)
    (vel : ∀ i, fderiv ℂ (fun z => t z i) x v = D (c.coeff i : ℂ)) (i j : m) :
    fderiv ℂ (fun z => c.over t z i j) x v = c.change (restrictDer F D) i j := by
  let f := fun z => c.C z i j
  have hf : DifferentiableAt ℂ f (t x) := by rw [base]; exact (c.analytic i j).differentiableAt
  have ht : DifferentiableAt ℂ t x := differentiableAt_pi.mpr dt
  have h : fderiv ℂ t x v = onTuple c.coeff (restrictDer F D) := by
    rw [show fderiv ℂ t x = ContinuousLinearMap.pi (fun i =>
      fderiv ℂ (fun z => t z i) x) from fderiv_pi (φ := fun i z => t z i) dt]
    exact funext vel
  change fderiv ℂ (f ∘ t) x v = _
  rw [fderiv_comp x hf ht,ContinuousLinearMap.comp_apply,h,base]
  rfl

variable {D : AmbientDer} {p : Parameters F} (a : Arc p D)
  (s : c.I → p.index)

def onArc : ℂ → Sq m := c.over (fun z i => a.t z (s i))

theorem subTuple (h : ∀ i, p.b (s i) = c.coeff i) :
    (fun i => a.t 0 (s i)) = asComplex c.coeff := by
  funext i
  rw [a.base,asComplex,asComplex,h]

theorem arc_base (h : ∀ i, p.b (s i) = c.coeff i) : c.onArc a s 0 = P := by
  change c.C (fun i => a.t 0 (s i)) = _
  rw [c.subTuple a s h,c.base]

theorem arc_analytic (h : ∀ i, p.b (s i) = c.coeff i) (i j : m) :
    AnalyticAt ℂ (fun z => c.onArc a s z i j) 0 := by
  have an : AnalyticAt ℂ (fun z i => a.t z (s i)) 0 :=
    AnalyticAt.pi (f := fun i z => a.t z (s i)) fun i => a.analytic (s i)
  have hf : AnalyticAt ℂ (fun y => c.C y i j) (fun i => a.t 0 (s i)) := by
    rw [c.subTuple a s h]
    exact c.analytic i j
  exact hf.comp an

theorem arc_recognized (h : ∀ i, p.b (s i) = c.coeff i) :
    ∀ᶠ z in 𝓝 (0:ℂ), ∀ e : F →+* ℂ, (∀ i, e (p.b i) = a.t z i) → c.onArc a s z ∈ fiber e := by
  have an : AnalyticAt ℂ (fun z i => a.t z (s i)) 0 :=
    AnalyticAt.pi (f := fun i z => a.t z (s i)) fun i => a.analytic (s i)
  have ht := an.continuousAt.tendsto
  rw [c.subTuple a s h] at ht
  filter_upwards [ht.eventually c.recognized] with z hz
  exact fun e he => hz e (fun i => by rw [← h]; exact he (s i))

theorem arc_velocity (h : ∀ i, p.b (s i) = c.coeff i) :
    Velocity (c.onArc a s) (c.change (restrictDer F D)) := by
  let t := fun z i => a.t z (s i)
  let w := onTuple c.coeff (restrictDer F D)
  have dt : HasDerivAt t w 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have v := a.velocity (s i)
    rw [h] at v
    exact v
  intro i j
  have hf : HasFDerivAt (fun y => c.C y i j)
      (fderiv ℂ (fun y => c.C y i j) (asComplex c.coeff)) (t 0) := by
    rw [show t 0 = _ from c.subTuple a s h]
    exact (c.analytic i j).differentiableAt.hasFDerivAt
  exact hf.comp_hasDerivAt _ dt

end Marked
end Periods.Realization.Affine
