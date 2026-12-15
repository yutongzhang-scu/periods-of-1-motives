import Periods.AnalyticWords

/-! # Passage from a generator to any marked tensor subquotient

The input at an individual embedding is exactness and functorial
comparison over the original de Rham field with arbitrary rational
bases. No common choice of marking, smooth model, arc, or compatibility
of derivatives is assumed.
-/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Affine

variable {F k : Ground} {m n r j : Type} [Fintype m] [DecidableEq m]
    [Fintype r] [DecidableEq r] [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]
    {P : Sq m} {Q : Sq n} {T : Tensor P r}
    {L : Submodule ℂ (Sq m)} {fiber : Fibers F m} {target : Fibers F n}

namespace Operation
variable (o : Operation T) (C : Marked F P fiber)

/-- The paired choice of Betti basis on all occurrences in a word. -/
def fibers (o : Operation T) (fiber : Fibers F m) : Fibers F r :=
  fun e => o.act '' fiber e

def onMarked : Marked F T.matrix (o.fibers fiber) where
  I := C.I
  coeff := C.coeff
  C := o.act ∘ C.C
  base := by rw [Function.comp_apply,C.base,o.base]
  analytic := o.analytic C.base C.analytic
  recognized := by
    filter_upwards [C.recognized] with y hy
    exact fun e he => ⟨_,hy e he,rfl⟩

theorem onMarked_change (hp : IsUnit P.det) (D : Derivation ℚ F ℂ) :
    (o.onMarked C).change D = tensorChange T (C.change D) := by
  let x := asComplex C.coeff
  let v := onTuple C.coeff D
  let b := Branch.line x v
  have hb : b 0 = x := Branch.line_zero _ _
  have a : AnalyticAt ℂ b 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have ac : At (C.C ∘ b) 0 := by
    intro i l
    have t : AnalyticAt ℂ (fun y => C.C y i l) (b 0) := by rw [hb]; exact C.analytic i l
    exact t.comp a
  have vel {q : Type} {H : Sq q} {f : Fibers F q}
      (g : Marked F H f) :
      Velocity (g.C ∘ Branch.line (asComplex g.coeff) (onTuple g.coeff D)) (g.change D) := by
    intro i l
    have d := (g.analytic i l).differentiableAt.hasFDerivAt
    have t : HasFDerivAt (fun z => g.C z i l)
        (fderiv ℂ (fun z => g.C z i l) (asComplex g.coeff))
        (Branch.line (asComplex g.coeff) (onTuple g.coeff D) 0) := by
      rw [Branch.line_zero]; exact d
    exact t.comp_hasDerivAt _ (Branch.line_deriv _ _)
  have base : (C.C ∘ b) 0 = P := by rw [Function.comp_apply,hb]; exact C.base
  have s : Velocity (C.C ∘ b) (P * (P⁻¹ * C.change D)) := by
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hp]
    exact vel C
  exact (vel (o.onMarked C)).unique (o.speed base ac s) EventuallyEq.rfl

end Operation

def accessible (C : Marked F P fiber) := (theta F P C.change).range

theorem descend_marked [FinTrdeg ℚ F] (f : Diagram F T L Q j) (o : Operation T)
    (C : Marked F P fiber) (G : Marked F Q target) (hp : IsUnit P.det)
    (functorial : AtEmbeddings f (o.fibers fiber) target)
    (inc : L ≤ accessible C) :
    f.onQuot.range ≤ accessible G :=
  descend f (o.onMarked C) G (ArcLift.arcs F) functorial hp C.change
    (fun _ => o.onMarked_change C hp _) inc

namespace Chart
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {x : B}
    {ι : Type} {b : ι → F} (p : Chart k (tuple b P) x)
    (C : Marked F P fiber) (s : C.I → ι)

def analyticMatrix (z : B) : Sq m := C.C (fun i => p.t z (.inl (s i)))

def ratio (z : B) : Sq m := (p.analyticMatrix C s z)⁻¹ * p.matrix z

omit [Fintype m] [DecidableEq m] in
theorem parameters_base (hb : ∀ i, b (s i) = C.coeff i) :
    (fun i => p.t x (.inl (s i))) = asComplex C.coeff := by
  funext i
  rw [p.value,asComplex,← hb]; rfl

omit [Fintype m] [DecidableEq m] in
theorem analytic_base (hb : ∀ i, b (s i) = C.coeff i) : p.analyticMatrix C s x = P := by
  rw [analyticMatrix,p.parameters_base C s hb,C.base]

omit [DecidableEq m] in
theorem analytic_regular (hb : ∀ i, b (s i) = C.coeff i) :
    DifferentiableAt ℂ (p.analyticMatrix C s) x := by
  let t := fun z i => p.t z (.inl (s i))
  have a : At C.C (t x) := by rw [show t x = _ from p.parameters_base C s hb]; exact C.analytic
  have d : DifferentiableAt ℂ t x := differentiableAt_pi.mpr (fun i => p.regular (.inl (s i)))
  exact a.matrix.differentiableAt.comp _ d

variable [Algebra.IsAlgebraic ℚ k]

omit [DecidableEq m] in
theorem comparison_derivative (hb : ∀ i, b (s i) = C.coeff i) (D : AmbientDer) :
    fderiv ℂ (p.analyticMatrix C s) x (p.lift D) = C.change (restrictDer F D) := by
  ext i l
  rw [matrix_entry (p.analytic_regular C s hb)]
  exact C.chain (fun z i => p.t z (.inl (s i))) (p.parameters_base C s hb) _ D
    (fun i => p.regular (.inl (s i))) (fun i => by rw [← hb]; exact p.parameter D _) i l

theorem derivative (hp : IsUnit P.det) (hb : ∀ i, b (s i) = C.coeff i) (D : AmbientDer) :
    fderiv ℂ (p.ratio C s) x (p.lift D) = theta F P C.change D := by
  have u : IsUnit (p.analyticMatrix C s x).det := by rw [p.analytic_base C s hb]; exact hp
  obtain ⟨reg,eq⟩ := Affine.ratio (p.analytic_regular C s hb) p.matrix_regular u
  have id : p.ratio C s x = 1 := by
    rw [ratio,p.analytic_base C s hb,p.matrix_base,Matrix.nonsing_inv_mul _ hp]
  have e := ((p.analytic_regular C s hb).hasFDerivAt.mul' reg.hasFDerivAt).unique
    (p.matrix_regular.hasFDerivAt.congr_of_eventuallyEq eq)
  have h : p.analyticMatrix C s x * fderiv ℂ (p.ratio C s) x (p.lift D) +
      fderiv ℂ (p.analyticMatrix C s) x (p.lift D) * p.ratio C s x =
      fderiv ℂ p.matrix x (p.lift D) := DFunLike.congr_fun e _
  rw [p.analytic_base C s hb,id,Matrix.mul_one,p.comparison_derivative C s hb,p.matrix_generic] at h
  change _ = P⁻¹ * (δ P D - C.change (restrictDer F D))
  rw [← h,add_sub_cancel_right,Matrix.nonsing_inv_mul_cancel_left _ _ hp]

theorem directions (hp : IsUnit P.det) (hb : ∀ i, b (s i) = C.coeff i) :
    (fderiv ℂ (p.ratio C s) x).toLinearMap.range = accessible C := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    obtain ⟨D,rfl⟩ := p.onto v
    exact ⟨D,(p.derivative C s hp hb D).symm⟩
  · rintro _ ⟨D,rfl⟩
    exact ⟨p.lift D,p.derivative C s hp hb D⟩

end Chart
end Periods.Realization.Affine
