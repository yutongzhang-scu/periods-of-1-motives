import Periods.SmoothCoordinates

/-! # Descent through the graph of a subquotient

Fix a retraction of the de Rham inclusion over the defining field.
Only the two outer comparisons occur in an analytic identity. The
derivative of the extension matrix cancels, and no realization of
the middle term on an open subset is needed.
-/
noncomputable section
open Filter Topology Matrix
namespace Periods.Realization.Diagram

variable {m r j n : Type} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n] {F : Ground}
  {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}
  (p : Diagram F T L Q j)

omit [DecidableEq m] in
theorem composite {R : Matrix n r F} (h : R * p.a = p.t) :
    deRham R * T.matrix * betti p.b = Q * betti p.q := by
  rw [Matrix.mul_assoc,p.compIn,← Matrix.mul_assoc,← dmul,h,p.compOut]

variable {a : Differential F m} {b : Differential F n} {R : Matrix n r F}

/-- The moving identity for one chosen extension of the epimorphism.
No compatibility of the retraction with a connection is required. -/
def GraphDerivative (R : Matrix n r F) (a : Differential F m) (b : Differential F n) : Prop :=
  ∀ D : AmbientDer,
    (δ (deRham R) D * T.matrix + deRham R * tensorChange T (a (restrictDer F D))) *
      betti p.b = b (restrictDer F D) * betti p.q

theorem graph_difference (ext : R * p.a = p.t)
    (h : p.GraphDerivative R a b) (hp : IsUnit P.det)
    (D : AmbientDer) (X : L) (hx : theta F P a D = X.val) :
    theta F Q b D = p.onQuot X := by
  obtain ⟨s,hs⟩ := lift p.q p.onto
  have right : betti p.q * betti s = 1 := by rw [← bmul,hs,bone]
  have hh := congrArg (fun M => δ M D) (p.composite ext)
  have hb : δ (betti p.b) D = 0 := δ_rational _ _
  have hq : δ (betti p.q) D = 0 := δ_rational _ _
  simp only [δ_mul,hb,hq,Matrix.mul_zero,add_zero] at hh
  have hc := tensor_difference T D hp a
  rw [hx] at hc
  have eq : (δ Q D - b (restrictDer F D)) * betti p.q = (Q * p.onQuot X) * betti p.q := by
    rw [Matrix.sub_mul,← hh,← h D,← Matrix.sub_mul,add_sub_add_left_eq_sub,← Matrix.mul_sub,
      hc,Matrix.mul_assoc (deRham R),Matrix.mul_assoc T.matrix,p.equivIn,
      ← Matrix.mul_assoc T.matrix,← Matrix.mul_assoc (deRham R),
      ← Matrix.mul_assoc (deRham R),p.composite ext,Matrix.mul_assoc,p.equivOut,
      Matrix.mul_assoc]
  have e := congrArg (fun M : Matrix n j ℂ => M * betti s) eq
  rw [Matrix.mul_assoc,right,Matrix.mul_one,Matrix.mul_assoc,right,Matrix.mul_one] at e
  change Q⁻¹ * (δ Q D - b (restrictDer F D)) = _
  rw [e,Matrix.nonsing_inv_mul_cancel_left _ _ p.iso]

theorem graph_descend (ext : R * p.a = p.t)
    (h : p.GraphDerivative R a b) (hp : IsUnit P.det)
    (inc : L ≤ (theta F P a).range) :
    p.onQuot.range ≤ (theta F Q b).range := by
  rintro _ ⟨X,rfl⟩
  obtain ⟨D,hD⟩ := inc X.property
  exact ⟨D,p.graph_difference ext h hp D X hD⟩

omit [DecidableEq m] in
/-- At the base, any other basis of the de Rham subobject gives
the same graph after a constant change of columns. -/
theorem columns {e : Matrix j r F}
    {c : Matrix r j ℚ} {d : Matrix n j ℚ}
    (mono : Function.Injective c.mulVecLin)
    (onSub : T.matrix * betti c = deRham (p.a*e) * (T.matrix * betti c))
    (onGraph : Q * betti d = deRham (p.t*e) * (T.matrix * betti c)) :
    ∃ Y : Sq j, betti c * Y = betti p.b ∧ betti d * Y = betti p.q := by
  let H := deRham e * (T.matrix * betti c)
  have hin : deRham p.a * H = T.matrix * betti c := by
    unfold H
    rw [← Matrix.mul_assoc,← dmul]
    exact onSub.symm
  have hout : deRham p.t * H = Q * betti d := by
    unfold H
    rw [← Matrix.mul_assoc,← dmul]
    exact onGraph.symm
  obtain ⟨l,hl⟩ := retract c mono
  have hu : IsUnit H.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := betti l * T.matrix⁻¹ * deRham p.a)
    rw [Matrix.mul_assoc,hin,Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ T.unit,
      ← bmul,hl,bone]
  let Y := H⁻¹ * p.U
  have hY : H * Y = p.U := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  refine ⟨Y,?_,?_⟩
  · have h : T.matrix * (betti c * Y) = T.matrix * betti p.b := by
      rw [← Matrix.mul_assoc,← hin,Matrix.mul_assoc,hY,p.compIn]
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ T.unit] using
      congrArg (fun M : Matrix r j ℂ => T.matrix⁻¹ * M) h
  · have h : Q * (betti d * Y) = Q * betti p.q := by
      rw [← Matrix.mul_assoc,← hout,Matrix.mul_assoc,hY,p.compOut]
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ p.iso] using
      congrArg (fun M : Matrix n j ℂ => Q⁻¹ * M) h

end Periods.Realization.Diagram
