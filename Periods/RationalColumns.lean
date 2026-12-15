import Periods.GeometricRealizations

/-! # Transporting just the subobject

Injectivity of the rational column array and invertibility of the
ambient comparison imply that the columns span the entire de Rham
subspace. A second rational column array in that subspace can be
rewritten using a rational left splitting.
-/
noncomputable section
open Matrix Filter Topology
namespace Periods.Realization.Affine
open Branch
variable {m n r j : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] [Fintype j] [DecidableEq j]
  {A : Sq r} {a : Matrix r j ℂ} {e : Matrix j r ℂ} {b c : Matrix r j ℚ}

theorem span_columns (unit : IsUnit A.det) (mono : Function.Injective c.mulVecLin)
    (onSub : A * betti c = (a*e) * (A * betti c))
    (incl : A * betti b = (a*e) * (A * betti b)) :
    ∃ u : Matrix j j ℚ, betti c * betti u = betti b := by
  obtain ⟨l,hl⟩ := retract c mono
  let H := e * (A * betti c)
  have hin : a * H = A * betti c := by rw [← Matrix.mul_assoc]; exact onSub.symm
  have hu : IsUnit H.det := by
    apply Matrix.isUnit_det_of_left_inverse (B := betti l * A⁻¹ * a)
    rw [Matrix.mul_assoc,hin,Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ unit,
      ← bmul,hl,bone]
  let Y := H⁻¹ * (e * (A * betti b))
  have hY : H * Y = e * (A * betti b) := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  have h : A * (betti c * Y) = A * betti b := by
    rw [← Matrix.mul_assoc,← hin,Matrix.mul_assoc,hY,← Matrix.mul_assoc,← incl]
  have t := congrArg (fun M : Matrix r j ℂ => A⁻¹ * M) h
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ unit] at t
  exact ⟨l*b,by rw [bmul,← t,← Matrix.mul_assoc (betti l),← bmul,hl,bone,Matrix.one_mul]⟩

theorem rebase_of_invertible {P Q : Sq n} {g : Matrix n n ℚ}
    (hq : IsUnit Q.det) (eq : Q = P * betti g) : Rebase P Q := by
  have u : IsUnit g.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hg
    apply hq.ne_zero
    have h : (algebraMap ℚ ℂ) g.det = (betti g).det := (algebraMap ℚ ℂ).map_det g
    rw [eq,Matrix.det_mul,← h,hg,map_zero,mul_zero]
  exact ⟨g,g⁻¹,Matrix.mul_nonsing_inv _ u,Matrix.nonsing_inv_mul _ u,eq⟩

theorem quotient_frame {A : Sq r} {a : Matrix r j ℂ} {e : Matrix j r ℂ}
    {Q : Sq n} {R : Matrix n r ℂ} {c : Matrix r j ℚ} {d : Matrix n j ℚ}
    (unit : IsUnit A.det) (mono : Function.Injective c.mulVecLin)
    (onSub : A * betti c = (a*e) * (A * betti c))
    (incl : A * betti b = (a*e) * (A * betti b))
    (out : Q * betti d = R * (A * betti c)) (s : Matrix j n ℚ)
    (hq : IsUnit (R * A * betti (b*s)).det) : Rebase Q (R * A * betti (b*s)) := by
  obtain ⟨u,hu⟩ := span_columns unit mono onSub incl
  apply rebase_of_invertible (g := d * (u*s)) hq
  rw [bmul,bmul,bmul,← Matrix.mul_assoc Q,out,← Matrix.mul_assoc R A,
    Matrix.mul_assoc (R * A) (betti c),← Matrix.mul_assoc (betti c),hu]

variable {B σ : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [BaireSpace B] [Countable σ] {U : Set B} {x : B} {f h : B → Sq r}

omit [DecidableEq m] [DecidableEq n] in
theorem common_subobject (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (bad : σ → B → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (bad i) U)
    (good : ∀ i, bad i x ≠ 0) (ac : Hol U f) (ec : Hol U h)
    (unit : IsUnit (f x).det) (base : h x = a*e)
    (incl : f x * betti b = h x * (f x * betti b))
    (fibers : ∀ z, Outside U bad z → ∃ c : Matrix r j ℚ,
      Function.Injective c.mulVecLin ∧ f z * betti c = h z * (f z * betti c)) :
    ∀ z ∈ U, f z * betti b = h z * (f z * betti b) := by
  have u : Hol U (fun _ => (0 : Sq r)) := Hol.const _ _
  obtain ⟨c,d,mono,H⟩ := shared_graph (j := j) ho hc hx bad ha good ac u ec u (by
    intro z hz
    obtain ⟨c,mono,eq⟩ := fibers z hz
    exact ⟨c,0,mono,eq,by rw [Matrix.zero_mul,Matrix.zero_mul]⟩)
  have eq := (H x hx).1
  rw [base] at eq incl
  obtain ⟨l,hl⟩ := span_columns unit mono eq incl
  intro z hz
  rw [← hl,← Matrix.mul_assoc,← Matrix.mul_assoc (h z)]
  exact congrArg (· * betti l) (H z hz).1

end Periods.Realization.Affine
