import Periods.ArcsExist

/-! # Analytic tensor operations and their logarithmic derivatives

A tensor word is evaluated both on a variable comparison and on its
infinitesimal right action. Products, direct sums and contragredients
satisfy the same differentiation rule. The statement holds for every
complex analytic curve through the specified matrix.
-/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator Kronecker
namespace Periods.Realization.Affine
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] {x : B}
  {m n r : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype r] [DecidableEq r] {P : Sq m}

def At (f : B → Sq m) (x : B) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun z => f z i j) x

namespace At
variable {A : B → Sq m} {C : B → Sq n}

omit [DecidableEq m] in
theorem matrix (h : At A x) : AnalyticAt ℂ A x := by
  let e : (m → m → ℂ) ≃L[ℂ] Sq m := (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  have a : AnalyticAt ℂ (fun z i j => A z i j) x :=
    AnalyticAt.pi (f := fun i z j => A z i j)
      (fun i => AnalyticAt.pi (f := fun j z => A z i j) (h i))
  exact (e.toContinuousLinearMap.analyticAt _).comp a

theorem inverse (h : At A x) (hp : IsUnit (A x).det) : At (fun z => (A z)⁻¹) x := by
  have u := (Matrix.isUnit_iff_isUnit_det _).mpr hp
  have a : AnalyticAt ℂ (fun z => (A z)⁻¹) x := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜 := ℂ) u.unit).comp (f := A) h.matrix
  intro i j
  exact ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp a

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem tensor (h : At A x) (k : At C x) : At (fun z => A z ⊗ₖ C z) x :=
  fun i j => (h i.1 j.1).mul (k i.2 j.2)

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem sum (h : At A x) (k : At C x) : At (fun z => diagSum (A z) (C z)) x := by
  rintro (i|i) (j|j)
  · exact h i j
  · exact analyticAt_const
  · exact analyticAt_const
  · exact k i j

end At

variable {A : ℂ → Sq m} {C : ℂ → Sq n} {X : Sq m} {Y : Sq n}

theorem dual_speed (h : At A 0) (hu : IsUnit (A 0).det)
    (d : Velocity A (A 0 * X)) :
    Velocity (fun z => (A z)⁻¹ᵀ) ((A 0)⁻¹ᵀ * (-Xᵀ)) := by
  let W := Matrix.of (fun i j => deriv (fun z => (A z)⁻¹ i j) 0)
  have v : Velocity (fun z => (A z)⁻¹) W :=
    fun i j => ((h.inverse hu i j).differentiableAt).hasDerivAt
  have det : ContinuousAt (fun z => (A z).det) 0 :=
    continuous_id.matrix_det.continuousAt.comp h.matrix.continuousAt
  have eq : (fun z => A z * (A z)⁻¹) =ᶠ[𝓝 0] fun _ => 1 := by
    filter_upwards [det.eventually_ne hu.ne_zero] with z hz
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hz)
  have e := (d.mul v).unique (Velocity.const 1) eq
  change A 0 * X * (A 0)⁻¹ + A 0 * W = 0 at e
  rw [Matrix.mul_assoc,← Matrix.mul_add] at e
  have t := congrArg (fun M : Sq m => (A 0)⁻¹ * M) e
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu,Matrix.mul_zero] at t
  have w : W = -(X * (A 0)⁻¹) := eq_neg_of_add_eq_zero_right t
  have tr : (A 0)⁻¹ᵀ * (-Xᵀ) = Wᵀ := by
    rw [w,Matrix.transpose_neg,Matrix.transpose_mul,Matrix.mul_neg]
  rw [tr]
  exact fun i j => v j i

theorem tensor_speed (h : Velocity A (A 0 * X)) (k : Velocity C (C 0 * Y)) :
    Velocity (fun z => A z ⊗ₖ C z)
      ((A 0 ⊗ₖ C 0) * (X ⊗ₖ (1 : Sq n) + (1 : Sq m) ⊗ₖ Y)) := by
  rw [Matrix.mul_add,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,Matrix.mul_one]
  exact fun i j => (h i.1 j.1).mul (k i.2 j.2)

omit [DecidableEq m] [DecidableEq n] in
theorem sum_speed (h : Velocity A (A 0 * X)) (k : Velocity C (C 0 * Y)) :
    Velocity (fun z => diagSum (A z) (C z)) (diagSum (A 0) (C 0) * diagSum X Y) := by
  have eq : diagSum (A 0) (C 0) * diagSum X Y = diagSum (A 0 * X) (C 0 * Y) := by
    simp [diagSum,Matrix.fromBlocks_multiply]
  rw [eq]
  rintro (i|i) (j|j)
  · exact h i j
  · exact hasDerivAt_const _ _
  · exact hasDerivAt_const _ _
  · exact k i j

/-- Simultaneous realization of the comparison and its right derivative. -/
structure Operation (T : Tensor P n) where
  act : Sq m → Sq n
  base : act P = T.matrix
  analytic : ∀ {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {A : B → Sq m} {x}, A x = P → At A x → At (act ∘ A) x
  speed : ∀ {A : ℂ → Sq m} {X : Sq m}, A 0 = P → At A 0 →
    Velocity A (P * X) → Velocity (act ∘ A) (T.matrix * T.lie X)

namespace Operation
variable {T : Tensor P n} {U : Tensor P r}

def dual (f : Operation T) : Operation T.dual where
  act M := (f.act M)⁻¹ᵀ
  base := by rw [f.base]; rfl
  analytic := by
    intro B _ _ A x he h i j
    exact ((f.analytic he h).inverse (by rw [Function.comp_apply,he,f.base]; exact T.unit)) j i
  speed := by
    intro A X he h d
    have b : (f.act ∘ A) 0 = T.matrix := by rw [Function.comp_apply,he,f.base]
    have s := f.speed he h d
    rw [← b] at s
    have v := dual_speed (f.analytic he h) (by rw [b]; exact T.unit) s
    rw [b] at v
    exact v

def tensor (f : Operation T) (g : Operation U) : Operation (T.tensor U) where
  act M := f.act M ⊗ₖ g.act M
  base := by rw [f.base,g.base]; rfl
  analytic he h := (f.analytic he h).tensor (g.analytic he h)
  speed := by
    intro A X he h d
    have b : (f.act ∘ A) 0 = T.matrix := by rw [Function.comp_apply,he,f.base]
    have c : (g.act ∘ A) 0 = U.matrix := by rw [Function.comp_apply,he,g.base]
    have s := f.speed he h d
    have t := g.speed he h d
    rw [← b] at s
    rw [← c] at t
    have v := tensor_speed s t
    rw [b,c] at v
    exact v

def sum (f : Operation T) (g : Operation U) : Operation (T.sum U) where
  act M := diagSum (f.act M) (g.act M)
  base := by rw [f.base,g.base]; rfl
  analytic he h := (f.analytic he h).sum (g.analytic he h)
  speed := by
    intro A X he h d
    have b : (f.act ∘ A) 0 = T.matrix := by rw [Function.comp_apply,he,f.base]
    have c : (g.act ∘ A) 0 = U.matrix := by rw [Function.comp_apply,he,g.base]
    have s := f.speed he h d
    have t := g.speed he h d
    rw [← b] at s
    rw [← c] at t
    have v := sum_speed s t
    rw [b,c] at v
    exact v

def eval (hp : IsUnit P.det) : (w : Word) → Operation (w.eval P hp).tensor
  | .generator => ⟨id,rfl,fun _ h => h,fun _ _ d => d⟩
  | .copies n => {
      act := fun _ => 1
      base := rfl
      analytic := fun _ _ _ _ => analyticAt_const
      speed := by
        intro A X _ _ _
        change Velocity (fun _ => (1 : Sq (Fin n))) ((1 : Sq (Fin n)) * (0 : Sq (Fin n)))
        rw [Matrix.mul_zero]
        exact Velocity.const _ }
  | .dual a => (eval hp a).dual
  | .sum a b => (eval hp a).sum (eval hp b)
  | .tensor a b => (eval hp a).tensor (eval hp b)

end Operation
end Periods.Realization.Affine
