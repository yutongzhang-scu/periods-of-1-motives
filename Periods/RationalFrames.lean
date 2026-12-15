import Periods.MarkedDescent

/-! # Rational frame changes on a tensor word

Betti bases on different fibers may be unrelated. The orbit of a
comparison matrix with a fixed de Rham basis is its right rational
orbit. On the dual word the frame change is contragredient.
-/
noncomputable section
open Matrix
open scoped Kronecker
namespace Periods.Realization.Affine

variable {m n : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {A B P : Sq m} {C D : Sq n}

def Rebase (A B : Sq m) : Prop :=
  ∃ g h : Matrix m m ℚ, g * h = 1 ∧ h * g = 1 ∧ B = A * betti g

namespace Rebase

@[refl] theorem refl (A : Sq m) : Rebase A A :=
  ⟨1,1,Matrix.one_mul _,Matrix.one_mul _,by rw [bone,Matrix.mul_one]⟩

@[symm] theorem symm (ab : Rebase A B) : Rebase B A := by
  obtain ⟨g,h,gh,hg,rfl⟩ := ab
  exact ⟨h,g,hg,gh,by rw [Matrix.mul_assoc,← bmul,gh,bone,Matrix.mul_one]⟩

@[trans] theorem trans {E : Sq m} (ab : Rebase A B) (be : Rebase B E) : Rebase A E := by
  obtain ⟨g,h,gh,hg,rfl⟩ := ab
  obtain ⟨u,v,uv,vu,rfl⟩ := be
  refine ⟨g*u,v*h,?_,?_,by rw [bmul,Matrix.mul_assoc]⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc u,uv,Matrix.one_mul,gh]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc h,hg,Matrix.one_mul,vu]

theorem dual (ab : Rebase A B) : Rebase A⁻¹ᵀ B⁻¹ᵀ := by
  obtain ⟨g,h,gh,hg,rfl⟩ := ab
  have e : (betti g)⁻¹ = betti h :=
    Matrix.inv_eq_right_inv (by rw [← bmul,gh,bone])
  refine ⟨hᵀ,gᵀ,by rw [← Matrix.transpose_mul,gh,Matrix.transpose_one],
    by rw [← Matrix.transpose_mul,hg,Matrix.transpose_one],?_⟩
  rw [Matrix.mul_inv_rev,e,Matrix.transpose_mul]
  rfl

theorem tensor (ab : Rebase A B) (cd : Rebase C D) :
    Rebase (A ⊗ₖ C) (B ⊗ₖ D) := by
  obtain ⟨g,h,gh,hg,rfl⟩ := ab
  obtain ⟨u,v,uv,vu,rfl⟩ := cd
  refine ⟨g ⊗ₖ u,h ⊗ₖ v,?_,?_,?_⟩
  · rw [← Matrix.mul_kronecker_mul,gh,uv,Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul,hg,vu,Matrix.one_kronecker_one]
  · have e : betti (g ⊗ₖ u) = betti g ⊗ₖ betti u := by
      ext i j
      exact map_mul (algebraMap ℚ ℂ) _ _
    rw [e,Matrix.mul_kronecker_mul]

private def block (g : Matrix m m ℚ) (u : Matrix n n ℚ) :
    Matrix (m ⊕ n) (m ⊕ n) ℚ := Matrix.fromBlocks g 0 0 u

private theorem block_one {g h : Matrix m m ℚ} {u v : Matrix n n ℚ}
    (gh : g*h = 1) (uv : u*v = 1) : block g u * block h v = 1 := by
  simp only [block,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,
    zero_add,add_zero,gh,uv]
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]

theorem sum (ab : Rebase A B) (cd : Rebase C D) :
    Rebase (diagSum A C) (diagSum B D) := by
  obtain ⟨g,h,gh,hg,rfl⟩ := ab
  obtain ⟨u,v,uv,vu,rfl⟩ := cd
  have e : betti (block g u) = diagSum (betti g) (betti u) := by
    ext (i|i) (j|j) <;> simp [betti,block,diagSum]
  refine ⟨block g u,block h v,block_one gh uv,block_one hg vu,?_⟩
  rw [e]
  simp [diagSum,Matrix.fromBlocks_multiply]

theorem word (ab : Rebase A B) (hp : IsUnit P.det) (w : Word) :
    Rebase ((Operation.eval hp w).act A) ((Operation.eval hp w).act B) := by
  induction w with
  | generator => exact ab
  | copies _ => exact refl _
  | dual _ h => exact h.dual
  | sum _ _ a b => exact a.sum b
  | tensor _ _ a b => exact a.tensor b

end Rebase

/-- If comparison commutes for one choice of bases at an embedding,
it commutes for every other choice, with the same de Rham matrices. -/
theorem rebase_square {j : Type} [Fintype j] [DecidableEq j]
    {R : Matrix m j ℂ} {S : Matrix n j ℂ}
    (ab : Rebase A B) (cd : Rebase C D)
    {c : Matrix m j ℚ} {d : Matrix n j ℚ}
    (hc : Function.Injective c.mulVecLin) (a : A * betti c = R) (b : C * betti d = S) :
    ∃ (u : Matrix m j ℚ) (v : Matrix n j ℚ),
      Function.Injective u.mulVecLin ∧ B * betti u = R ∧ D * betti v = S := by
  obtain ⟨g,h,gh,_,rfl⟩ := ab
  obtain ⟨p,q,pq,_,rfl⟩ := cd
  refine ⟨h*c,q*d,?_,?_,?_⟩
  · intro x y e
    apply hc
    have t := congrArg (fun z => g *ᵥ z) e
    change g *ᵥ ((h*c) *ᵥ x) = g *ᵥ ((h*c) *ᵥ y) at t
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.mul_assoc,gh,Matrix.one_mul] at t
    exact t
  · rw [Matrix.mul_assoc,← bmul,← Matrix.mul_assoc,gh,Matrix.one_mul,a]
  · rw [Matrix.mul_assoc,← bmul,← Matrix.mul_assoc,pq,Matrix.one_mul,b]

end Periods.Realization.Affine
