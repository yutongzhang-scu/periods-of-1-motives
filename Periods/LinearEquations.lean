import Periods.PivotSelection

/-! # Scalar equations for the last Hodge block

The columns of U span F and the rows of D cut it out. In chosen coordinates
the system is XU=0 and DX=−D. No choice of a complementary subspace occurs.
-/
noncomputable section
open Module Matrix
namespace Periods.Packet

variable {m : Type} [Fintype m] [DecidableEq m]

structure Frame (s : LastBlock.Setup (m → ℂ)) (F : Submodule ℂ (m → ℂ)) where
  S : Type
  [cols : Fintype S]
  gen : S → (Module.End ℂ (m → ℂ))
  spanning : Submodule.span ℂ (Set.range gen) = s.J ⊔ s.d
  U : Matrix m m ℂ
  D : Matrix m m ℂ
  image : U.mulVecLin.range = F
  kernel : D.mulVecLin.ker = F

attribute [instance] Frame.cols
namespace Frame
variable {s : LastBlock.Setup (m → ℂ)} {F : Submodule ℂ (m → ℂ)} (p : Frame s F)

abbrev Rows (m : Type) := (m × m) ⊕ (m × m)

def test : (Module.End ℂ (m → ℂ)) →ₗ[ℂ] (Rows m → ℂ) where
  toFun X := Sum.elim (fun ij => (LinearMap.toMatrix' X * p.U) ij.1 ij.2)
    (fun ij => (p.D * LinearMap.toMatrix' X) ij.1 ij.2)
  map_add' X Y := by
    funext a
    cases a <;> simp [add_mul,mul_add]
  map_smul' c X := by
    funext a
    cases a <;> simp

def rhs : Rows m → ℂ := Sum.elim (fun _ => 0) (fun ij => - p.D ij.1 ij.2)

theorem scalar (X : (Module.End ℂ (m → ℂ))) :
    p.test X = p.rhs ↔ LinearMap.toMatrix' X * p.U = 0 ∧ p.D * LinearMap.toMatrix' X = -p.D := by
  constructor
  · intro h
    exact ⟨Matrix.ext fun i j => congrFun h (.inl (i,j)),Matrix.ext fun i j => congrFun h (.inr (i,j))⟩
  · rintro ⟨a,b⟩
    funext i
    cases i <;> simp [test,rhs,a,b]

theorem first (X : (Module.End ℂ (m → ℂ))) :
    LinearMap.toMatrix' X * p.U = 0 ↔ ∀ v ∈ F, X v = 0 := by
  conv_rhs => rw [← p.image]
  constructor
  · rintro h _ ⟨v,rfl⟩
    have e := congrArg (fun M : Matrix m m ℂ => M *ᵥ v) h
    simpa [← Matrix.mulVec_mulVec] using e
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec,LinearMap.toMatrix'_mulVec]
    exact h _ ⟨_,rfl⟩

theorem second (X : (Module.End ℂ (m → ℂ))) :
    p.D * LinearMap.toMatrix' X = -p.D ↔ ∀ v, X v + v ∈ F := by
  conv_rhs => rw [← p.kernel]
  constructor
  · intro h v
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,Matrix.mulVec_add]
    have e := congrArg (fun M : Matrix m m ℂ => M *ᵥ v) h
    simp only [← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec,neg_mulVec] at e
    rw [e, neg_add_cancel]
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec,neg_mulVec]
    apply eq_neg_of_add_eq_zero_left
    rw [← Matrix.mulVec_add]
    exact h _

def system : System s F where
  R := Rows m
  S := p.S
  gen := p.gen
  spanning := p.spanning
  test := p.test
  b := p.rhs
  describes X := (p.scalar X).trans (and_congr (p.first X) (p.second X))

end Frame
end Periods.Packet
