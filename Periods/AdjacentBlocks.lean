import Mathlib.Algebra.Module.End
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module

/-!
# Adjacent weight blocks in the unipotent radical

The group calculation in §5 sends a lower block-unitriangular matrix to its
two adjacent blocks and forgets the block from the lattice to the torus.
This file formalizes that calculation for arbitrary vector spaces.  The
forgotten block is precisely the kernel of the adjacent-block projection.
-/

noncomputable section
namespace Periods.Packet
open Module

variable (𝕜 : Type*) [Field 𝕜]
variable (L H T : Type*)
  [AddCommGroup L] [Module 𝕜 L]
  [AddCommGroup H] [Module 𝕜 H]
  [AddCommGroup T] [Module 𝕜 T]

/-- A lower unitriangular three-block endomorphism is specified by its two
adjacent blocks and its lattice-to-torus block. -/
abbrev BlockData :=
  (L →ₗ[𝕜] H) × (H →ₗ[𝕜] T) × (L →ₗ[𝕜] T)

/-- The lower unitriangular endomorphism associated with three blocks. -/
def blockEnd (x : BlockData 𝕜 L H T) :
    End 𝕜 (L × H × T) where
  toFun v :=
    (v.1, x.1 v.1 + v.2.1,
      x.2.1 v.2.1 + x.2.2 v.1 + v.2.2)
  map_add' := by
    intro v w
    ext <;> simp [LinearMap.map_add] <;> abel
  map_smul' := by
    intro c v
    ext <;> simp

/-- Composition of block data. The cross term lands in the lower-left block. -/
def blockMul (x y : BlockData 𝕜 L H T) :
    BlockData 𝕜 L H T :=
  (x.1 + y.1, x.2.1 + y.2.1,
    x.2.2 + y.2.2 + x.2.1.comp y.1)

/-- Identity element for lower block-unitriangular multiplication. -/
def blockOne : BlockData 𝕜 L H T := (0, 0, 0)

/-- Inverse of a lower block-unitriangular element. -/
def blockInv (x : BlockData 𝕜 L H T) :
    BlockData 𝕜 L H T :=
  (-x.1, -x.2.1, -x.2.2 + x.2.1.comp x.1)

/-- The block multiplication is associative. -/
theorem blockMul_assoc (x y z : BlockData 𝕜 L H T) :
    blockMul 𝕜 L H T
      (blockMul 𝕜 L H T x y) z =
    blockMul 𝕜 L H T x
      (blockMul 𝕜 L H T y z) := by
  apply Prod.ext
  · simp [blockMul, add_assoc]
  · apply Prod.ext
    · simp [blockMul, add_assoc]
    · simp [blockMul, LinearMap.comp_add, LinearMap.add_comp,
        add_assoc, add_left_comm, add_comm]

theorem blockOne_mul (x : BlockData 𝕜 L H T) :
    blockMul 𝕜 L H T
      (blockOne 𝕜 L H T) x = x := by
  apply Prod.ext
  · simp [blockMul, blockOne]
  · apply Prod.ext
    · simp [blockMul, blockOne]
    · simp [blockMul, blockOne]

theorem blockMul_one (x : BlockData 𝕜 L H T) :
    blockMul 𝕜 L H T x
      (blockOne 𝕜 L H T) = x := by
  apply Prod.ext
  · simp [blockMul, blockOne]
  · apply Prod.ext
    · simp [blockMul, blockOne]
    · simp [blockMul, blockOne]

theorem blockInv_mul (x : BlockData 𝕜 L H T) :
    blockMul 𝕜 L H T
      (blockInv 𝕜 L H T x) x =
      blockOne 𝕜 L H T := by
  apply Prod.ext
  · simp [blockMul, blockInv, blockOne]
  · apply Prod.ext
    · simp [blockMul, blockInv, blockOne]
    · simp [blockMul, blockInv, blockOne, add_comm]

theorem blockMul_inv (x : BlockData 𝕜 L H T) :
    blockMul 𝕜 L H T x
      (blockInv 𝕜 L H T x) =
      blockOne 𝕜 L H T := by
  apply Prod.ext
  · simp [blockMul, blockInv, blockOne]
  · apply Prod.ext
    · simp [blockMul, blockInv, blockOne]
    · simp [blockMul, blockInv, blockOne, add_comm]

/-- The block-data multiplication agrees with composition of endomorphisms. -/
theorem blockEnd_mul (x y : BlockData 𝕜 L H T) :
    blockEnd 𝕜 L H T
      (blockMul 𝕜 L H T x y) =
      blockEnd 𝕜 L H T x *
        blockEnd 𝕜 L H T y := by
  apply LinearMap.ext
  intro v
  rcases v with ⟨vL, vHT⟩
  rcases vHT with ⟨vH, vT⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · simp [blockEnd, blockMul, LinearMap.comp_apply, LinearMap.map_add,
        add_assoc, add_left_comm, add_comm]
    · simp [blockEnd, blockMul, LinearMap.comp_apply, LinearMap.map_add,
        add_assoc, add_left_comm, add_comm]

/-- The projection to the two adjacent blocks, with the sign convention of
the paper. -/
def adjacent (x : BlockData 𝕜 L H T) :
  (L →ₗ[𝕜] H) × (H →ₗ[𝕜] T) := (x.1, -x.2.1)

/-- Composition becomes addition after forgetting the lattice-to-torus block. -/
theorem adjacent_blockMul (x y : BlockData 𝕜 L H T) :
    adjacent 𝕜 L H T
      (blockMul 𝕜 L H T x y) =
      adjacent 𝕜 L H T x +
        adjacent 𝕜 L H T y := by
  apply Prod.ext
  · rfl
  · simp [adjacent, blockMul]
    abel

/-- The kernel of the adjacent-block projection consists exactly of the
central lattice-to-torus block. -/
theorem adjacent_eq_zero_iff (x : BlockData 𝕜 L H T) :
    adjacent 𝕜 L H T x = 0 ↔
      x.1 = 0 ∧ x.2.1 = 0 := by
  constructor
  · intro h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    constructor
    · exact h₁
    · exact neg_eq_zero.mp h₂
  · rintro ⟨h₁, h₂⟩
    change (x.1, -x.2.1) = (0, 0)
    rw [h₁, h₂, neg_zero]

/-- Elements in the kernel multiply by simply adding their central blocks. -/
theorem blockMul_central (x y : BlockData 𝕜 L H T)
    (hx : x.1 = 0) (hxb : x.2.1 = 0)
    (hy : y.1 = 0) (hyb : y.2.1 = 0) :
    blockMul 𝕜 L H T x y =
      (0, 0, x.2.2 + y.2.2) := by
  simp [blockMul, hx, hxb, hy, hyb]

end Periods.Packet

