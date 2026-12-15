import Periods.Matrices
import Mathlib.Tactic.NoncommRing

/-!
# Tensor constructions in comparison coordinates (§6)

A tensor construction contains its comparison matrix and infinitesimal
action. The compatibility with every derivation is proved by the
constructors for the generator, constants, sums, tensor products and duals.
-/

noncomputable section
open Matrix
open scoped Kronecker
namespace Periods

variable {m n p : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype p] [DecidableEq p]

/-- A comparison matrix with the chain rule for its tensor representation. -/
structure Tensor (P : Sq m) (n : Type) [Fintype n] [DecidableEq n] where
  matrix : Sq n
  unit : IsUnit matrix.det
  lie : Sq m →ₗ[ℂ] Sq n
  chain : ∀ (D : AmbientDer) (X : Sq m), δ P D = P * X → δ matrix D = matrix * lie X

namespace Tensor

variable {P : Sq m}

/-- The infinitesimal action respects the commutator Lie bracket. -/
def LieCompatible {n : Type} [Fintype n] [DecidableEq n] (T : Tensor P n) : Prop :=
  ∀ X Y : Sq m,
    T.lie (X * Y - Y * X) = T.lie X * T.lie Y - T.lie Y * T.lie X

/-- The length-one tensor word. -/
def generator (P : Sq m) (hP : IsUnit P.det) : Tensor P m where
  matrix := P
  unit := hP
  lie := LinearMap.id
  chain _ _ h := h

theorem generator_lieCompatible (P : Sq m) (hP : IsUnit P.det) :
    LieCompatible (generator P hP) := by
  intro X Y
  rfl

/-- The empty word and finite sums of it. -/
def trivial (P : Sq m) (n : Type) [Fintype n] [DecidableEq n] : Tensor P n where
  matrix := 1
  unit := by simp
  lie := 0
  chain _ _ _ := by simp

omit [DecidableEq m] in
theorem trivial_lieCompatible (P : Sq m) (n : Type) [Fintype n] [DecidableEq n] :
    LieCompatible (trivial P n) := by
  intro X Y
  simp [trivial]

/-- Dual words use inverse transpose for comparison and negative
transpose for the infinitesimal action. -/
def dual (T : Tensor P n) : Tensor P n where
  matrix := T.matrix⁻¹ᵀ
  unit := by
    rw [Matrix.det_transpose]
    exact Matrix.isUnit_det_of_left_inverse (Matrix.mul_nonsing_inv _ T.unit)
  lie := -((Matrix.transposeLinearEquiv n n ℂ ℂ).toLinearMap.comp T.lie)
  chain D X h := δ_dual T.matrix (T.lie X) T.unit D (T.chain D X h)

omit [DecidableEq m] in
theorem dual_lieCompatible (T : Tensor P n) (hT : LieCompatible T) :
    LieCompatible T.dual := by
  intro X Y
  change -((T.lie (X * Y - Y * X)).transpose) =
    (-(T.lie X).transpose) * (-(T.lie Y).transpose) -
      (-(T.lie Y).transpose) * (-(T.lie X).transpose)
  rw [hT X Y, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
  noncomm_ring

/-- Infinitesimal diagonal action on a tensor product. -/
def tensor (T : Tensor P n) (U : Tensor P p) : Tensor P (n × p) where
  matrix := T.matrix ⊗ₖ U.matrix
  unit := by
    rw [Matrix.det_kronecker]
    exact (T.unit.pow _).mul (U.unit.pow _)
  lie :=
    { toFun := fun X => T.lie X ⊗ₖ (1 : Sq p) + (1 : Sq n) ⊗ₖ U.lie X
      map_add' := by
        intro X Y
        rw [map_add, map_add, Matrix.add_kronecker, Matrix.kronecker_add, add_add_add_comm]
      map_smul' := by
        intro c X
        simp only [map_smul, Matrix.smul_kronecker, Matrix.kronecker_smul,
          RingHom.id_apply, smul_add] }
  chain D X h := δ_tensor _ _ _ _ D (T.chain D X h) (U.chain D X h)

/-- External direct sum. No nonzero-rank requirement is needed. -/
def sum (T : Tensor P n) (U : Tensor P p) : Tensor P (n ⊕ p) where
  matrix := diagSum T.matrix U.matrix
  unit := by
    rw [diagSum, Matrix.det_fromBlocks_zero₂₁]
    exact T.unit.mul U.unit
  lie :=
    { toFun := fun X => diagSum (T.lie X) (U.lie X)
      map_add' := by
        intro X Y
        simp only [diagSum, map_add, Matrix.fromBlocks_add, add_zero]
      map_smul' := by
        intro c X
        simp only [diagSum, map_smul, Matrix.fromBlocks_smul, RingHom.id_apply, smul_zero] }
  chain D X h := δ_sum _ _ _ _ D (T.chain D X h) (U.chain D X h)

omit [DecidableEq m] in
/-- Tensor products preserve compatibility with the Lie bracket. -/
theorem tensor_lieCompatible (T : Tensor P n) (U : Tensor P p)
    (hT : LieCompatible T) (hU : LieCompatible U) :
    LieCompatible (T.tensor U) := by
  intro X Y
  have kron_sub_left (A B : Sq n) :
      (A - B) ⊗ₖ (1 : Sq p) = A ⊗ₖ (1 : Sq p) - B ⊗ₖ (1 : Sq p) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.sub_apply]
    split_ifs <;> ring
  have kron_sub_right (A B : Sq p) :
      (1 : Sq n) ⊗ₖ (A - B) = (1 : Sq n) ⊗ₖ A - (1 : Sq n) ⊗ₖ B := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, Matrix.sub_apply]
    split_ifs <;> ring
  change T.lie (X * Y - Y * X) ⊗ₖ (1 : Sq p) +
      (1 : Sq n) ⊗ₖ U.lie (X * Y - Y * X) =
    (T.lie X ⊗ₖ (1 : Sq p) + (1 : Sq n) ⊗ₖ U.lie X) *
        (T.lie Y ⊗ₖ (1 : Sq p) + (1 : Sq n) ⊗ₖ U.lie Y) -
      (T.lie Y ⊗ₖ (1 : Sq p) + (1 : Sq n) ⊗ₖ U.lie Y) *
        (T.lie X ⊗ₖ (1 : Sq p) + (1 : Sq n) ⊗ₖ U.lie X)
  rw [hT X Y, hU X Y]
  rw [kron_sub_left, kron_sub_right]
  simp only [Matrix.add_mul, Matrix.mul_add]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  noncomm_ring

omit [DecidableEq m] in
/-- External direct sums preserve compatibility with the Lie bracket. -/
theorem sum_lieCompatible (T : Tensor P n) (U : Tensor P p)
    (hT : LieCompatible T) (hU : LieCompatible U) :
    LieCompatible (T.sum U) := by
  intro X Y
  change diagSum (T.lie (X * Y - Y * X)) (U.lie (X * Y - Y * X)) =
    diagSum (T.lie X) (U.lie X) * diagSum (T.lie Y) (U.lie Y) -
      diagSum (T.lie Y) (U.lie Y) * diagSum (T.lie X) (U.lie X)
  rw [hT X Y, hU X Y]
  ext i j
  cases i <;> cases j <;> simp [diagSum, Matrix.fromBlocks_multiply]

/-- Example used in the polynomial representation of §5. -/
def endomorphisms (T : Tensor P n) : Tensor P (n × n) := T.tensor T.dual

omit [DecidableEq m] in
/-- Passing to the dual tensor object does not enlarge the period field.
In fact it leaves that field unchanged, since the comparison matrix is the
inverse transpose. -/
theorem periodField_dual (F : Ground) (T : Tensor P n) :
    periodField F T.dual.matrix = periodField F T.matrix := by
  change periodField F (T.matrix⁻¹ᵀ) = periodField F T.matrix
  exact periodField_inv_transpose F T.matrix T.unit

omit [DecidableEq m] in
/-- The entries of a tensor-product comparison matrix lie in the compositum
of the fields generated by the two factors. -/
theorem periodField_tensor_le (F : Ground) (T : Tensor P n) (U : Tensor P p) :
    periodField F (T.tensor U).matrix ≤
      periodField F T.matrix ⊔ periodField F U.matrix := by
  change periodField F (T.matrix ⊗ₖ U.matrix) ≤ _
  exact periodField_kronecker_le F T.matrix U.matrix

omit [DecidableEq m] in
/-- The same coefficient-field bound holds for an external direct sum. -/
theorem periodField_sum_le (F : Ground) (T : Tensor P n) (U : Tensor P p) :
    periodField F (T.sum U).matrix ≤
      periodField F T.matrix ⊔ periodField F U.matrix := by
  change periodField F (diagSum T.matrix U.matrix) ≤ _
  exact periodField_diagSum_le F T.matrix U.matrix

omit [DecidableEq m] in
/-- Endomorphism tensor constructions use no new period-field generators. -/
theorem periodField_endomorphisms_le (F : Ground) (T : Tensor P n) :
    periodField F (T.endomorphisms).matrix ≤ periodField F T.matrix := by
  change periodField F (T.matrix ⊗ₖ T.dual.matrix) ≤ periodField F T.matrix
  calc
    periodField F (T.matrix ⊗ₖ T.dual.matrix) ≤
        periodField F T.matrix ⊔ periodField F T.dual.matrix :=
      periodField_kronecker_le F T.matrix T.dual.matrix
    _ = periodField F T.matrix ⊔ periodField F T.matrix := by
      rw [periodField_dual]
    _ = periodField F T.matrix := sup_idem _

end Tensor

end Periods

