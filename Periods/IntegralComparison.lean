import Periods.MonicBounds
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Integral descent in the curve comparison (§3)

This file works in bases of a fixed tensor power. T, A, R, B, C
model the coefficient rings ℤₚ, A_inf, B_dR⁺, B_dR and C, respectively.
The interface separates full faithfulness on pairs, reduction, and
compatibility of the stable lattice with reduction. Those facts are
imported mathematically from Fargues and Česnavičius–Koshikawa.
-/
noncomputable section
open Matrix Real NumberField
open scoped Kronecker
namespace Periods.Heights

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Coordinate form of the pair comparison on one tensor power. The ring
maps and the comparison matrix are kept fixed for all its endomorphisms. -/
structure PairComparison (n : Type) [Fintype n] [DecidableEq n]
    (L : Type) [Field L] (v : AbsoluteValue L ℝ) where
  T : Type
  [et : CommRing T]
  A : Type
  [ai : CommRing A]
  R : Type
  [plus : CommRing R]
  B : Type
  [dr : Field B]
  C : Type
  [comp : Field C]
  absC : AbsoluteValue C ℝ
  tB : T →+* B
  aR : A →+* R
  rB : R →+* B
  lR : L →+* R
  theta : A →+* C
  residue : R →+* C
  restriction : ∀ a, residue (aR a) = theta a
  integral : ∀ a, absC (theta a) ≤ 1
  isometric : ∀ x, absC (residue (lR x)) = v x
  P : Matrix n n B
  invertible : IsUnit P.det
  /-- A change from the reduced BKF basis to the stable basis, integral
  in both directions. -/
  S : Matrix n n C
  invS : Matrix n n C
  baseChange : S * invS = 1
  baseChange' : invS * S = 1
  sIntegral : ∀ i j, absC (S i j) ≤ 1
  invIntegral : ∀ i j, absC (invS i j) ≤ 1
  ultra : ∀ x y, absC (x+y) ≤ max (absC x) (absC y)
  /-- Matrix of the B_dR⁺ realization of a BKF endomorphism. -/
  xi : Matrix n n A → Matrix n n R
  /-- Morphisms of pairs lift. This applies to every integral étale
  endomorphism preserving the plus lattice. -/
  full : ∀ (u : Matrix n n T) (w : Matrix n n R),
    tB.mapMatrix u * P = P * rB.mapMatrix w →
      ∃ e, xi e = w ∧ residue.mapMatrix (xi e) = S * theta.mapMatrix e * invS

attribute [instance] PairComparison.et PairComparison.ai PairComparison.plus
  PairComparison.dr PairComparison.comp

omit [DecidableEq n] in
theorem integral_mul {K : Type} [Field K] (w : AbsoluteValue K ℝ)
    (ultra : ∀ x y, w (x+y) ≤ max (w x) (w y)) {X Y : Matrix n n K}
    (hx : ∀ i j, w (X i j) ≤ 1) (hy : ∀ i j, w (Y i j) ≤ 1) :
    ∀ i j, w ((X*Y) i j) ≤ 1 := by
  intro i j
  rw [Matrix.mul_apply]
  apply ultra_sum w ultra _ _ zero_le_one
  intro l _
  rw [map_mul]
  exact (mul_le_mul (hx i l) (hy l j) (w.nonneg _) zero_le_one).trans (by simp)

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ}

/-- On the plus lattice the corresponding operator is the scalar
extension of X, so it lifts. Reduction and the isometry give integrality
already over L. No bound depends on the ramification degree. -/
theorem phintegral (p : PairComparison n L v)
    (u : Matrix n n p.T) (X : Matrix n n L)
    (compare : p.tB.mapMatrix u * p.P = p.P * (p.rB.comp p.lR).mapMatrix X) :
    ∀ i j, v (X i j) ≤ 1 := by
  have hw : p.tB.mapMatrix u * p.P = p.P * p.rB.mapMatrix (p.lR.mapMatrix X) :=
    compare
  obtain ⟨e, he, hred⟩ := p.full u _ hw
  have hmid : ∀ i j, p.absC (p.theta.mapMatrix e i j) ≤ 1 := fun i j => p.integral (e i j)
  have hc := integral_mul p.absC p.ultra
    (integral_mul p.absC p.ultra p.sIntegral hmid) p.invIntegral
  rw [← hred, he] at hc
  intro i j
  rw [← p.isometric]
  exact hc i j

omit [DecidableEq n] in
/-- Tensor compatibility of two comparison squares. -/
theorem tensor_intertwining {K m : Type} [CommRing K] [Fintype m]
    (A B P : Matrix n n K) (C D Q : Matrix m m K)
    (h₁ : A * P = P * B) (h₂ : C * Q = Q * D) :
    (A ⊗ₖ C) * (P ⊗ₖ Q) = (P ⊗ₖ Q) * (B ⊗ₖ D) := by
  rw [← Matrix.mul_kronecker_mul, h₁, h₂, Matrix.mul_kronecker_mul]

omit [DecidableEq n] in
/-- Retracting to the original tensor after passing to the curve. -/
theorem balanced_retract {K m : Type} [CommRing K] [Fintype m] [DecidableEq m]
    (i : Matrix n m K) (r : Matrix m n K) (split : r*i = 1) (X : Matrix m m K) :
    r * (i * X * r) * i = X := by
  rw [← Matrix.mul_assoc r, ← Matrix.mul_assoc r, split, Matrix.one_mul,
    Matrix.mul_assoc, split, Matrix.mul_one]

/-- A reduced coordinate expanded in the stable basis. The integral
coefficients are computed from the pair comparison above. -/
theorem stable_expansion (p : PairComparison n L v)
    (u : Matrix n n p.T) (X : Matrix n n L)
    (compare : p.tB.mapMatrix u * p.P = p.P * (p.rB.comp p.lR).mapMatrix X)
    {B : ℝ} {m k : ℕ} (i j : Fin k → n) (a : Fin k → Fin m → L)
    (ha : ∀ r s, IntegralEntry v B (a r s)) :
    FrameExpansion v B m (∑ r, X (i r) (j r) * ∏ s, a r s) :=
  ⟨k, fun r => X (i r) (j r), a, rfl, fun r => phintegral p u X compare (i r) (j r), ha⟩

end Periods.Heights
