import Periods.GradedAdjacent
import Periods.PacketExactness
import Periods.LastBlock
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Pointwise recovery on a moving group

All the spaces and minor sizes below can depend on the scale and on the
point. A square subsystem of size zero is allowed. -/
noncomputable section
open Module Matrix Real
namespace Periods.Packet
variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "𝔤" => Module.End ℂ V

/-- Data of a pivot system. The implication is the verification that the
chosen minor and zeroing the free variables solve the full equations. -/
structure Pivot (s : LastBlock.Setup V) (F : Submodule ℂ V) where
  r : ℕ
  A : Matrix (Fin r) (Fin r) ℂ
  b : Fin r → ℂ
  embed : (Fin r → ℂ) →ₗ[ℂ] 𝔤
  regular : A.det ≠ 0
  equations : ∀ y, A *ᵥ y = b → s.Solves F (embed y)

namespace Pivot
variable {s : LastBlock.Setup V} {F : Submodule ℂ V} (p : Pivot s F)

def X := p.embed (p.A.det⁻¹ • p.A.cramer p.b)

def numerator (ℓ : Dual ℂ 𝔤) := ℓ (p.embed (p.A.cramer p.b))

theorem solves : s.Solves F p.X := by
  apply p.equations
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ p.regular]

theorem clear (ℓ : Dual ℂ 𝔤) : p.numerator ℓ = p.A.det * ℓ p.X := by
  unfold X numerator
  rw [map_smul, map_smul, smul_eq_mul, mul_inv_cancel_left₀ p.regular]

end Pivot

/-- The exact value in the quotient is independent of the pivot choices. -/
theorem pivot_value (s : LastBlock.Setup V) {a : 𝔤} (ha : a ∈ s.d)
    (j : 𝔤ˣ) (Y : 𝔤) (hZ : (↑j⁻¹ : 𝔤) * Y * ↑j = s.Z)
    (hY : Y ∈ s.J) (p : Pivot s ((LinearMap.ker Y).comap
      (↑(j * s.unipotent a ha) : 𝔤))) (ℓ : Dual ℂ 𝔤) (hℓ : ℓ ∈ s.J.dualAnnihilator) :
    let g := j * s.unipotent a ha
    ℓ p.X = ℓ ((↑g⁻¹ : 𝔤) * Y * ↑g - Y) := by
  intro g
  have h := (s.lemma_5_2 ha j Y hZ).2 _ p.solves
  have ht : (↑g⁻¹ : 𝔤) * Y * ↑g = s.Z - a := by
    change ((1 - a) * (↑j⁻¹ : 𝔤)) * Y * (↑j * (1 + a)) = _
    rw [mul_assoc (1-a), ← mul_assoc, ← mul_assoc, mul_assoc (1-a),
      mul_assoc (1-a), hZ, s.conjugate ha]
  rw [Submodule.mem_dualAnnihilator] at hℓ
  have hv : ℓ (p.X + a) = 0 := hℓ _ h
  have hy : ℓ Y = 0 := hℓ _ hY
  have hz : ℓ s.Z = 0 := hℓ _ s.mem
  rw [map_add] at hv
  rw [ht, map_sub, map_sub, hy, hz, zero_sub, sub_zero]
  exact eq_neg_of_add_eq_zero_left hv

/-- If the cleared numerator has the gap of (A1), the conjugation error
and the size of the determinant force exact vanishing. -/
theorem gap_cancel {K γ : ℝ} (hK : 1 < K) (hγ : γ < 1)
    {u v z : ℂ} (ratio : u = v*z) (hv : v ≠ 0)
    (gap : u = 0 ∨ exp (-(K^γ)) ≤ ‖u‖)
    (den : ‖v‖ ≤ exp K) (tiny : ‖z‖ ≤ exp (-3*K)) :
    z = 0 := by
  rcases gap with h | h
  · exact (mul_eq_zero.mp (ratio.symm.trans h)).resolve_left hv
  have a : ‖u‖ ≤ exp K * exp (-3*K) := by
    rw [ratio, norm_mul]
    exact mul_le_mul den tiny (norm_nonneg _) (exp_pos _).le
  rw [← exp_add] at a
  have hpow : K^γ < K := (Real.rpow_lt_rpow_of_exponent_lt hK hγ).trans_eq (by simp)
  have := Real.exp_le_exp.mp (h.trans a)
  linarith

/-- The last-block proof at one point. Integration is needed only on
square-zero elements of the Lie algebra of the algebraic subgroup J. -/
theorem recover (s : LastBlock.Setup V) (J : Subgroup 𝔤ˣ)
    (integrate : ∀ a, ∀ ha : a ∈ s.d, a ∈ s.J → s.unipotent a ha ∈ J)
    {a : 𝔤} (ha : a ∈ s.d) (j : 𝔤ˣ) (hj : j ∈ J)
    (Y : 𝔤) (hZ : (↑j⁻¹ : 𝔤) * Y * ↑j = s.Z) (hY : Y ∈ s.J)
    (p : Pivot s ((LinearMap.ker Y).comap (↑(j * s.unipotent a ha) : 𝔤)))
    {ι : Type} [Fintype ι] (basis : Basis ι ℂ s.J.dualAnnihilator)
    {K γ : ℝ} (hK : 1 < K) (hγ : γ < 1)
    (gap : ∀ i, p.numerator (basis i) = 0 ∨ exp (-(K^γ)) ≤ ‖p.numerator (basis i)‖)
    (den : ‖p.A.det‖ ≤ exp K)
    (tiny : let g := j * s.unipotent a ha
            ∀ i, ‖(basis i : Dual ℂ 𝔤) ((↑g⁻¹ : 𝔤) * Y * ↑g - Y)‖ ≤ exp (-3*K)) :
    j * s.unipotent a ha ∈ J := by
  have hx : p.X ∈ s.J := by
    apply PacketExactness.mem_of_annihilator_basis_vanishes s.J p.X basis
    intro i
    apply gap_cancel hK hγ (p.clear _) p.regular (gap i) den
    rw [pivot_value s ha j Y hZ hY p _ (basis i).property]
    exact tiny i
  have he := (s.lemma_5_2 ha j Y hZ).2 _ p.solves
  have hmem : a ∈ s.J := by simpa using s.J.sub_mem he hx
  exact J.mul_mem hj (integrate a ha hmem)

end Periods.Packet

