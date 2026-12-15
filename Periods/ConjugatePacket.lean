import Periods.TensorError
import Periods.EmbeddingPackets
import Periods.RelativeHeight

/-! # Marked tensor comparison on all lifts of the original packet

The dyadic transport is supplied for each conjugate. It acts through a
group fixing the given tensor. Injectivity of realization recovers the
original Betti tensor. The comparison error is then bounded by the size
of the input frames and the scalar circuit for a single coordinate.
-/
noncomputable section
open Real
namespace Periods.Packet
open Arithmetic

/-- Geometric input at one scalar coordinate, with a common finite
extension for the de Rham coordinate and all its conjugates. -/
structure PacketCoordinate (K α C : ℝ) (x y : ℂ) where
  F : Type
  [baseField : Field F]
  [baseNumber : NumberField F]
  L : Type
  [extField : Field L]
  [extNumber : NumberField L]
  [algebra : Algebra F L]
  P : Finset (Emb F)
  nonempty : P.Nonempty
  σ : Emb L
  original : restrict F σ ∈ P
  a : F
  b : L
  left : σ (algebraMap F L a) = x
  right : σ b = y
  δ : ℝ
  pos : 0 < δ
  minMass : δ ≤ mass P
  H : ℝ
  D : ℝ
  α₀ : ℝ
  scale : 1 ≤ K
  degreeBound : D ≤ K ^ (α - α₀)
  returns : H/δ ≤ D * K^α₀
  u : ℝ
  v : ℝ
  regularHeight : Heights.Estimate L (algebraMap F L a) u
  comparisonHeight : Heights.Estimate L b v
  cost : log 2 + u + v ≤ C * H
  T : Type
  W : Type
  Γ : Type
  [group : Group Γ]
  [action : MulAction Γ W]
  realize : T → W
  faithful : Function.Injective realize
  tensor : T
  fixed : ∀ g : Γ, g • realize tensor = realize tensor
  conjugate : Emb L → T
  transport : ∀ e ∈ lifts L P, ∃ g : Γ, realize (conjugate e) = g • realize tensor
  ι : Type
  expression : Sheet.Circuit ι
  regular : Emb F → T → ι → ℂ
  horizontal : Emb F → T → ι → ℂ
  regularEval : ∀ e ∈ P, e a = expression.eval (regular e tensor)
  conjugateEval : ∀ e ∈ lifts L P, e b =
    expression.eval (horizontal (restrict F e) (conjugate e))
  M : ℝ
  big : 2 ≤ M
  size : M ^ expression.cost ≤ exp K
  first : ∀ e ∈ P, ∀ j, ‖regular e tensor j‖ ≤ M
  second : ∀ e ∈ P, ∀ j, ‖horizontal e tensor j‖ ≤ M
  close : ∀ e ∈ P, ∀ j, ‖regular e tensor j - horizontal e tensor j‖ ≤ exp (-2*K)

attribute [instance] PacketCoordinate.baseField PacketCoordinate.extField
  PacketCoordinate.baseNumber PacketCoordinate.extNumber PacketCoordinate.algebra
  PacketCoordinate.group PacketCoordinate.action

namespace PacketCoordinate
variable {K α C : ℝ} {x y : ℂ} (p : PacketCoordinate K α C x y)

theorem covariance (e : Emb p.L) (he : e ∈ lifts p.L p.P) :
    e p.b = p.expression.eval (p.horizontal (restrict p.F e) p.tensor) := by
  obtain ⟨g,h⟩ := p.transport e he
  have ht := p.faithful (h.trans (p.fixed g))
  rw [p.conjugateEval e he,ht]

theorem small (e : Emb p.L) (he : e ∈ lifts p.L p.P) :
    ‖e (algebraMap p.F p.L p.a - p.b)‖ ≤ exp (-K) := by
  have h := lift_mem.mp he
  rw [map_sub,p.covariance e he]
  change ‖restrict p.F e p.a - _‖ ≤ _
  rw [p.regularEval _ h]
  exact p.expression.at_scale p.big (p.first _ h) (p.second _ h) (p.close _ h) p.size

theorem weight : p.δ * Heights.degree p.L ≤ Arithmetic.weight (places (lifts p.L p.P)) :=
  (mul_le_mul_of_nonneg_right p.minMass (Heights.degree_pos _).le).trans (lift_weight _)

include p in
theorem exact (h : ∀ (L : Type) [Field L] [NumberField L]
      (S : Finset (NumberField.InfinitePlace L)) (z : L) (H δ : ℝ),
      0 < δ → δ * (Module.finrank ℚ L : ℝ) ≤ Arithmetic.weight S →
      H ≤ δ * K ^ α →
      Height.logHeight₁ z ≤ C * H * (Module.finrank ℚ L : ℝ) →
      (∀ v ∈ S, v z ≤ exp (-K)) → z = 0) : x = y := by
  have cost := (Heights.Estimate.sub p.regularHeight p.comparisonHeight).bound.trans p.cost
  have hz := h p.L _ _ p.H p.δ p.pos p.weight
    (Sheet.packet_budget p.scale p.pos p.degreeBound p.returns)
    ((div_le_iff₀ (Heights.degree_pos _)).mp cost) (small_places p.small)
  exact p.left.symm.trans ((congrArg p.σ (sub_eq_zero.mp hz)).trans p.right)

end PacketCoordinate
end Periods.Packet
