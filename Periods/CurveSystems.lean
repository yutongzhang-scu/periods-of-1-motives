import Periods.Deligne
import Periods.SmoothOpen

/-! # The geometric indices of the two kinds of generators

A curve pair is a smooth geometrically integral affine curve with
finitely many distinct marked points over an algebraically closed
field. The empty divisor is allowed. A package denotes the single
joint system Q(1) plus the duals of the curve-pair motives, equivalently
Q(1) plus a sum of H²(Y)(1) by Long–Le Blanc, Lemma 2.2.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Periods.Geometry
variable {K : Type} [Field K]

structure CurvePair (K : Type) [Field K] where
  C : Variety K
  [curve : SmoothOfRelativeDimension 1 C.hom]
  [affine : IsAffine C.left]
  [integral : GeometricallyIntegral C.hom]
  count : ℕ
  D : Fin count ↪ (test K K ⟶ C)

attribute [instance] CurvePair.curve CurvePair.affine CurvePair.integral

def CurvePair.divisors (c : CurvePair K) : AddSubgroup (Fin c.count → ℤ) where
  carrier := {n | ∑ i, n i = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ i, (a+b) i = 0
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) ha hb).trans (zero_add _)
  neg_mem' {a} ha := by
    change ∑ i, (-a) i = 0
    simp only [Pi.neg_apply,Finset.sum_neg_distrib]
    exact (congrArg Neg.neg ha).trans neg_zero

/-- The finite joint generator, with one separate Tate summand. -/
structure Suspension (K : Type) [Field K] where
  size : ℕ
  curves : Fin size → CurvePair K

namespace Suspension

/-- The local models of uv = s for a section of O(D). A change
of frame acts on the second coordinate and on the section in
exactly the same way. -/
def patch {X : Type} (s : X → K) : Set (X × K × K) :=
  {p | p.2.1 * p.2.2 = s p.1}

theorem transition {X : Type} (s : X → K) (t : X → Kˣ)
    (p : X × K × K) :
    p ∈ patch s ↔ (p.1,p.2.1,(t p.1 : K) * p.2.2) ∈ patch (fun c => (t c : K) * s c) := by
  change p.2.1 * p.2.2 = s p.1 ↔ p.2.1 * ((t p.1 : K) * p.2.2) = _ * _
  rw [mul_left_comm,mul_right_inj' (t p.1).ne_zero]

/-- On the open u ≠ 0 the equation solves for v. -/
def punctured {X : Type} (s : X → K) :
    (Kˣ × X) ≃ {p : X × K × K // p ∈ patch s ∧ p.2.1 ≠ 0} where
  toFun p := ⟨(p.2,p.1,s p.2 / p.1),mul_div_cancel₀ _ p.1.ne_zero,p.1.ne_zero⟩
  invFun p := (Units.mk0 _ p.property.2,p.val.1)
  left_inv p := by ext <;> rfl
  right_inv p := by
    rcases p with ⟨⟨c,u,v⟩,h,hu⟩
    change u*v = s c at h
    change u ≠ 0 at hu
    apply Subtype.ext
    change (c,u,s c / u) = (c,u,v)
    rw [← h,mul_div_cancel_left₀ _ hu]

theorem axes {X : Type} (s : X → K) (c : X) (u v : K) :
    (c,u,v) ∈ patch s ∧ (u = 0 ∨ v = 0) ↔ s c = 0 ∧ (u = 0 ∨ v = 0) := by
  change u*v = s c ∧ _ ↔ _
  constructor
  · exact fun h => ⟨h.1.symm.trans (mul_eq_zero.mpr h.2),h.2⟩
  · exact fun h => ⟨(mul_eq_zero.mpr h.2).trans h.1.symm,h.2⟩

end Suspension
end Periods.Geometry
