import Periods.MarkedReturn
import Periods.PacketHeights

/-! # Constructing scalar comparisons from the marked fiber data

The de Rham expression has inputs of three specified kinds. A regular
entry comes from a fixed frame on the base. All other leaves require
the pure integral comparison or the local vector-extension calculation.
The new coordinate is evaluated by the circuit and is never supplied
with its own height bound. -/
noncomputable section
open Real
namespace Periods.Packet
open Arithmetic Orbit

variable {K α B C : ℝ} {p : Return K α} {N : ℕ} {m ι Γ : Type}
    [Fintype m] [DecidableEq m] {G : Γ → Matrix m m ℚ_[2]} {Y : ι → Sq m}

/-- A common extension containing the realized coordinates. -/
structure FieldLift (p : Return K α) (B : ℝ) where
  L : Type
  [field : Field L]
  [nf : NumberField L]
  [algebra : Algebra p.F L]
  σ : Emb L
  original : restrict p.F σ ∈ p.P
  rank : ℕ
  regular : Fin rank → p.F
  frame : ∀ i, Heights.height (algebraMap p.F L (regular i)) ≤ B*p.H

attribute [instance] FieldLift.field FieldLift.nf FieldLift.algebra

inductive Leaf (l : FieldLift p B) : l.L → Prop
  | frame (i : Fin l.rank) : Leaf l (algebraMap p.F l.L (l.regular i))
  | transported {z : l.L} (h : Heights.Transported l.L K B p.H z) : Leaf l z
  | tensor (z : l.L) (q : Heights.Pure z)
      (frame : q.H ≤ B*p.H) (width : (q.m:ℝ) + 2*q.a ≤ B)
      (norm : log (1+q.N) ≤ B*p.H) : Leaf l z
  | relation (z : l.L) (q : Heights.RelationColumn z)
      (frame : q.a ≤ B*p.H) (kernel : q.b ≤ B*p.H)
      (length : log (4*(q.l:ℝ)+8) ≤ B*p.H) : Leaf l z

theorem Leaf.source {l : FieldLift p B} {z : l.L} (h : Leaf l z) :
    Heights.Source l.L B p.H z := by
  cases h with
  | frame i => exact .regular _ (l.frame i)
  | transported h => exact .regular _ (h.bound p.hK (zero_le_one.trans p.hh))
  | tensor => exact .tensor _ (by assumption) (by assumption) (by assumption) (by assumption)
  | relation => exact .relation _ (by assumption) (by assumption) (by assumption) (by assumption)

/-- The horizontal frame values are complex. Conjugation of a class or
of a morphism is supplied at all lifts. Only the comparison at the
original marking and the regular evaluation enter the equality test. -/
structure ScalarData (G : Γ → Matrix m m ℚ_[2]) (Y : ι → Sq m)
    (p : Return K α) (B : ℝ) (N : ℕ) (x y : ℂ) where
  lift : FieldLift p B
  T : Type
  W : Type
  [group : Group Γ]
  [act : MulAction Γ W]
  realize : T → W
  inj : Function.Injective realize
  tensor : T
  stabilizer : Stabilizer G Y T W realize tensor
  conjugate : Emb lift.L → T
  transport : ∀ e ∈ lifts lift.L p.P, ∃ g : Γ, realize (conjugate e) = g • realize tensor
  σExpr : Sheet.Circuit (Fin lift.rank)
  exprLength : σExpr.cost ≤ N
  horizontal : Emb p.F → T → Fin lift.rank → ℂ
  left : lift.σ (algebraMap p.F lift.L (σExpr.eval lift.regular)) = x
  inputs : ℕ
  data : Fin inputs → lift.L
  sources : ∀ i, Leaf lift (data i)
  dRExpr : Sheet.Circuit (Fin inputs)
  deRhamLength : dRExpr.cost ≤ N
  right : lift.σ (dRExpr.eval data) = y
  comparison : ∀ e ∈ lifts lift.L p.P, e (dRExpr.eval data) =
    σExpr.eval (horizontal (restrict p.F e) (conjugate e))
  M : ℝ
  big : 2 ≤ M
  size : M ^ N ≤ exp K
  first : ∀ e ∈ p.P, ∀ j, ‖e (lift.regular j)‖ ≤ M
  second : ∀ e ∈ p.P, ∀ j, ‖horizontal e tensor j‖ ≤ M
  close : ∀ e ∈ p.P, ∀ j, ‖e (lift.regular j) - horizontal e tensor j‖ ≤ exp (-2*K)

namespace ScalarData
variable {x y : ℂ} (s : ScalarData G Y p B N x y)

theorem regular (hb : 1 ≤ B) : ∃ u,
    Heights.Estimate s.lift.L (algebraMap p.F s.lift.L (s.σExpr.eval s.lift.regular)) u ∧
      u ≤ N * (Heights.factor B * p.H) := by
  rw [Sheet.Circuit.map]
  obtain ⟨u,h,e⟩ := Heights.circuit (algebraMap p.F s.lift.L ∘ s.lift.regular) s.σExpr hb p.hh
    (fun i => .regular _ (s.lift.frame i))
  exact ⟨u,h,e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.exprLength)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le (Heights.factor_one hb) p.hh)))⟩

theorem deRham (hb : 1 ≤ B) : ∃ u,
    Heights.Estimate s.lift.L (s.dRExpr.eval s.data) u ∧ u ≤ N * (Heights.factor B * p.H) := by
  obtain ⟨u,h,e⟩ := Heights.circuit s.data s.dRExpr hb p.hh (fun i => (s.sources i).source)
  exact ⟨u,h,e.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr s.deRhamLength)
    (zero_le_one.trans (one_le_mul_of_one_le_of_one_le (Heights.factor_one hb) p.hh)))⟩

include s in
theorem coordinate (mt : Matching Y G) (hb : 1 ≤ B) (hc : Heights.coefficient B N ≤ C) :
    Nonempty (PacketCoordinate K α C x y) := by
  let := s.group
  let := s.act
  obtain ⟨u,hu,bu⟩ := s.regular hb
  obtain ⟨v,hv,bv⟩ := s.deRham hb
  exact ⟨{
    F := p.F
    L := s.lift.L
    P := p.P
    nonempty := ⟨_,s.lift.original⟩
    σ := s.lift.σ
    original := s.lift.original
    a := s.σExpr.eval s.lift.regular
    b := s.dRExpr.eval s.data
    left := s.left
    right := s.right
    δ := p.δ
    pos := p.pos
    minMass := p.massBound
    H := p.H
    D := p.degree
    α₀ := p.α₀
    scale := p.hK
    degreeBound := p.degreeBound
    returns := p.heightMass
    u := u
    v := v
    regularHeight := hu
    comparisonHeight := hv
    cost := (Heights.combine p.hh bu bv).trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans p.hh))
    T := s.T
    W := s.W
    Γ := Γ
    realize := s.realize
    faithful := s.inj
    tensor := s.tensor
    fixed := s.stabilizer.arithmetic mt
    conjugate := s.conjugate
    transport := s.transport
    ι := Fin s.lift.rank
    expression := s.σExpr
    regular := fun e _ => e ∘ s.lift.regular
    horizontal := s.horizontal
    regularEval := fun e _ => s.σExpr.map s.lift.regular e
    conjugateEval := s.comparison
    M := s.M
    big := s.big
    size := (pow_le_pow_right₀ (le_trans (by norm_num) s.big) s.exprLength).trans s.size
    first := s.first
    second := s.second
    close := s.close }⟩

end ScalarData
end Periods.Packet
