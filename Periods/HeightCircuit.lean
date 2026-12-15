import Periods.ConjugatePacket

/-! # Linear height budgets for the two kinds of coordinates

Raw inputs are regular functions of the parameters and fixed constants.
For the new coordinates one uses either the stable reduction calculation
or a signed relation in a vector extension. The resulting cost depends
on the fixed frames and circuit size, not on the degree of the point.
-/
noncomputable section
open Real NumberField
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F] {z : F} {H B : ℝ}
  {ι : Type} {n : ℕ}

structure RelationColumn (z : F) where
  C : Profile F
  L : Profile F
  a : ℝ
  b : ℝ
  l : ℕ
  sectionFrame : C.Fits a
  kernelFrame : L.Fits b
  inf : ∀ v : InfinitePlace F, ArchColumn (v z) (exp (C.arch v + L.arch v)) l
  fin : ∀ v : FinitePlace F, FiniteColumn (v z) (exp (C.fin v + L.fin v)) l

def RelationColumn.cost (r : RelationColumn z) := r.a + r.b + log (4 * (r.l : ℝ) + 8)

theorem RelationColumn.estimate (r : RelationColumn z) : Estimate F z r.cost :=
  .delta _ _ _ _ _ _ r.sectionFrame r.kernelFrame r.inf r.fin

/-- All parameters in these three inequalities correspond to the
input frames, the polarization and the number of points in the relation. -/
inductive Source (F : Type) [Field F] [NumberField F] (B H : ℝ) : F → Prop
  | regular (z : F) (frame : height z ≤ B*H) : Source F B H z
  | tensor (z : F) (p : Pure z)
      (frame : p.H ≤ B*H) (width : (p.m:ℝ) + 2*p.a ≤ B)
      (norm : log (1+p.N) ≤ B*H) : Source F B H z
  | relation (z : F) (p : RelationColumn z)
      (frame : p.a ≤ B*H) (kernel : p.b ≤ B*H)
      (length : log (4*(p.l:ℝ)+8) ≤ B*H) : Source F B H z

def factor (B : ℝ) := B*B + 3*B

theorem factor_one (hb : 1 ≤ B) : 1 ≤ factor B := by unfold factor; nlinarith

theorem Source.estimate (s : Source F B H z) (hb : 1 ≤ B) (hh : 1 ≤ H) :
    ∃ v, Estimate F z v ∧ v ≤ factor B * H := by
  have b := zero_le_one.trans hb
  have h := zero_le_one.trans hh
  unfold factor
  cases s with
  | regular e =>
    refine ⟨_,.base z,e.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (by nlinarith) h
  | tensor p a w t =>
    refine ⟨_,.pure _ p,?_⟩
    have ca : 0 ≤ (p.m:ℝ)+2*p.a := by have := p.ha; positivity
    have d := (mul_le_mul_of_nonneg_left a ca).trans
      (mul_le_mul_of_nonneg_right w (mul_nonneg b h))
    have he : 2*p.a ≤ B*H :=
      (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans
        (w.trans (le_mul_of_one_le_right b hh))
    unfold Pure.cost
    linarith [mul_nonneg b h]
  | relation p a k t =>
    refine ⟨_,p.estimate,?_⟩
    unfold RelationColumn.cost
    linarith [mul_nonneg (mul_nonneg b b) h]

theorem Estimate.neg {z : F} {v : ℝ} (h : Estimate F z v) :
    ∃ w, Estimate F (-z) w ∧ w ≤ v := by
  refine ⟨_,.base _,?_⟩
  simpa only [height,Height.logHeight₁_neg] using h.bound

/-- A circuit has a linear logarithmic height bound, including
contributions of the integral tensors and of the fixed frame changes. -/
theorem circuit (a : ι → F) (f : Sheet.Circuit ι)
    (hb : 1 ≤ B) (hh : 1 ≤ H) (src : ∀ i, Source F B H (a i)) :
    ∃ v, Estimate F (f.eval a) v ∧ v ≤ f.cost * (factor B * H) := by
  have h : 1 ≤ factor B * H := one_le_mul_of_one_le_of_one_le (factor_one hb) hh
  induction f with
  | input i => simpa only [Sheet.Circuit.eval,Sheet.Circuit.cost,Nat.cast_one,one_mul]
      using (src i).estimate hb hh
  | add f g hf hg =>
    obtain ⟨v,e,hv⟩ := hf
    obtain ⟨w,d,hw⟩ := hg
    refine ⟨_,e.add d,?_⟩
    rw [Sheet.Circuit.cost,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  | mul f g hf hg =>
    obtain ⟨v,e,hv⟩ := hf
    obtain ⟨w,d,hw⟩ := hg
    refine ⟨_,e.mul d,?_⟩
    rw [Sheet.Circuit.cost,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    linarith
  | neg f hf =>
    obtain ⟨v,e,hv⟩ := hf
    obtain ⟨w,d,hw⟩ := e.neg
    exact ⟨w,d,hw.trans hv⟩

def coefficient (B : ℝ) (n : ℕ) := 1+2*(n:ℝ)*factor B

theorem combine {u v : ℝ} (hh : 1 ≤ H)
    (a : u ≤ (n:ℝ) * (factor B * H)) (b : v ≤ (n:ℝ) * (factor B * H)) :
    log 2 + u + v ≤ coefficient B n * H := by
  unfold coefficient
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

end Periods.Heights
