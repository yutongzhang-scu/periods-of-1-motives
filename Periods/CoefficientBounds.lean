import Periods.PolynomialGap
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Explicit complexity of sums and products over a common number field

A single operation with two inputs costing at most b costs at most
4b³ for b ≥ 1. This coarse estimate allows a fixed number of operations
without changing the subpower property.
-/
noncomputable section
open Periods.Heights Real MvPolynomial
open scoped Pointwise
namespace Periods.Sheet
variable {R : Type} [Field R] [NumberField R] {d : ℕ} {a b : ℝ}
    {p q : MvPolynomial (Fin d) R}

theorem height_add (x y : R) : height (x+y) ≤ 1 + height x + height y := by
  have h := height_sub x (-y)
  have e : height (-y) = height y := by simp [height, Height.logHeight₁_neg]
  rw [e, sub_neg_eq_add] at h
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem height_sum {ι : Type} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, height (f i) ≤ a) :
    height (∑ i ∈ s, f i) ≤ (s.card : ℝ) * (1+a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    apply (height_add _ _).trans
    linarith [h i (Finset.mem_insert_self i s),ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]

def step (b : ℝ) := 4*b^3

theorem cost (hb : 1 ≤ b) : 1+2*b ≤ step b ∧ b*b ≤ step b ∧ b*b*(1+2*b) ≤ step b := by
  have h : 0 ≤ b := by linarith
  have s : 1 ≤ b*b := one_le_mul_of_one_le_of_one_le hb hb
  have t : b*b*(1+2*b) ≤ step b := by
    unfold step
    nlinarith [mul_nonneg (mul_self_nonneg b) (sub_nonneg.mpr hb)]
  exact ⟨(le_mul_of_one_le_left (by positivity) s).trans t,
    (le_mul_of_one_le_right (mul_self_nonneg b) (by linarith)).trans t,t⟩

theorem step_ge (hb : 1 ≤ b) : b ≤ step b := (show b ≤ 1+2*b by linarith).trans (cost hb).1

theorem Bits.mono (h : Bits a p) (e : a ≤ b) : Bits b p :=
  ⟨h.1.trans e,h.2.1.trans e,h.2.2.1.trans e,fun j hj => (h.2.2.2 j hj).trans e⟩

theorem Bits.coeff (h : Bits b p) (j) : height (p.coeff j) ≤ b := by
  by_cases e : j ∈ p.support
  · exact h.2.2.2 _ e
  rw [notMem_support_iff.mp e]
  simpa [height] using (degree_pos R).le.trans h.1

theorem Bits.neg (h : Bits b p) : Bits b (-p) := by
  unfold Bits
  rw [totalDegree_neg,support_neg]
  exact ⟨h.1,h.2.1,h.2.2.1,fun j hj => by
    simpa [coeff_neg,height,Height.logHeight₁_neg] using h.2.2.2 j hj⟩

theorem Bits.add (h : Bits b p) (k : Bits b q) (hb : 1 ≤ b) : Bits (step b) (p+q) := by
  have h' := step_ge hb
  refine ⟨h.1.trans h',?_,?_,?_⟩
  · have e := Nat.cast_le (α := ℝ) |>.mpr (totalDegree_add p q)
    rw [Nat.cast_max] at e
    exact e.trans ((max_le h.2.1 k.2.1).trans h')
  · have e : ((p+q).support.card : ℝ) ≤ p.support.card + (q.support.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card support_add).trans (Finset.card_union_le _ _)
    linarith [h.2.2.1,k.2.2.1,(cost hb).1]
  · intro j _
    change height (p.coeff j + q.coeff j) ≤ _
    linarith [height_add (p.coeff j) (q.coeff j),h.coeff j,k.coeff j,(cost hb).1]

theorem Bits.mul (h : Bits b p) (k : Bits b q) (hb : 1 ≤ b) : Bits (step b) (p*q) := by
  have pos : 0 ≤ b := by linarith
  have card : ((p.support.card : ℝ) * q.support.card) ≤ b*b :=
    mul_le_mul h.2.2.1 k.2.2.1 (by positivity) pos
  refine ⟨h.1.trans (step_ge hb),?_,?_,?_⟩
  · have e := Nat.cast_le (α := ℝ) |>.mpr (totalDegree_mul p q)
    rw [Nat.cast_add] at e
    linarith [h.2.1,k.2.1,(cost hb).1]
  · refine le_trans ?_ (card.trans (cost hb).2.1)
    exact_mod_cast (Finset.card_le_card (support_mul p q)).trans Finset.card_add_le
  intro j _
  let s := (Finset.antidiagonal j).filter (fun a => a ∈ p.support ×ˢ q.support)
  let f := fun a : (Fin d →₀ ℕ) × (Fin d →₀ ℕ) => p.coeff a.1 * q.coeff a.2
  have eq : (p*q).coeff j = ∑ a ∈ s, f a := by
    rw [coeff_mul]
    symm
    apply Finset.sum_filter_of_ne
    intro a _ ha
    rw [Finset.mem_product,mem_support_iff,mem_support_iff]
    exact ⟨left_ne_zero_of_mul ha,right_ne_zero_of_mul ha⟩
  have hs : (s.card : ℝ) ≤ b*b := by
    have e := Finset.card_le_card (show s ⊆ p.support ×ˢ q.support from
      fun _ ha => (Finset.mem_filter.mp ha).2)
    rw [Finset.card_product] at e
    exact (show (s.card : ℝ) ≤ p.support.card * (q.support.card : ℝ) by exact_mod_cast e).trans card
  rw [eq]
  apply (height_sum (a := 2*b) s f ?_).trans
  · exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans (cost hb).2.2
  intro a _
  exact (height_mul _ _).trans (by rw [two_mul]; exact add_le_add (h.coeff _) (k.coeff _))

end Periods.Sheet
