import Periods.CentralMarking

/-! # Bounds before constructing the last-block linear system

For a common subpower bound on the input entries, a fixed number of
matrix multiplications and pairings still have subpower complexity.
The two archimedean budgets follow uniformly for all selected minors.
-/
noncomputable section
open Module Filter Real
open scoped Matrix.Norms.Operator
namespace Periods.Packet
variable {m : Type} [Fintype m] [DecidableEq m] {b K : ℝ}

theorem entry_norm (X : Sq m) (i j : m) : ‖X i j‖ ≤ ‖X‖ := by
  change (‖X i j‖₊ : ℝ) ≤ (‖X‖₊ : ℝ)
  apply NNReal.coe_le_coe.mpr
  rw [Matrix.linfty_opNNNorm_def]
  exact (Finset.single_le_sum (f := fun j => ‖X i j‖₊) (fun _ _ => bot_le)
    (Finset.mem_univ j)).trans (Finset.le_sup (f := fun i => ∑ j, ‖X i j‖₊) (Finset.mem_univ i))

omit [DecidableEq m] in
theorem mul_size (X Y : Sq m) (hx : ∀ i j, ‖X i j‖ ≤ b) (hy : ∀ i j, ‖Y i j‖ ≤ b)
    (i j : m) : ‖(X*Y) i j‖ ≤ Fintype.card m * b^2 := by
  rw [Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _k : m, b^2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul,pow_two]
      exact mul_le_mul (hx i k) (hy k j) (norm_nonneg _) ((norm_nonneg _).trans (hx i k))
    _ = _ := by simp

theorem dual_size (L : Dual ℂ (End ℂ (m → ℂ)))
    (h : ∀ i j, ‖L (LinearMap.toMatrix'.symm (Matrix.single i j 1))‖ ≤ b)
    (X : End ℂ (m → ℂ)) : ‖L X‖ ≤ ((Fintype.card m : ℝ)^2 * b) * ‖LinearMap.toMatrix' X‖ := by
  let M := L.comp (LinearMap.toMatrix'.symm.toLinearMap)
  let A := LinearMap.toMatrix' X
  have e : L X = ∑ i, ∑ j, M (Matrix.single i j 1) * A i j := by
    rw [MatrixLocus.expand]
    simp [M,A]
  rw [e]
  calc
    _ ≤ ∑ _i : m, ∑ _j : m, b * ‖A‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      exact mul_le_mul (h _ _) (entry_norm A i j) (norm_nonneg _)
        ((norm_nonneg _).trans (h i j))
    _ = _ := by simp [A]; ring

structure Adequate (m : Type) [Fintype m] (K b : ℝ) : Prop where
  budget : ∀ n ≤ Fintype.card (Frame.Rows m),
    (n.factorial : ℝ) * ((Fintype.card m : ℝ) * b^2)^n ≤ exp K
  size : 2 * ((Fintype.card m : ℝ)^2 * b) * b * b ≤ exp K

theorem power_budget (c : ℝ) (n : ℕ) : ∀ᶠ t : ℝ in atTop, c * t^n ≤ exp t := by
  have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul c
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with t h
  change c * (t^n * exp (-t)) < 1 at h
  rw [exp_neg,← mul_assoc,← div_eq_mul_inv] at h
  exact (div_le_one (exp_pos _)).mp h.le

omit [DecidableEq m] in
theorem eventually_adequate {scale bits : ℕ → ℝ} (small : Sheet.Subpower scale bits)
    (one : ∀ i, 1 ≤ bits i) (grow : Tendsto scale atTop atTop) :
    ∀ᶠ i in atTop, Adequate m (scale i) (bits i) := by
  let N := Fintype.card (Frame.Rows m)
  let a : ℝ := Fintype.card m
  have hi : ∀ n ∈ Finset.range (N+1), ∀ᶠ i in atTop,
      ((n.factorial : ℝ)*a^n) * (scale i)^(2*n) ≤ exp (scale i) :=
    fun n _ => grow.eventually (power_budget _ _)
  have lo := grow.eventually (power_budget (2*a^2) 3)
  filter_upwards [small 1 zero_lt_one,lo,(Finset.eventually_all _).mpr hi] with i hb hl hu
  rw [Real.rpow_one] at hb
  have hn := one i
  have hs : 0 ≤ bits i := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  constructor
  · intro n hn'
    apply le_trans _ (hu n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn')))
    change (n.factorial : ℝ)*(a*bits i^2)^n ≤ _
    rw [mul_pow,← mul_assoc,pow_mul]
    gcongr
  · apply le_trans _ hl
    change 2*(a^2*bits i)*bits i*bits i ≤ _
    calc
      _ = 2*a^2 * bits i^3 := by ring
      _ ≤ _ := by gcongr

open Sheet
variable {R : Type} [Field R] [NumberField R] {d : ℕ}
abbrev PolyMatrix (m R : Type) [Field R] (d : ℕ) := Matrix m m (MvPolynomial (Fin d) R)
def sums (m : Type) [Fintype m] := 1+Fintype.card m+Fintype.card m

omit [DecidableEq m] in
theorem mul_bits (X Y : PolyMatrix m R d) (hb : 1 ≤ b) (hd : Heights.degree R ≤ b)
    (h : ∀ i j, Bits b (X i j)) (k : ∀ i j, Bits b (Y i j)) (i j : m) :
    Bits (costAt b (sums m)) ((X*Y) i j) := by
  rw [Matrix.mul_apply,sums,← cost_add,← cost_add]
  apply Bits.mono _ (cost_lo (cost_step (cost_step hb _) _) _)
  apply Bits.sum _ _ (cost_step hb 1) (hd.trans (cost_lo hb _))
  exact fun a _ => (h i a).mul (k a j) hb

omit [DecidableEq m] in
theorem pair_bits (X Y : PolyMatrix m R d) (hb : 1 ≤ b) (hd : Heights.degree R ≤ b)
    (h : ∀ i j, Bits b (X i j)) (k : ∀ i j, Bits b (Y i j)) :
    Bits (costAt b (sums m)) (∑ i, ∑ j, X i j * Y i j) := by
  rw [sums,← cost_add,← cost_add]
  apply Bits.sum _ _ (cost_step (cost_step hb 1) _) (hd.trans (cost_lo hb _)
    |>.trans (cost_lo (cost_step hb _) _))
  intro i _
  apply Bits.sum _ _ (cost_step hb 1) (hd.trans (cost_lo hb _))
  exact fun j _ => (h i j).mul (k i j) hb

end Periods.Packet
