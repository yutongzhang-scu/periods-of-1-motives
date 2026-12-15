import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Tactic.Linarith

/-! # Local estimates for the lifted relations in §4

The bound on D initially depends on the whole morphism. Iteration eliminates
that bound from the conclusion, both at infinity and at a place above p. -/

noncomputable section
open Filter Topology
namespace Periods.Heights

variable {A V : Type*} [AddCommGroup A] [NormedAddCommGroup V]
    (D : A → V) {E M : ℝ}

theorem defect_iteration
    (h : ∀ x y, ‖D x + D y - D (x+y)‖ ≤ E) (x : A) (n : ℕ) :
    ‖(n+1) • D x - D ((n+1) • x)‖ ≤ (n : ℝ) * E := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul x _]
    have eq : (n+1) • D x + D x - D ((n+1) • x + x) =
        ((n+1) • D x - D ((n+1) • x)) +
          (D ((n+1) • x) + D x - D ((n+1) • x + x)) := by abel
    rw [eq, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih (h _ _))

/-- Archimedean homogenization. -/
theorem arch_defect (hM : ∀ x, ‖D x‖ ≤ M)
    (h : ∀ x y, ‖D x + D y - D (x+y)‖ ≤ E)
    (scale : ∀ (n : ℕ) (v : V), ‖n • v‖ = (n : ℝ) * ‖v‖) (x : A) :
    ‖D x‖ ≤ E := by
  by_contra! hx
  obtain ⟨n, hn⟩ := exists_nat_gt (M / (‖D x‖ - E))
  have lt := (div_lt_iff₀ (sub_pos.mpr hx)).mp hn
  have b := (norm_sub_norm_le ((n+1) • D x) (D ((n+1) • x))).trans
    (defect_iteration D h x n)
  rw [scale, Nat.cast_add, Nat.cast_one] at b
  nlinarith [norm_nonneg (D x), hM ((n+1) • x)]

theorem ultra_iteration (ultra : ∀ a b : V, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hE : 0 ≤ E) (h : ∀ x y, ‖D x + D y - D (x+y)‖ ≤ E)
    (x : A) (n : ℕ) (hn : 0 < n) :
    ‖n • D x - D (n • x)‖ ≤ E := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n = 0
    · simp [hz, hE]
    rw [succ_nsmul, succ_nsmul x _]
    have eq : n • D x + D x - D (n • x + x) =
        (n • D x - D (n • x)) + (D (n • x) + D x - D (n • x + x)) := by abel
    rw [eq]
    exact (ultra _ _).trans (max_le (ih (by omega)) (h _ _))

/-- Ultrametric homogenization. The division points can vary with a.
The scale r denotes the local absolute value of p. -/
theorem finite_defect (ultra : ∀ a b : V, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (hM : ∀ x, ‖D x‖ ≤ M) (hE : 0 ≤ E)
    (h : ∀ x y, ‖D x + D y - D (x+y)‖ ≤ E)
    (p : ℕ) (hp : 0 < p) (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (scale : ∀ (a : ℕ) (v : V), ‖(p^a) • v‖ = r^a * ‖v‖)
    (divisible : ∀ (a : ℕ) (x : A), ∃ y, (p^a) • y = x) (x : A) :
    ‖D x‖ ≤ E := by
  by_contra! hx
  have ht : Tendsto (fun n : ℕ => r^n * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const M
  obtain ⟨a, ha⟩ := (ht.eventually (gt_mem_nhds (hE.trans_lt hx))).exists
  obtain ⟨y, hy⟩ := divisible a x
  have b := ultra_iteration D ultra hE h y (p^a) (pow_pos hp _)
  rw [hy, norm_sub_rev] at b
  have l : ‖(p^a) • D y‖ < ‖D x‖ := by
    rw [scale]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM y) (pow_nonneg hr a)) ha
  have t := ultra (D x - (p^a) • D y) ((p^a) • D y)
  rw [sub_add_cancel] at t
  exact (not_lt_of_ge t) (max_lt (b.trans_lt hx) l)

/-- Algebraic defect identity for sections of the two vector extensions. -/
theorem section_defect {B X Y : Type*} [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
    (s : A → X) (t : B → Y) (F : X →+ Y) (f : A →+ B) (x y : A) :
    let d := fun z => F (s z) - t (f z)
    d x + d y - d (x+y) =
      F (s x + s y - s (x+y)) - (t (f x) + t (f y) - t (f x + f y)) := by
  simp only [map_add, map_sub]
  abel

end Periods.Heights

