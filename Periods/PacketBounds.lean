import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.NoncommRing
import Periods.Asymptotics

/-!
# Quantitative conjugation estimates for the packet argument

The last step of the paper compares the Hodge cocharacter at a packet point
with its limiting value.  This file isolates the norm estimate behind that
comparison.  It does not supply the arithmetic approximation which makes
the comparison matrix super-exponentially close to the identity.
-/

noncomputable section
open Filter

namespace Periods.PacketBounds

variable {R : Type*} [NormedRing R]

/-- Expanding a conjugation around the identity bounds its error by the
distance of the conjugating unit from `1`.  No commutativity is used. -/
theorem conjugation_sub_self_norm_le (g : Rˣ) (Y : R) :
    ‖(↑g⁻¹ : R) * Y * (↑g : R) - Y‖ ≤
      (‖(↑g⁻¹ : R)‖ * ‖Y‖ * ‖(↑g : R) - 1‖) +
        (‖(↑g⁻¹ : R)‖ * ‖(↑g : R) - 1‖ * ‖Y‖) := by
  have hconj : (↑g⁻¹ : R) * Y * (↑g : R) - Y =
      ((↑g⁻¹ : R) * Y) * ((↑g : R) - 1) +
        ((↑g⁻¹ : R) - 1) * Y := by
    noncomm_ring
  have hinv : (↑g⁻¹ : R) - 1 = -((↑g⁻¹ : R) * ((↑g : R) - 1)) := by
    have hunit : (↑g⁻¹ : R) * (↑g : R) = 1 := g.inv_val
    calc
      (↑g⁻¹ : R) - 1 = (↑g⁻¹ : R) - (↑g⁻¹ : R) * (↑g : R) := by rw [hunit]
      _ = -((↑g⁻¹ : R) * ((↑g : R) - 1)) := by noncomm_ring
  have hterm₁ :
      ‖((↑g⁻¹ : R) * Y) * ((↑g : R) - 1)‖ ≤
        (‖(↑g⁻¹ : R)‖ * ‖Y‖ * ‖(↑g : R) - 1‖) := by
    calc
      _ ≤ ‖(↑g⁻¹ : R) * Y‖ * ‖(↑g : R) - 1‖ := norm_mul_le _ _
      _ ≤ (‖(↑g⁻¹ : R)‖ * ‖Y‖) * ‖(↑g : R) - 1‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
  have hinvNorm : ‖(↑g⁻¹ : R) - 1‖ ≤
      ‖(↑g⁻¹ : R)‖ * ‖(↑g : R) - 1‖ := by
    rw [hinv, norm_neg]
    exact norm_mul_le _ _
  have hterm₂ :
      ‖((↑g⁻¹ : R) - 1) * Y‖ ≤
        (‖(↑g⁻¹ : R)‖ * ‖(↑g : R) - 1‖ * ‖Y‖) := by
    calc
      _ ≤ ‖(↑g⁻¹ : R) - 1‖ * ‖Y‖ := norm_mul_le _ _
      _ ≤ (‖(↑g⁻¹ : R)‖ * ‖(↑g : R) - 1‖) * ‖Y‖ :=
        mul_le_mul_of_nonneg_right hinvNorm (norm_nonneg _)
  rw [hconj]
  calc
    ‖((↑g⁻¹ : R) * Y) * ((↑g : R) - 1) +
        ((↑g⁻¹ : R) - 1) * Y‖ ≤
        ‖((↑g⁻¹ : R) * Y) * ((↑g : R) - 1)‖ +
          ‖((↑g⁻¹ : R) - 1) * Y‖ := norm_add_le _ _
    _ ≤ (‖(↑g⁻¹ : R)‖ * ‖Y‖ * ‖(↑g : R) - 1‖) +
          (‖(↑g⁻¹ : R)‖ * ‖(↑g : R) - 1‖ * ‖Y‖) := by
      exact add_le_add hterm₁ hterm₂

/-- Super-exponential convergence of a conjugating matrix to the identity
passes to its conjugation action, provided the product of the inverse norm
and the vector norm has sublinear-exponential growth. This is the analytic
estimate applied to the Deligne cocharacter in the packet argument. -/
theorem eventually_conjugation_sub_self_superSmall
    (g : ℕ → Rˣ) (Y : ℕ → R) (β : ℝ) (hβ : β < 1)
    (hsize : ∀ᶠ n : ℕ in atTop,
      ‖(↑(g n)⁻¹ : R)‖ * ‖Y n‖ ≤ Real.exp ((n : ℝ) ^ β))
    (hclose : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ‖(↑(g n) : R) - 1‖ < Real.exp (-c * n)) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ‖(↑(g n)⁻¹ : R) * Y n * (↑(g n) : R) - Y n‖ <
        Real.exp (-c * n) := by
  intro c hc
  have hpow := Asymptotics.eventually_rpow_le_mul_nat hβ
    (by norm_num : (0 : ℝ) < 1)
  have hnat : ∀ᶠ n : ℕ in atTop, 1 ≤ n := Filter.eventually_ge_atTop 1
  filter_upwards [hsize, hclose (c + 3) (by linarith), hpow,
      hnat] with n hnsize hnclose hnpow hnat
  have hn : 0 < (n : ℝ) := by exact_mod_cast hnat
  have hnrealOne : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnat
  have htwo : (2 : ℝ) ≤ Real.exp (n : ℝ) := by
    calc
      2 ≤ (n : ℝ) + 1 := by linarith
      _ ≤ Real.exp (n : ℝ) := Real.add_one_le_exp _
  have hnclose' : ‖(↑(g n) : R) - 1‖ <
      Real.exp (-((c + 3) * (n : ℝ))) := by
    simpa only [neg_mul] using hnclose
  have hdelta := conjugation_sub_self_norm_le (g n) (Y n)
  have hterm₁ :
      ‖(↑(g n)⁻¹ : R)‖ * ‖Y n‖ * ‖(↑(g n) : R) - 1‖ <
        Real.exp ((n : ℝ) ^ β) * Real.exp (-((c + 3) * n)) := by
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hnsize (norm_nonneg _))
      (mul_lt_mul_of_pos_left hnclose' (Real.exp_pos _))
  have hterm₂ :
      ‖(↑(g n)⁻¹ : R)‖ * ‖(↑(g n) : R) - 1‖ * ‖Y n‖ <
        Real.exp ((n : ℝ) ^ β) * Real.exp (-((c + 3) * n)) := by
    calc
      _ = (‖(↑(g n)⁻¹ : R)‖ * ‖Y n‖) * ‖(↑(g n) : R) - 1‖ := by ring
      _ < Real.exp ((n : ℝ) ^ β) * Real.exp (-((c + 3) * n)) := hterm₁
  have hsum :
      (‖(↑(g n)⁻¹ : R)‖ * ‖Y n‖ * ‖(↑(g n) : R) - 1‖) +
        (‖(↑(g n)⁻¹ : R)‖ * ‖(↑(g n) : R) - 1‖ * ‖Y n‖) <
        Real.exp (-c * n) := by
    have hsum' := add_lt_add hterm₁ hterm₂
    rw [← two_mul] at hsum'
    have hexp :
        2 * (Real.exp ((n : ℝ) ^ β) * Real.exp (-((c + 3) * n))) ≤
          Real.exp (-c * n) := by
      calc
        _ ≤ Real.exp (n : ℝ) *
              (Real.exp ((n : ℝ) ^ β) * Real.exp (-((c + 3) * n))) :=
          mul_le_mul_of_nonneg_right htwo (by positivity)
        _ = Real.exp ((n : ℝ) ^ β - (c + 2) * n) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          ring
        _ ≤ Real.exp (-(c + 1) * n) := by
          apply Real.exp_le_exp.mpr
          nlinarith
        _ ≤ Real.exp (-c * n) := by
          apply Real.exp_le_exp.mpr
          nlinarith
    exact lt_of_lt_of_le hsum' hexp
  exact lt_of_le_of_lt hdelta hsum

end Periods.PacketBounds
