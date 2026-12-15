import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Sublinear powers and exponential estimates

The packet arguments use that powers with exponent strictly below one are
negligible compared with the scale.  This module proves the elementary
real-analysis estimates that underlie the exponent choices in §§2 and 5.
The arithmetic input (A1) still supplies the relevant exponents and
polynomial lower bounds.
-/

noncomputable section
open Filter
open scoped Topology

namespace Periods.Asymptotics

/-- For every exponent `β < 1` and every positive `ε`, `n^β` is eventually
bounded by `ε n`. -/
theorem eventually_rpow_le_mul_nat {β ε : ℝ} (hβ : β < 1) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ β ≤ ε * n := by
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - β))) atTop (𝓝 0) := by
    exact Filter.Tendsto.comp
      (tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith))
      tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually (Iio_mem_nhds hε),
      Filter.eventually_atTop.2 ⟨1, fun n hn => hn⟩] with n hn hnpos
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hratio : (n : ℝ) ^ (β - 1) < ε := by
    simpa only [show β - 1 = -(1 - β) by ring] using hn
  have hdiv : (n : ℝ) ^ β / n < ε := by
    calc
      (n : ℝ) ^ β / n = (n : ℝ) ^ (β - 1) := by
        rw [Real.rpow_sub hnreal β 1, Real.rpow_one]
      _ < ε := hratio
  exact (div_lt_iff₀ hnreal).mp hdiv |>.le

/-- A stretched exponential with sublinear exponent is eventually smaller
than any fixed positive linear exponential rate. -/
theorem eventually_exp_rpow_le_exp_mul {β c : ℝ} (hβ : β < 1) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ β) ≤ Real.exp (c * n) := by
  filter_upwards [eventually_rpow_le_mul_nat hβ hc] with n hn
  exact Real.exp_le_exp.mpr hn

/-- Sublinear exponential growth can be absorbed by a fixed exponential
decay, leaving any smaller positive decay rate. -/
theorem eventually_exp_rpow_mul_exp_neg_le_exp_neg_mul
    {β c d : ℝ} (hβ : β < 1) (hcd : d < c) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ β) * Real.exp (-c * n) ≤ Real.exp (-d * n) := by
  have hε : 0 < c - d := by linarith
  filter_upwards [eventually_rpow_le_mul_nat hβ hε] with n hn
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- A subpower factor times a super-exponentially small quantity remains
smaller than any prescribed exponential. -/
theorem eventually_exp_mul_superSmall
    {K : Type*} [NormedField K]
    (a b : ℕ → K) (β : ℝ) (hβ : β < 1)
    (ha : ∀ᶠ n : ℕ in atTop, ‖a n‖ ≤ Real.exp ((n : ℝ) ^ β))
    (hb : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ‖b n‖ < Real.exp (-c * n)) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ‖a n * b n‖ < Real.exp (-c * n) := by
  intro c hc
  filter_upwards [ha, hb (c + 1) (by linarith),
      eventually_rpow_le_mul_nat hβ (by norm_num : (0 : ℝ) < 1),
      Filter.eventually_atTop.2 ⟨0, fun n hn => hn⟩]
      with n han hbn hlinear hn
  rw [norm_mul]
  calc
    ‖a n‖ * ‖b n‖ ≤ Real.exp ((n : ℝ) ^ β) * ‖b n‖ :=
      mul_le_mul_of_nonneg_right han (norm_nonneg _)
    _ < Real.exp ((n : ℝ) ^ β) * Real.exp (-(c + 1) * n) :=
      mul_lt_mul_of_pos_left hbn (Real.exp_pos _)
    _ ≤ Real.exp (-c * n) := by
      rw [← Real.exp_add]
      have hpow : (n : ℝ) ^ β ≤ (n : ℝ) := by simpa using hlinear
      apply Real.exp_le_exp.mpr
      nlinarith

end Periods.Asymptotics
