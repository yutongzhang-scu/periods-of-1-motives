import Periods.HeightProfile
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Arithmetic scale and passage to the comparison in (A1)

All rates refer to the chosen sequence of real scales. Low bit size is
expressed via bounds on the number field degree, total degree, support
cardinality and normalized absolute logarithmic coefficient heights.
-/
noncomputable section
open Filter Topology Real Asymptotics
namespace Periods.Sheet

def Subpower (K b : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, b i ≤ K i ^ ε

def Bits {R : Type} [Field R] [NumberField R] {d : ℕ}
    (b : ℝ) (p : MvPolynomial (Fin d) R) : Prop :=
  Heights.degree R ≤ b ∧ (p.totalDegree : ℝ) ≤ b ∧ (p.support.card : ℝ) ≤ b ∧
    ∀ j ∈ p.support, Heights.height (p.coeff j) ≤ b

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The uniform approximation on a sheet implies the rate along any
chosen sequence of points in these sheets. -/
def Rapid (K : ℕ → ℝ) (y : ℕ → B) (x : B) : Prop :=
  ∀ c : ℝ, 0 < c → (fun i => y i - x) =o[atTop] (fun i => exp (-c*K i))

variable {K : ℕ → ℝ} {y : ℕ → B} {x : B}

omit [NormedSpace ℂ B] in
theorem Rapid.converges (h : Rapid K y x) (hg : Tendsto K atTop atTop) :
    Tendsto y atTop (𝓝 x) := by
  have small := (h 1 one_pos).tendsto_zero_of_tendsto
    (show Tendsto (fun i => exp (-1*K i)) atTop (𝓝 0) by
      simp only [neg_mul, one_mul]
      exact Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hg))
  have a := small.add (tendsto_const_nhds (x := x))
  simpa using a

theorem Rapid.compare (h : Rapid K y x) (hg : Tendsto K atTop atTop)
    {f : B → V} (hf : DifferentiableAt ℂ f x) : Rapid K (f ∘ y) (f x) := by
  intro c hc
  exact (hf.isBigO_sub.comp_tendsto (h.converges hg)).trans_isLittleO (h c hc)

omit [NormedSpace ℂ B] in
theorem Rapid.rate (h : Rapid K y x) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ i in atTop, ‖y i - x‖ ≤ exp (-c*K i) := by
  filter_upwards [(h c hc).bound one_pos] with i hi
  simpa only [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hi

/-- Combining Lemma 4.2 with the degree of the marking cover. -/
theorem packet_budget {K D δ α α₀ H : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (degree : D ≤ K ^ (α-α₀)) (returns : H/δ ≤ D*K^α₀) :
    H ≤ δ*K^α := by
  have hk : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have h := returns.trans (mul_le_mul_of_nonneg_right degree (Real.rpow_nonneg hk.le α₀))
  rw [← Real.rpow_add hk, sub_add_cancel] at h
  rw [mul_comm]
  exact (div_le_iff₀ hδ).mp h

end Periods.Sheet
