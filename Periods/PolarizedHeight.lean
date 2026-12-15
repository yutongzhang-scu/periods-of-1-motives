import Periods.ClearDenominators

/-! # The height of a pure tensor in a fixed marking (§3)

Goel, Theorem 1.1 is used only for absolute type (0,0) tensors
in smooth polarized abelian families. The norm comparison, the
specialization to integral tensors and the computation of algebraicity
from the field of definition are internal. -/
noncomputable section
open Real
namespace Periods.Heights
variable {I J W : Type} [Fintype I] [Fintype J] [Fintype W]
    {F : Type} [Field F] [NumberField F]
    {B H : ℝ} {D : ℕ}

/-- A fixed polarization evaluated on type (0,0) tensors. -/
def quadratic (P : Matrix I I ℝ) (x : I → ℚ) :=
  ∑ i, ∑ j, P i j * (x i : ℝ) * (x j : ℝ)

def normFactor (P : Matrix I I ℝ) := Real.sqrt (∑ i, ∑ j, |P i j|)

theorem normFactor_nn (P : Matrix I I ℝ) : 0 ≤ normFactor P := sqrt_nonneg _

theorem polarized_norm (P : Matrix I I ℝ) (x : I → ℚ) {u b : ℝ}
    (_hu : 0 ≤ u) (hb : 0 ≤ b) (h : u^2 = quadratic P x)
    (bound : ∀ i, |(x i : ℝ)| ≤ b) : u ≤ normFactor P * b := by
  have hn : 0 ≤ ∑ i, ∑ j, |P i j| := by positivity
  have step : u^2 ≤ (normFactor P * b)^2 := by
    rw [h,mul_pow,normFactor,Real.sq_sqrt hn,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (bound i) (abs_nonneg _))
      (bound j) (abs_nonneg _) (by positivity)
  nlinarith [mul_nonneg (normFactor_nn P) hb]

/-- Data of the rational type (0,0) summand in the chosen tensor
realization. All entries of one de Rham vector are taken over one
common number field. -/
structure PolarizedFiber (I W F : Type) [Fintype I] [Field F] [NumberField F] where
  point : W → F
  typeZero : Submodule ℚ (I → ℚ)
  polarization : Matrix I I ℝ
  norm : typeZero → ℝ
  norm_nn : ∀ t, 0 ≤ norm t
  norm_sq : ∀ t, (norm t)^2 = quadratic polarization t.val
  deRham : typeZero →ₗ[ℚ] I → F
  embedding : F →ₐ[ℚ] ℂ
  comparison : Matrix I I ℂ
  realize : ∀ t i, embedding (deRham t i) = ∑ j, comparison i j * (t.val j : ℂ)

def Clears (x : I → ℚ) (D : ℕ) := ∀ i, ∃ a : ℤ, (D:ℚ)*x i = a

namespace PolarizedFiber
variable (p : PolarizedFiber I W F)

/-- The external result, with the constant chosen for the entire
family and its frames. It is independent of the field and the fiber. -/
def Goel (B : ℝ) : Prop := ∀ (t : p.typeZero) (D : ℕ) (b : ℝ), 0 < D →
    Clears t.val D → p.norm t ≤ b →
    arrayHeight (p.deRham t) ≤ B*(1+arrayHeight p.point + log D + log (1+b))

omit [Fintype W] in
theorem algebraic (t : p.typeZero) (i : I) :
    IsAlgebraic ℚ (∑ j, p.comparison i j * (t.val j : ℂ)) := by
  rw [← p.realize]
  exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (p.deRham t i)).algHom p.embedding

omit [Fintype W] in
theorem pureheight (g : p.Goel B) (t : p.typeZero) (hD : 0 < D) (h : Clears t.val D) :
    (∀ i, IsAlgebraic ℚ (∑ j, p.comparison i j * (t.val j : ℂ))) ∧
    arrayHeight (p.deRham t) ≤ B*(1+arrayHeight p.point + log D + log (1 + p.norm t)) ∧
    ∀ b : ℝ, 0 ≤ b → (∀ i, |(t.val i : ℝ)| ≤ b) →
      p.norm t ≤ normFactor p.polarization * b :=
  ⟨p.algebraic t,g t _ _ hD h le_rfl,
    fun _ hb b => polarized_norm _ _ (p.norm_nn t) hb (p.norm_sq t) b⟩

omit [Fintype W] in
theorem integral (g : p.Goel B) (t : p.typeZero)
    (h : ∀ i, ∃ a : ℤ, t.val i = a) :
    arrayHeight (p.deRham t) ≤ B*(1+arrayHeight p.point + log (1 + p.norm t)) := by
  have hd : Clears t.val 1 := by simpa [Clears] using h
  simpa using (p.pureheight g t (by decide : 0 < 1) hd).2.1

end PolarizedFiber

def integralBudget (T : Matrix I J ℤ) (H : ℝ) := 1 + H + log (2 + (supEntry T:ℝ))

theorem budget_one (T : Matrix I J ℤ) (hh : 0 ≤ H) : 1 ≤ integralBudget T H := by
  have := log_nonneg (show (1:ℝ) ≤ 2+(supEntry T : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (supEntry T)])
  unfold integralBudget
  linarith

theorem budget_base (T : Matrix I J ℤ) (H : ℝ) : 1+H ≤ integralBudget T H :=
  le_add_of_nonneg_right (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (supEntry T)]))

theorem log_norm_budget {u t : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ B) (ht : 0 ≤ t) (h : u ≤ B*t) :
    log (1+u) ≤ B + log (2+t) := by
  have bound : 1+u ≤ (1+B)*(2+t) := by nlinarith
  apply (log_le_log (by positivity) bound).trans
  rw [log_mul (by positivity) (by positivity)]
  exact add_le_add ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)) le_rfl

end Periods.Heights
