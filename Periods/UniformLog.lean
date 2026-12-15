import Periods.OrbitFrame
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! # A common logarithm neighborhood for varying algebraic groups

An alternative to taking the logarithm in the polynomial representation.
For a matrix X close to zero and a polynomial f of bounded degree the
entire function f(exp(zX)) has exponential type less than 1. It vanishes
on all natural numbers if exp X belongs to the group and f is an
equation. The only external analysis input is Carlson's uniqueness
theorem with the strict bound 1 < π. -/
noncomputable section
open Module Filter Topology NormedSpace MvPolynomial
open scoped Matrix.Norms.Operator
namespace Periods.Transport.LogChart
open MatrixLocus
variable {m : Type} [Fintype m] [DecidableEq m] {d : ℕ}

/-- Carlson's theorem in a restricted range of exponential types. -/
def Carlson : Prop :=
  ∀ (f : ℂ → ℂ) (C : ℝ), Differentiable ℂ f →
    (∀ z, ‖f z‖ ≤ C * Real.exp ‖z‖) → (∀ n : ℕ, f n = 0) → ∀ z, f z = 0

theorem exp_bound [Nonempty m] (A : Sq m) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  rw [Real.exp_eq_exp_ℝ]
  apply (expSeries_hasSum_exp (𝕂 := ℝ) A).norm_le_of_bounded
    (expSeries_hasSum_exp (𝕂 := ℝ) ‖A‖)
  intro i
  rw [expSeries_apply_eq,expSeries_apply_eq,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

omit [Fintype m] [DecidableEq m] in
theorem polynomial_bound (f : Pol m) (A : Sq m) {r : ℝ} (hr : 1 ≤ r)
    (h : ∀ i j, ‖A i j‖ ≤ r) :
    ‖atMatrix A f‖ ≤ (∑ a ∈ f.support, ‖f.coeff a‖) * r^f.totalDegree := by
  rw [atMatrix,aeval_def,eval₂_eq,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a ha
  rw [norm_mul,norm_prod]
  change ‖f.coeff a‖ * _ ≤ _
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    _ ≤ ∏ i ∈ a.support, r^(a i) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h _ _) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hr (le_totalDegree ha)

theorem entire (A : Sq m) (f : Pol m) :
    Differentiable ℂ (fun z : ℂ => atMatrix (exp (z • A)) f) := by
  intro z
  induction f using MvPolynomial.induction_on with
  | C a => simp [atMatrix]
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul]
    apply hf.mul
    let e : Sq m →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i.1 i.2)
    simp only [atMatrix,aeval_X]
    exact (e.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const A z)).differentiableAt

theorem derivative (A : Sq m) (f : Pol m) :
    HasDerivAt (fun z : ℂ => atMatrix (exp (z • A)) f) (atMatrix 1 (field A f)) 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa [atMatrix,derivation_C] using (hasDerivAt_const (0 : ℂ) a)
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    obtain ⟨i,j⟩ := i
    have hX : HasDerivAt (fun z : ℂ => atMatrix (exp (z • A)) (X (i,j)))
        (atMatrix 1 (field A (X (i,j)))) 0 := by
      have h := Orbit.entry i j A
      change atMatrix 1 (field A (X (i,j))) = _ at h
      rw [h]
      let e : Sq m →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
      have hd := e.hasFDerivAt.comp_hasDerivAt (0:ℂ) (hasDerivAt_exp_smul_const A (0:ℂ))
      rw [zero_smul,exp_zero,one_mul] at hd
      simp only [atMatrix,aeval_X]
      exact hd
    have hh := hf.mul hX
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    simp only [zero_smul,exp_zero] at hh
    convert hh using 1
    ring

theorem vanishes (u : Carlson) [Nonempty m] (A : Sq m) (small : d * ‖A‖ ≤ 1)
    (f : Pol m) (deg : f.totalDegree ≤ d) (powers : ∀ n : ℕ, atMatrix ((exp A)^n) f = 0) :
    ∀ z : ℂ, atMatrix (exp (z • A)) f = 0 := by
  apply u _ (∑ a ∈ f.support, ‖f.coeff a‖) (entire A f)
  · intro z
    have hr : 1 ≤ Real.exp ‖z • A‖ := Real.one_le_exp (norm_nonneg _)
    apply (polynomial_bound f _ hr (fun i j =>
      (Packet.entry_norm _ i j).trans (exp_bound (z • A)))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← Real.exp_nat_mul,Real.exp_le_exp,norm_smul,mul_left_comm]
    have a := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr deg : (f.totalDegree : ℝ) ≤ d)
      (norm_nonneg A)).trans small
    exact (mul_le_mul_of_nonneg_left a (norm_nonneg z)).trans_eq (mul_one _)
  · intro n
    rw [Nat.cast_smul_eq_nsmul]
    erw [exp_nsmul n A]
    exact powers n

theorem tangent_log (u : Carlson) {I : Ideal (Pol m)} (gen : Elimination.byDegree I d)
    (A : Sq m) (small : d * ‖A‖ ≤ 1)
    (powers : ∀ n : ℕ, ∀ f ∈ I, atMatrix ((exp A)^n) f = 0) :
    A ∈ tangent I := by
  cases isEmpty_or_nonempty m with
  | inl h =>
    rw [Subsingleton.elim A 0]
    exact Submodule.zero_mem _
  | inr h =>
    have unit : ∀ f ∈ I, atMatrix 1 f = 0 := by simpa using powers 0
    rw [Orbit.tangent_iff unit (PolynomialSpace.gen I d) (PolynomialSpace.generate I gen).symm]
    intro a
    let f := PolynomialSpace.gen I d a
    have hI : f ∈ I := (PolynomialSpace.mem_eq I _).mp a.property
    have hd : f.totalDegree ≤ d := (mem_restrictTotalDegree _ _ _).mp a.val.property
    have he := funext (vanishes u A small f hd (fun n => powers n f hI))
    have hv := derivative A f
    rw [he] at hv
    exact hv.unique (hasDerivAt_const 0 0)

/-- Every sufficiently close matrix has a short logarithm. The radius
is independent of all algebraic subgroups. -/
theorem short (d : ℕ) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ g : Sq m in 𝓝 1, ∃ A : Sq m, exp A = g ∧ ‖A‖ < r ∧ d * ‖A‖ ≤ 1 := by
  have h : HasStrictFDerivAt exp
      (ContinuousLinearEquiv.refl ℂ (Sq m) : Sq m →L[ℂ] Sq m) 0 := hasStrictFDerivAt_exp_zero
  have e := h.map_nhds_eq_of_equiv
  rw [exp_zero] at e
  erw [← e]
  rw [Filter.eventually_map]
  have a : ContinuousAt (fun A : Sq m => (d:ℝ) * ‖A‖) 0 := by fun_prop
  filter_upwards [Metric.ball_mem_nhds (0 : Sq m) hr,
    a.eventually (gt_mem_nhds (show (d:ℝ) * ‖(0 : Sq m)‖ < 1 by simp))] with A ha hA
  exact ⟨A,rfl,by simpa using ha,le_of_lt hA⟩

end Periods.Transport.LogChart
