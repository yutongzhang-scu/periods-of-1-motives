import Periods.UniformLog
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Exponentiating the tangent constraints

All derivatives at zero of a defining equation on a one-parameter
subgroup come from iterating its invariant vector field. Stability of
the ideal and uniqueness of analytic continuation finish the argument.
-/
noncomputable section
open Filter Topology NormedSpace MvPolynomial
open scoped Matrix.Norms.Operator
namespace Periods.Transport.LogChart
open MatrixLocus HodgeWords
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}

def curve (A : Sq m) (f : Pol m) (z : ℂ) := atMatrix (exp (z • A)) f

theorem curve_deriv (A : Sq m) (f : Pol m) :
    deriv (curve A f) = curve A (field A f) := by
  funext z
  apply HasDerivAt.deriv
  unfold curve
  induction f using MvPolynomial.induction_on with
  | C a => simpa [atMatrix,derivation_C] using (hasDerivAt_const z a)
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f i hf =>
    obtain ⟨i,j⟩ := i
    have hX : HasDerivAt (fun t : ℂ => atMatrix (exp (t • A)) (X (i,j)))
        (atMatrix (exp (z • A)) (field A (X (i,j)))) z := by
      let e : Sq m →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
      have hd := e.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_exp_smul_const' A z)
      rw [field_X]
      change HasDerivAt _ (((atMatrix (exp (z • A))).toRingHom.mapMatrix
        (constant A * genericMatrix m)) i j) z
      rw [map_mul,eval_constant,eval_genericMatrix]
      simp only [atMatrix,aeval_X]
      exact hd
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    convert hf.mul hX using 1
    ring

theorem derivative_zero {A : Sq m} (h : A ∈ Lie Y)
    (n : ℕ) (f : Pol m) (hf : f ∈ closureIdeal Y) :
    iteratedDeriv n (curve A f) 0 = 0 := by
  induction n generalizing f with
  | zero =>
    rw [iteratedDeriv_zero]
    simp only [curve,zero_smul,exp_zero]
    exact one_satisfies Y f hf
  | succ n ih =>
    rw [iteratedDeriv_succ',curve_deriv]
    exact ih _ (stable h hf)

theorem exponentiate {A : Sq m} (h : A ∈ Lie Y) : satisfies Y (exp A) := by
  intro f hf
  have ha : ∀ z, AnalyticAt ℂ (curve A f) z := fun z => (entire A f).analyticAt z
  have hv : analyticOrderAt (curve A f) 0 = ⊤ := by
    have all (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt (curve A f) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr
        (fun i _ => derivative_zero h i f hf)
    by_contra hd
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hd
    have hh := all (n+1)
    rw [← hn] at hh
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hh)
  have e := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ ha).mp hv
  simpa [curve] using congrFun e 1

end Periods.Transport.LogChart
