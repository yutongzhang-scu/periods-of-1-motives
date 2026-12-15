import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Periods.Asymptotics

/-!
# Exactness from the packet gap

This file isolates two formal steps used near the end of the packet argument.
The first is the numerical implication from the subexponential approximation
and the polynomial gap to eventual exact vanishing. The second is the
finite-dimensional linear-algebra criterion that detects membership in a
subspace by its annihilator.
-/

noncomputable section
open Filter
open Module

namespace Periods.PacketExactness

/-- A polynomial-gap lower bound and an exponentially smaller upper bound
force eventual exact vanishing. In the paper, the lower bound is supplied by
(A1), while the upper bound comes from the super-exponential approximation
after clearing factors of subpower size. -/
theorem eventually_zero_of_exp_gap_norm {K : Type*} [NormedField K]
    (z : ℕ → K) (γ : ℝ)
    (hγ₁ : γ < 1)
    (hgap : ∀ᶠ n : ℕ in atTop,
      z n = 0 ∨ Real.exp (-((n : ℝ) ^ γ)) ≤ ‖z n‖)
    (hsmall : ∀ᶠ n : ℕ in atTop, ‖z n‖ < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, z n = 0 := by
  filter_upwards [hgap, hsmall, Filter.eventually_atTop.2 ⟨2, fun n hn => hn⟩]
    with n hgap hsmall hn
  rcases hgap with hz | hnonzero
  · exact hz
  · have hnreal : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn)
    have hpow : (n : ℝ) ^ γ < (n : ℝ) := by
      calc
        (n : ℝ) ^ γ < (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt hnreal hγ₁
        _ = (n : ℝ) := by rw [Real.rpow_one]
    have hexp : Real.exp (-(n : ℝ)) < Real.exp (-((n : ℝ) ^ γ)) := by
      apply Real.exp_lt_exp.mpr
      linarith
    have : Real.exp (-((n : ℝ) ^ γ)) ≤ ‖z n‖ := hnonzero
    linarith

/-- Clearing a denominator of subexponential size preserves the packet
gap argument.  The numerator has the polynomial gap, the denominator is
nonzero and grows at most like `exp(n^β)` for some `β < 1`, and the
quotient is exponentially smaller than `exp(-2n)`.  Therefore the
numerator, and hence the quotient, is eventually zero.  This is the
quantitative step used when Cramer's rule produces a rational function of
low bit size. -/
theorem eventually_zero_of_scaled_exp_gap_norm {K : Type*} [NormedField K]
    (numerator denominator quotient : ℕ → K) (γ β : ℝ)
    (hγ : γ < 1) (hβ : β < 1)
    (hgap : ∀ᶠ n : ℕ in atTop,
      numerator n = 0 ∨ Real.exp (-((n : ℝ) ^ γ)) ≤ ‖numerator n‖)
    (hdenom : ∀ᶠ n : ℕ in atTop,
      ‖denominator n‖ ≤ Real.exp ((n : ℝ) ^ β))
    (hne : ∀ᶠ n : ℕ in atTop, denominator n ≠ 0)
    (hquot : ∀ᶠ n : ℕ in atTop,
      numerator n = denominator n * quotient n)
    (hsmall : ∀ᶠ n : ℕ in atTop,
      ‖quotient n‖ < Real.exp (-2 * (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, quotient n = 0 := by
  filter_upwards [hgap, hdenom, hne, hquot, hsmall,
      Filter.eventually_atTop.2 ⟨2, fun n hn => hn⟩]
    with n hgap hdenom hne hquot hsmall hn
  have hnreal : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hn)
  have hpowγ : (n : ℝ) ^ γ < (n : ℝ) := by
    calc
      (n : ℝ) ^ γ < (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hnreal hγ
      _ = (n : ℝ) := by rw [Real.rpow_one]
  have hpowβ : (n : ℝ) ^ β < (n : ℝ) := by
    calc
      (n : ℝ) ^ β < (n : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hnreal hβ
      _ = (n : ℝ) := by rw [Real.rpow_one]
  have hscaled : ‖numerator n‖ < Real.exp (-(n : ℝ)) := by
    rw [hquot, norm_mul]
    calc
      ‖denominator n‖ * ‖quotient n‖ ≤
          Real.exp ((n : ℝ) ^ β) * ‖quotient n‖ :=
        mul_le_mul_of_nonneg_right hdenom (norm_nonneg _)
      _ < Real.exp ((n : ℝ) ^ β) * Real.exp (-2 * (n : ℝ)) :=
        mul_lt_mul_of_pos_left hsmall (Real.exp_pos _)
      _ = Real.exp ((n : ℝ) ^ β - 2 * (n : ℝ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ < Real.exp (-(n : ℝ)) := by
        apply Real.exp_lt_exp.mpr
        linarith
  rcases hgap with hz | hgap
  · have hprod : denominator n * quotient n = 0 := hquot.symm.trans hz
    exact (mul_eq_zero.mp hprod).resolve_left hne
  · have hexp : Real.exp (-(n : ℝ)) <
        Real.exp (-((n : ℝ) ^ γ)) := by
      apply Real.exp_lt_exp.mpr
      linarith
    have : Real.exp (-((n : ℝ) ^ γ)) ≤ ‖numerator n‖ := hgap
    linarith

/-- The full scale-separation step used after Cramer's rule in §5.
The denominator grows like a sublinear exponential and the quotient is
smaller than every fixed linear exponential. Their product is therefore
smaller than the polynomial-gap scale, forcing the numerator to vanish.
Together with a nonzero denominator this forces the quotient itself to
vanish. -/
theorem eventually_zero_of_subpower_scaled_exp_gap_norm
    {K : Type*} [NormedField K]
    (numerator denominator quotient : ℕ → K) (γ β : ℝ)
    (hγ : γ < 1) (hβ : β < 1)
    (hgap : ∀ᶠ n : ℕ in atTop,
      numerator n = 0 ∨ Real.exp (-((n : ℝ) ^ γ)) ≤ ‖numerator n‖)
    (hdenom : ∀ᶠ n : ℕ in atTop,
      ‖denominator n‖ ≤ Real.exp ((n : ℝ) ^ β))
    (hne : ∀ᶠ n : ℕ in atTop, denominator n ≠ 0)
    (hrepresentation : ∀ n,
      numerator n = denominator n * quotient n)
    (hsuperSmall : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
      ‖quotient n‖ < Real.exp (-c * n)) :
    ∀ᶠ n : ℕ in atTop, quotient n = 0 := by
  have hproduct := Asymptotics.eventually_exp_mul_superSmall
    denominator quotient β hβ hdenom hsuperSmall
  have hnumSmall : ∀ᶠ n : ℕ in atTop,
      ‖numerator n‖ < Real.exp (-(n : ℝ)) := by
    filter_upwards [hproduct 1 (by norm_num : (0 : ℝ) < 1)] with n hn
    rw [hrepresentation n, norm_mul]
    simpa using hn
  have hnumZero := eventually_zero_of_exp_gap_norm
    numerator γ hγ hgap hnumSmall
  filter_upwards [hnumZero, hne] with n hn hden
  have hprod : denominator n * quotient n = 0 :=
    (hrepresentation n).symm.trans hn
  exact (mul_eq_zero.mp hprod).resolve_left hden

/-- Real-valued version of `eventually_zero_of_exp_gap_norm`. -/
theorem eventually_zero_of_exp_gap (z : ℕ → ℝ) (γ : ℝ)
    (hγ₁ : γ < 1)
    (hgap : ∀ᶠ n : ℕ in atTop,
      z n = 0 ∨ Real.exp (-((n : ℝ) ^ γ)) ≤ |z n|)
    (hsmall : ∀ᶠ n : ℕ in atTop, |z n| < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, z n = 0 := by
  apply eventually_zero_of_exp_gap_norm z γ hγ₁
  · filter_upwards [hgap] with n hn
    rcases hn with hz | hn
    · exact Or.inl hz
    · exact Or.inr (by simpa [Real.norm_eq_abs] using hn)
  · filter_upwards [hsmall] with n hn
    simpa [Real.norm_eq_abs] using hn

/-- If every functional annihilating a subspace also annihilates a vector,
then the vector belongs to the subspace. -/
theorem mem_of_annihilator_vanishes {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (W : Submodule K V) (v : V)
    (h : ∀ φ : Module.Dual K V, φ ∈ W.dualAnnihilator → φ v = 0) :
    v ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W v).mp h

/-- A finite basis of the annihilator suffices to detect membership. This is
the finite-coordinate form used in the packet argument. -/
theorem mem_of_annihilator_basis_vanishes {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι]
    (W : Submodule K V) (v : V)
    (b : Basis ι K W.dualAnnihilator)
    (h : ∀ i, (b i : Module.Dual K V) v = 0) :
    v ∈ W := by
  apply mem_of_annihilator_vanishes W v
  intro φ hφ
  let ev : W.dualAnnihilator →ₗ[K] K :=
    (Module.Dual.eval K V v).comp W.dualAnnihilator.subtype
  have heval := congrArg ev (b.sum_repr ⟨φ, hφ⟩)
  change ev ⟨φ, hφ⟩ = 0
  rw [← heval]
  rw [map_sum]
  simp [ev, Module.Dual.eval_apply, h]

/-- The packet exactness mechanism for a finite-dimensional quotient: if each
member of a finite annihilator basis is eventually zero on a sequence, then
the sequence is eventually in the represented subspace. -/
theorem eventually_mem_of_annihilator_basis_vanishes {K V ι α : Type*}
    [Field K] [AddCommGroup V] [Module K V] [Fintype ι]
    (l : Filter α) (W : Submodule K V)
    (b : Basis ι K W.dualAnnihilator) (v : α → V)
    (h : ∀ i, ∀ᶠ x in l, (b i : Module.Dual K V) (v x) = 0) :
    ∀ᶠ x in l, v x ∈ W := by
  have hAll : ∀ᶠ x in l, ∀ i, (b i : Module.Dual K V) (v x) = 0 :=
    Filter.eventually_all.mpr h
  filter_upwards [hAll] with x hx
  exact mem_of_annihilator_basis_vanishes W (v x) b hx

/-- Combining the polynomial gap estimate with super-exponential smallness
for finitely many annihilator coordinates yields eventual membership in the
subspace. -/
theorem eventually_mem_of_annihilator_exp_gap {V ι : Type*}
    [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (W : Submodule ℝ V) (b : Basis ι ℝ W.dualAnnihilator)
    (v : ℕ → V) (γ : ℝ) (hγ : γ < 1)
    (hgap : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i : Module.Dual ℝ V) (v n) = 0 ∨
        Real.exp (-((n : ℝ) ^ γ)) ≤ |(b i : Module.Dual ℝ V) (v n)|)
    (hsmall : ∀ i, ∀ᶠ n : ℕ in atTop,
      |(b i : Module.Dual ℝ V) (v n)| < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, v n ∈ W := by
  apply eventually_mem_of_annihilator_basis_vanishes (atTop : Filter ℕ) W b v
  intro i
  exact eventually_zero_of_exp_gap
    (fun n => (b i : Module.Dual ℝ V) (v n)) γ hγ (hgap i) (hsmall i)

/-- Complex-valued packet exactness. This is the form needed for the
complex-linear annihilator functionals appearing in the period argument. -/
theorem eventually_mem_of_annihilator_exp_gap_norm {K V ι : Type*}
    [NormedField K] [AddCommGroup V] [Module K V] [Fintype ι]
    (W : Submodule K V) (b : Basis ι K W.dualAnnihilator)
    (v : ℕ → V) (γ : ℝ) (hγ : γ < 1)
    (hgap : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i : Module.Dual K V) (v n) = 0 ∨
        Real.exp (-((n : ℝ) ^ γ)) ≤ ‖(b i : Module.Dual K V) (v n)‖)
    (hsmall : ∀ i, ∀ᶠ n : ℕ in atTop,
      ‖(b i : Module.Dual K V) (v n)‖ < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, v n ∈ W := by
  apply eventually_mem_of_annihilator_basis_vanishes (atTop : Filter ℕ) W b v
  intro i
  exact eventually_zero_of_exp_gap_norm
    (fun n => (b i : Module.Dual K V) (v n)) γ hγ (hgap i) (hsmall i)

/-- Abstract form of the last packet step in §5.  The candidate `x n`
differs from `-a n` by an element of `W`.  If each coordinate of `x n`
against an annihilator basis has the polynomial gap and super-exponential
upper bound, packet exactness forces `a n` into `W` eventually. -/
theorem eventually_mem_of_packet_exactness {K V ι : Type*}
    [NormedField K] [AddCommGroup V] [Module K V] [Fintype ι]
    (W : Submodule K V) (b : Basis ι K W.dualAnnihilator)
    (x a : ℕ → V) (γ : ℝ) (hγ : γ < 1)
    (htranslate : ∀ n, x n + a n ∈ W)
    (hgap : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i : Module.Dual K V) (x n) = 0 ∨
        Real.exp (-((n : ℝ) ^ γ)) ≤ ‖(b i : Module.Dual K V) (x n)‖)
    (hsmall : ∀ i, ∀ᶠ n : ℕ in atTop,
      ‖(b i : Module.Dual K V) (x n)‖ < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, a n ∈ W := by
  have hx := eventually_mem_of_annihilator_exp_gap_norm W b x γ hγ hgap hsmall
  filter_upwards [hx] with n hn
  have h := W.sub_mem (htranslate n) hn
  simpa [add_sub_cancel_left] using h

end Periods.PacketExactness
