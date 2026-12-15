import Periods.OrderEstimate
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Codimension on a truncated intersection (§2)

The polynomial classes, the jets on J and the jets of the intersection
are allowed to have different dimensions. We use only linear maps. -/
noncomputable section
open Module Filter
namespace Periods.Transport

/-- Q consists of polynomial classes in a fixed presentation, and R
consists of scalar jets on J. The image of the order-u equation times
jets of order < j-u is in the kernel of restriction. -/
structure Truncation (Q : Type) [AddCommGroup Q] [Module ℂ Q]
    (F : Submodule ℂ Q) (m j u : ℕ) where
  R : Type
  [addR : AddCommGroup R]
  [moduleR : Module ℂ R]
  [finiteR : FiniteDimensional ℂ R]
  dimension : finrank ℂ R = (m+j-1).choose m
  W : Type
  [addW : AddCommGroup W]
  [moduleW : Module ℂ W]
  [finiteW : FiniteDimensional ℂ W]
  restrict : R →ₗ[ℂ] W
  onto : Function.Surjective restrict
  timesEquation : (Fin ((m+(j-u)-1).choose m) → ℂ) →ₗ[ℂ] R
  regular : Function.Injective timesEquation
  vanishes : ∀ v, restrict (timesEquation v) = 0
  jet : Q →ₗ[ℂ] R
  /-- The pullback of the multipliers, expanded in the monomial system. -/
  corrections : Submodule ℂ R
  multipliers : ∀ a, restrict (jet a) = 0 → ∃ b ∈ corrections, jet a + b = 0
  flag : ∀ a, ∀ b ∈ corrections, jet a + b = 0 → a ∈ F

attribute [instance] Truncation.addR Truncation.moduleR Truncation.finiteR
  Truncation.addW Truncation.moduleW Truncation.finiteW

variable {Q : Type} [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]

theorem Truncation.bound {F : Submodule ℂ Q} {m j u : ℕ}
    (t : Truncation Q F m j u) :
    finrank ℂ Q + (m+(j-u)-1).choose m ≤ finrank ℂ F + (m+j-1).choose m := by
  have incl : t.timesEquation.range ≤ t.restrict.ker := by
    rintro _ ⟨v,rfl⟩
    exact t.vanishes v
  have independent := Submodule.finrank_mono incl
  rw [LinearMap.finrank_range_of_inj t.regular, finrank_pi, Fintype.card_fin] at independent
  have size := t.restrict.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr t.onto, finrank_top, t.dimension] at size
  have h : (t.restrict.comp t.jet).ker ≤ F := by
    intro a ha
    obtain ⟨b,hb,e⟩ := t.multipliers a ha
    exact t.flag a b hb e
  have hq := codim_of_kernel _ _ h
  omega

/-- Restricting independent monomials in a transcendence basis gives
the lower bound for the number of polynomial classes. -/
theorem hilbert_lower {d m : ℕ}
    (f : (Fin ((d+m).choose m) → ℂ) →ₗ[ℂ] Q) (hf : Function.Injective f) :
    (d+m).choose m ≤ finrank ℂ Q := by
  have h := LinearMap.finrank_le_finrank_of_injective hf
  simpa [finrank_pi] using h

/-- Limsup form of the numerical mean-order argument. -/
def mean (L d : ℕ) (q : ℕ → ℕ) (f : ℕ → ℕ → ℕ) (l : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (L*d), f l (i+1) : ℕ) / (q l : ℝ)

theorem mean_eventually {L d : ℕ} {q : ℕ → ℕ} {f : ℕ → ℕ → ℕ}
    (hq : ∀ l, 0 < q l) (hf : ∀ l j, f l j ≤ q l)
    (hd : 0 < d) {c : ℝ} (hL : 2*c < L)
    (bound : limsup (mean L d q f) atTop ≤ c*d) :
    ∀ᶠ l in atTop, 2 * (∑ i ∈ Finset.range (L*d), f l (i+1)) < L*d*q l := by
  have hb : IsBoundedUnder (· ≤ ·) atTop (mean L d q f) := by
    refine ⟨((L*d : ℕ) : ℝ), ?_⟩
    change ∀ᶠ l : ℕ in atTop, mean L d q f l ≤ _
    apply Eventually.of_forall
    intro l
    unfold mean
    have h := Finset.sum_le_sum (s := Finset.range (L*d))
      (fun i _ => hf l (i+1))
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
    exact (div_le_iff₀ (by exact_mod_cast hq l : 0 < (q l : ℝ))).mpr (by exact_mod_cast h)
  have strict : c * d < (L:ℝ) * d / 2 := by
    nlinarith [mul_lt_mul_of_pos_right hL (by exact_mod_cast hd : (0:ℝ) < d)]
  filter_upwards [eventually_lt_of_limsup_lt (bound.trans_lt strict) hb] with l hl
  have a := (div_lt_iff₀ (by exact_mod_cast hq l : 0 < (q l : ℝ))).mp hl
  have b : 2 * ((∑ i ∈ Finset.range (L*d), f l (i+1) : ℕ) : ℝ) <
      (L:ℝ)*d*q l := by linarith
  exact_mod_cast b

end Periods.Transport
