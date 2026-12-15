import Periods.SheetEstimates
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The quantifier over polynomials in the fine-sheet gap

The coefficient field may change at every scale. Given one subpower
complexity bound, a single tail works for every polynomial satisfying it.
The selected sheet point need not be algebraic for this argument. -/
noncomputable section
open Filter Real
namespace Periods.Sheet

/-- A polynomial together with its common coefficient field. -/
structure Test (d : ℕ) where
  R : Type
  [field : Field R]
  [nf : NumberField R]
  σ : R →+* ℂ
  p : MvPolynomial (Fin d) R

attribute [instance] Test.field Test.nf
variable {d : ℕ}

def Test.small (t : Test d) (b : ℝ) : Prop := Bits b t.p

def Test.value (t : Test d) (x : Fin d → ℂ) : ℂ := MvPolynomial.eval₂Hom t.σ x t.p

def Test.separated (t : Test d) (x : Fin d → ℂ) (K γ : ℝ) : Prop :=
  t.value x = 0 ∨ exp (-(K ^ γ)) ≤ ‖t.value x‖

def blank (d : ℕ) : Test d :=
  { R := ℚ, σ := algebraMap ℚ ℂ, p := 0 }

theorem blank_small {b : ℝ} (hb : 1 ≤ b) : (blank d).small b := by
  change Bits b (0 : MvPolynomial (Fin d) ℚ)
  simp [Bits, Heights.degree, hb, show (0 : ℝ) ≤ b by linarith]

/-- The sequence form of the polynomial assertion of Monodromy Lemma 4.1,
restricted to the selected points on the fine sheets. -/
def SequenceGap (K : ℕ → ℝ) (γ : ℝ) (x : ℕ → Fin d → ℂ) : Prop :=
  ∀ (t : ℕ → Test d) (b : ℕ → ℝ), Subpower K b → (∀ i, (t i).small (b i)) →
    ∀ᶠ i in atTop, (t i).separated (x i) (K i) γ

def Gap (K γ b : ℝ) (x : Fin d → ℂ) : Prop :=
  ∀ t : Test d, t.small b → t.separated x K γ

theorem SequenceGap.uniform {K b : ℕ → ℝ} {γ : ℝ} {x : ℕ → Fin d → ℂ}
    (h : SequenceGap K γ x) (hb : Subpower K b) (one : ∀ i, 1 ≤ b i) :
    ∀ᶠ i in atTop, Gap (K i) γ (b i) (x i) := by
  classical
  have witness (i : ℕ) : ∃ t : Test d, t.small (b i) ∧
      (t.separated (x i) (K i) γ → Gap (K i) γ (b i) (x i)) := by
    by_cases hg : Gap (K i) γ (b i) (x i)
    · exact ⟨blank d, blank_small (one i), fun _ => hg⟩
    unfold Gap at hg
    push Not at hg
    obtain ⟨t,ht,bad⟩ := hg
    exact ⟨t,ht,fun e => (bad e).elim⟩
  choose t st imp using witness
  filter_upwards [h t b hb st] with i hi
  exact imp i hi

/-- A point chosen from each of a sequence of sheets inherits the
sequence assertion with precisely the same exponent. -/
theorem select {K : ℕ → ℝ} {γ : ℝ} {x : ℕ → Fin d → ℂ}
    {S : ℕ → Set (Fin d → ℂ)} (mem : ∀ i, x i ∈ S i)
    (h : ∀ (t : ℕ → Test d) (b : ℕ → ℝ), Subpower K b → (∀ i, (t i).small (b i)) →
      ∀ᶠ i in atTop, ∀ z ∈ S i, (t i).separated z (K i) γ) :
    SequenceGap K γ x := by
  intro t b hb st
  filter_upwards [h t b hb st] with i hi
  exact hi _ (mem i)

end Periods.Sheet
