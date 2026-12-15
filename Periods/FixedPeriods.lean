import Periods.Matrices
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Fixed periods and the exponential special case

The statements consumed below are the numerical and polynomial conclusions
at a fixed system of Monodromy Theorem 7.3, and the dimension comparison
from Mumford–Tate Theorem 1.2. We work inside GL, with pairs of inverse
matrices, so that inversion is a coordinate permutation.
-/
noncomputable section
open Matrix Algebra IntermediateField
namespace Periods.Fixed
variable {m : Type} [Fintype m] [DecidableEq m]

abbrev Frame (m : Type) [Fintype m] [DecidableEq m] := (Sq m)ˣ

def coords (P : Frame m) (t : Bool × m × m) : ℂ :=
  if t.1 then P.val t.2.1 t.2.2 else P.inv t.2.1 t.2.2

/-- Zariski locus of the invertible matrix in the closed embedding
g ↦ (g, g⁻¹). -/
def locus (k : Ground) (P : Frame m) : Set (Frame m) :=
  {Q | ∀ f : MvPolynomial (Bool × m × m) k,
    MvPolynomial.eval₂Hom (algebraMap k ℂ) (coords P) f = 0 →
    MvPolynomial.eval₂Hom (algebraMap k ℂ) (coords Q) f = 0}

variable {P Q : Frame m} {k : Ground}

theorem inv_mem (h : Q ∈ locus k P) : Q⁻¹ ∈ locus k P⁻¹ := by
  let flip : Bool × m × m → Bool × m × m := fun t => (!t.1, t.2)
  have e (U : Frame m) (f : MvPolynomial (Bool × m × m) k) :
      MvPolynomial.eval₂Hom (algebraMap k ℂ) (coords U) (MvPolynomial.rename flip f) =
      MvPolynomial.eval₂Hom (algebraMap k ℂ) (coords U⁻¹) f := by
    have he : coords U ∘ flip = coords U⁻¹ := by
      funext t
      obtain ⟨b,i,j⟩ := t
      cases b <;> rfl
    simp only [MvPolynomial.eval₂Hom_rename, he]
  intro f hf
  rw [← e] at hf ⊢
  exact h _ hf

/-- Inversion turns the external orbit inclusion for the inverse into
the reverse of the inclusion given by the comparison torsor. -/
theorem locus_eq (H : Subgroup (Frame m))
    (torsor : locus k P ⊆ {Q | ∃ h ∈ H, Q = P * h})
    (orbit : ∀ h ∈ H, h * P⁻¹ ∈ locus k P⁻¹) :
    locus k P = {Q | ∃ h ∈ H, Q = P * h} := by
  apply Set.Subset.antisymm torsor
  rintro _ ⟨h,hh,rfl⟩
  simpa using inv_mem (orbit h⁻¹ (H.inv_mem hh))

omit [Fintype m] [DecidableEq m] in
/-- Numerical fixed-period comparison. Input dimensions identify the
group in the period orbit theorem with MT and with the motivic group.
The upper bound is the comparison-torsor theorem. -/
theorem equality [Algebra.IsAlgebraic ℚ k] (P : Sq m)
    {dyadic mt motivic : ℕ}
    (orbit : (dyadic : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (entries P)))
    (comparison : dyadic = mt) (andre : mt = motivic)
    (torsor : Algebra.trdeg k (IntermediateField.adjoin k (entries P)) ≤ (motivic : Cardinal)) :
    Algebra.trdeg ℚ (periodField k P) = mt ∧
    Algebra.trdeg k (IntermediateField.adjoin k (entries P)) = mt := by
  have le : IntermediateField.adjoin ℚ (entries P) ≤ periodField k P := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact entry_mem _ _ i j
  rw [comparison] at orbit
  rw [← andre] at torsor
  have h := equality_of_torsor k P mt (orbit.trans (trdeg_mono le)) torsor
  refine ⟨h, ?_⟩
  change Algebra.trdeg ℚ (IntermediateField.adjoin k (entries P)) = _ at h
  rw [← trdeg_add_eq ℚ k, trdeg_eq_zero (R := ℚ) (A := k), zero_add] at h
  exact h

/-- Independent-tuple form of OpenAI's complex Schanuel theorem.
This is an explicit external proposition for the toric special case. -/
def ComplexSchanuel : Prop := ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
  (n : Cardinal) ≤ Algebra.trdeg ℚ
    (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))

omit [Fintype m] [DecidableEq m] in
theorem toric_bound (sch : ComplexSchanuel) {n : ℕ} {z : Fin n → ℂ}
    (hz : LinearIndependent ℚ z) (P : Sq m) (F : Ground)
    (parameters : ∀ i, Complex.exp (z i) ∈ F)
    (logs : ∀ i, z i ∈ periodField F P) :
    (n : Cardinal) ≤ Algebra.trdeg ℚ (periodField F P) := by
  refine (sch n z hz).trans (trdeg_mono (IntermediateField.adjoin_le_iff.mpr ?_))
  rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
  · exact logs i
  · exact base_le_periodField F P (parameters i)

end Periods.Fixed
