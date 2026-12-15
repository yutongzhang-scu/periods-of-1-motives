import Periods.RationalDescent
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Descent of the equations and Lie algebra of the Hodge closure

Every conjugate of a word in the cocharacters is another word. This
makes the affine ideal stable degree by degree. The same holds for the
linearization at the identity.
-/
noncomputable section
namespace Periods.HodgeWords
open MvPolynomial MatrixLocus

variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}

def changeEntries (e : Aut) (A : Sq m) := e.toRingEquiv.toRingHom.mapMatrix A
def changeCoeffs (e : Aut) : Pol m →+* Pol m := map e.toRingEquiv.toRingHom

theorem conjugate_word {w : List (ι × Aut)} {A : Sq m}
    (ha : A ∈ word (orbit ∘ conjugates Y) w) (e : Aut) :
    ∃ v, changeEntries e A ∈ word (orbit ∘ conjugates Y) v := by
  induction w generalizing A with
  | nil =>
    have eq : A = 1 := ha
    exact ⟨[], by simp [word,changeEntries,eq]⟩
  | cons i w ih =>
    obtain ⟨_,⟨t,ht,rfl⟩,B,hb,rfl⟩ := ha
    obtain ⟨v,hv⟩ := ih hb
    refine ⟨(i.1,i.2.trans e) :: v, _,⟨e t,(map_ne_zero_iff e e.injective).mpr ht,rfl⟩,_,hv,?_⟩
    unfold changeEntries
    rw [map_mul,cochar_map]
    rfl

omit [Fintype m] [DecidableEq m] in
theorem change_eval (A : Sq m) (e : Aut) (f : Pol m) :
    atMatrix (A.map e) (changeCoeffs e f) = e (atMatrix A f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [changeCoeffs,atMatrix]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    simp [atMatrix,changeCoeffs]

theorem change_closed {f : Pol m} (hf : f ∈ closureIdeal Y) (e : Aut) :
    changeCoeffs e f ∈ closureIdeal Y := by
  apply relation_mem.mpr
  intro w A hA
  obtain ⟨v,hv⟩ := conjugate_word hA e.symm
  have h := change_eval (changeEntries e.symm A) e f
  have eq : (changeEntries e.symm A).map e = A :=
    Matrix.ext fun _ _ => e.apply_symm_apply _
  rw [eq,relation_mem.mp hf _ _ hv,map_zero] at h
  exact h

theorem change_field (e : Aut) (V : Sq m) (f : Pol m) :
    changeCoeffs e (field V f) = field (changeEntries e V) (changeCoeffs e f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [changeCoeffs,derivation_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    have ex : changeCoeffs (m := m) e (X (a,b)) = X (a,b) := map_X _ _
    have ed : changeCoeffs e (field V (X (a,b))) = field (changeEntries e V) (X (a,b)) := by
      rw [field_X,field_X,Matrix.mul_apply,Matrix.mul_apply,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change changeCoeffs e (C (V a i) * X (i,b)) = C (e (V a i)) * X (i,b)
      simp [changeCoeffs]
    rw [Derivation.leibniz, map_add,map_mul,Derivation.leibniz,ex]
    simp only [smul_eq_mul,map_mul,ex,hp,ed]

theorem change_tangent {V : Sq m} (hv : V ∈ Lie Y) (e : Aut) : changeEntries e V ∈ Lie Y := by
  intro f hf
  have g := change_closed hf e.symm
  have eq : changeCoeffs e (changeCoeffs e.symm f) = f := by
    ext i
    simp [changeCoeffs,coeff_map]
  have t := change_eval (1 : Sq m) e (field V (changeCoeffs e.symm f))
  have one : (1 : Sq m).map e = 1 := map_one e.toRingEquiv.toRingHom.mapMatrix
  rwa [change_field,eq,one,hv _ g,map_zero] at t

theorem rational_lie (Y : ι → Sq m) :
    Transport.complexify (rationalPart (Lie Y)) = Lie Y :=
  matrix_descent _ (fun _ hv e => change_tangent hv e)

def piece (Y : ι → Sq m) (d : ℕ) : Submodule ℂ (Pol m) :=
  (closureIdeal Y).restrictScalars ℂ ⊓ restrictTotalDegree _ ℂ d

def rationalPiece (Y : ι → Sq m) (d : ℕ) : Set (Pol m) :=
  {f | f ∈ piece Y d ∧ ∀ j, ∃ a : ℚ, algebraMap ℚ ℂ a = f.coeff j}

theorem descent (Y : ι → Sq m) (d : ℕ) :
    Submodule.span ℂ (rationalPiece Y d) = piece Y d := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => h.1
  intro f hf
  apply descend (piece Y d) _ (lcoeff ℂ) _ _ f.support f hf
  · exact fun j hj => notMem_support_iff.mp hj
  · intro g hg e
    refine ⟨changeCoeffs e g,⟨change_closed hg.1 e,?_⟩,fun j => coeff_map e.toRingEquiv.toRingHom g j⟩
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_le_of_support_subset (support_map_subset _ _)).trans
      ((mem_restrictTotalDegree _ _ _).mp hg.2)
  · exact fun g hg h => Submodule.subset_span ⟨hg,h⟩

end Periods.HodgeWords
