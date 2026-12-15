import Periods.LaurentWords
import Periods.ArithmeticGroup

/-! # Lemma 5.1 for arbitrary fixed Hodge numbers

The two cocharacters have integral weights of either sign. They can
be specified by the projections of a single Deligne bigrading.
Equations are obtained for the affine closure, hence also after
restriction to the general linear group. -/
noncomputable section
open MvPolynomial
namespace Periods.Torus
open MatrixLocus HodgeWords Elimination
variable {m ι : Type} [Fintype m] [DecidableEq m] {d : ℕ}
  {Y : ι → Curve m d} {I : Ideal (Pol m)}

namespace Curve

def conjugate (p : Curve m d) (e : Aut) : Curve m d where
  size := p.size
  exponent := p.exponent
  bounded := p.bounded
  P i := changeEntries e (p.P i)
  full := by unfold changeEntries; rw [← map_sum,p.full,map_one]

theorem at_conjugate (p : Curve m d) (e : Aut) (t : ℂ) :
    changeEntries e (p.atPoint t) = (p.conjugate e).atPoint (e t) := by
  ext i j
  simp only [changeEntries,atPoint,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    RingHom.mapMatrix_apply,Matrix.map_apply,map_sum,map_mul,map_zpow₀,conjugate]
  rfl

end Curve

def allConjugates (Y : ι → Curve m d) (i : ι × Aut) := (Y i.1).conjugate i.2
def closure (Y : ι → Curve m d) := equations (allConjugates Y)

theorem change_word {w : List (ι × Aut)} {A : Sq m}
    (ha : A ∈ word (Curve.orbit ∘ allConjugates Y) w) (e : Aut) :
    ∃ v, changeEntries e A ∈ word (Curve.orbit ∘ allConjugates Y) v := by
  induction w generalizing A with
  | nil =>
    have eq : A = 1 := ha
    exact ⟨[],by simp [word,changeEntries,eq]⟩
  | cons i w ih =>
    obtain ⟨_,⟨t,ht,rfl⟩,B,hb,rfl⟩ := ha
    obtain ⟨v,hv⟩ := ih hb
    refine ⟨(i.1,i.2.trans e) :: v, _,⟨e t,(map_ne_zero_iff e e.injective).mpr ht,rfl⟩,_,hv,?_⟩
    unfold changeEntries
    rw [map_mul]
    exact congrArg (· * changeEntries e B) ((allConjugates Y i).at_conjugate e t).symm

theorem in_closure {f : Pol m} :
    f ∈ closure Y ↔ ∀ v, ∀ A ∈ word (Curve.orbit ∘ allConjugates Y) v, atMatrix A f = 0 := by
  simp [closure,equations,mem]

theorem rational (Y : ι → Curve m d) : Orbit.Rational.Defined (closure Y) := by
  intro f hf e
  apply in_closure.mpr
  intro w A hA
  obtain ⟨v,hv⟩ := change_word hA e.symm
  have h := change_eval (changeEntries e.symm A) e f
  have eq : (changeEntries e.symm A).map e = A :=
    Matrix.ext fun _ _ => e.apply_symm_apply _
  rw [eq,in_closure.mp hf _ _ hv,map_zero] at h
  exact h

omit [Fintype m] [DecidableEq m] in
theorem generators (h : Orbit.Rational.Defined I) {D : ℕ} (gen : byDegree I D) :
    I = Ideal.span (Orbit.Rational.rationalPiece I D) := by
  apply le_antisymm
  · calc
      I = Ideal.span {f | f ∈ I ∧ f.totalDegree ≤ D} := gen
      _ ≤ _ := by
        apply Ideal.span_le.mpr
        intro f hf
        have e : f ∈ Orbit.Rational.piece I D :=
          ⟨hf.1,(mem_restrictTotalDegree _ _ _).mpr hf.2⟩
        rw [← Orbit.Rational.descent h] at e
        exact (show Submodule.span ℂ (Orbit.Rational.rationalPiece I D) ≤
          (Ideal.span (Orbit.Rational.rationalPiece I D)).restrictScalars ℂ from
          Submodule.span_le.mpr (fun _ hk => Ideal.subset_span hk)) e
  · exact Ideal.span_le.mpr fun _ hf => hf.1.1

theorem rational_bound (h : Uniform) (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) :
    ∃ D : ℕ, ∀ (ι : Type) (Y : ι → Curve m d), ∃ S : Finset (Pol m),
      closure Y = Ideal.span (↑S : Set (Pol m)) ∧
      ∀ f ∈ S, f.totalDegree ≤ D ∧ ∀ j, ∃ q : ℚ, algebraMap ℚ ℂ q = f.coeff j := by
  obtain ⟨D,hd⟩ := bounded h m d
  refine ⟨D,fun ι Y => ?_⟩
  have g : byDegree (closure Y) D := hd _ (allConjugates Y)
  obtain ⟨S,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Pol m)
    (Orbit.Rational.rationalPiece (closure Y) D)).mp (IsNoetherian.noetherian _)
  exact ⟨S,(generators (rational Y) g).trans he,fun f hf =>
    ⟨(mem_restrictTotalDegree _ _ _).mp (hs hf).1.2,(hs hf).2⟩⟩

/-- Projectors onto the nonzero bidegrees of a Deligne decomposition.
Its Hodge numbers fix the ranks and hence the finite list of bidegrees. -/
structure Bigrading (m : Type) [Fintype m] [DecidableEq m] (k : ℕ) where
  P : Fin k → Sq m
  orthogonal : ∀ i j, P i * P j = if i = j then P i else 0
  total : ∑ i, P i = 1

namespace Bigrading
variable {k : ℕ} (w : Bool → Fin k → ℤ)

def width (w : Bool → Fin k → ℤ) :=
  Finset.univ.sup fun i : Bool × Fin k => (w i.1 i.2).natAbs

def curves (p : Bigrading m k) (j : Bool) : Curve m (width w) where
  size := k
  exponent := w j
  bounded i := Finset.le_sup (f := fun t : Bool × Fin k => (w t.1 t.2).natAbs)
    (Finset.mem_univ (j,i))
  P := p.P
  full := p.total

theorem product (p : Bigrading m k) (j : Bool) (x y : ℂ) :
    (curves w p j).atPoint x * (curves w p j).atPoint y = (curves w p j).atPoint (x*y) := by
  simp only [curves,Curve.atPoint,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.sum_eq_single i]
  · rw [smul_mul_assoc,mul_smul_comm,p.orthogonal,ite_eq_left rfl,smul_smul,mul_zpow]
  · intro k _ h
    rw [smul_mul_assoc,mul_smul_comm,p.orthogonal,ite_eq_right (Ne.symm h),smul_zero,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem unit (p : Bigrading m k) (j : Bool) (x : ℂ) (h : x ≠ 0) :
    IsUnit ((curves w p j).atPoint x) := by
  have one : (curves w p j).atPoint 1 = 1 := by simp [Curve.atPoint,Curve.full]
  exact ⟨⟨(curves w p j).atPoint x,(curves w p j).atPoint x⁻¹,by rw [product,mul_inv_cancel₀ h,one],
    by rw [product,inv_mul_cancel₀ h,one]⟩,rfl⟩

theorem bounded (h : Uniform) (m : Type) [Fintype m] [DecidableEq m] :
    ∃ D : ℕ, ∀ (p : Bigrading m k) (I : Ideal (Pol m)),
      I = closure (curves w p) → ∃ S : Finset (Pol m),
      I = Ideal.span (↑S : Set (Pol m)) ∧
      ∀ f ∈ S, f.totalDegree ≤ D ∧ ∀ j, ∃ q : ℚ, algebraMap ℚ ℂ q = f.coeff j := by
  obtain ⟨D,hd⟩ := rational_bound h m (width w)
  exact ⟨D,fun p _ eq => eq.symm ▸ hd Bool (curves w p)⟩

end Bigrading
end Periods.Torus
