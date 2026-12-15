import Periods.HodgeClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The elements of ℂ fixed by all ℚ-automorphisms

A translation moves a transcendental element. For an algebraic element,
extend the automorphisms of the algebraic closure to the whole of ℂ.
-/
noncomputable section
namespace Periods.HodgeWords
open MvPolynomial

def rationalAut (e : ℂ ≃+* ℂ) : Aut where
  __ := e
  commutes' q := by simp

theorem liftPolynomial {k ι : Type} [Field k] [Algebra k ℂ] {b : ι → ℂ}
    (hb : IsTranscendenceBasis k b) (u : MvPolynomial ι k ≃+* MvPolynomial ι k) :
    ∃ e : Aut, ∀ p : MvPolynomial ι k, e (aeval b p) = aeval b (u p) := by
  let a := hb.1.aevalEquiv.toRingEquiv
  let v := (a.symm.trans u).trans a
  let S := Algebra.adjoin k (Set.range b)
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis b hb
  refine ⟨rationalAut (IsAlgClosure.equivOfEquiv ℂ ℂ v),fun p => ?_⟩
  have t : v (a p) = a (u p) := by simp [v]
  have eq := IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ v (a p)
  rw [t] at eq
  exact eq

def shift (ι : Type) : MvPolynomial ι ℚ ≃ₐ[ℚ] MvPolynomial ι ℚ :=
  AlgEquiv.ofAlgHom (aeval fun j => X j + 1) (aeval fun j => X j - 1)
    (by ext; simp) (by ext; simp)

theorem fixed_algebraic (z : ℂ) (h : ∀ e : Aut, e z = z) : IsAlgebraic ℚ z := by
  by_contra ht
  have hs : AlgebraicIndepOn ℚ id ({z} : Set ℂ) :=
    (algebraicIndependent_singleton_iff (⟨z,rfl⟩ : ({z} : Set ℂ))).mpr ht
  obtain ⟨s,sub,hb⟩ := exists_isTranscendenceBasis_superset hs
  let j : s := ⟨z,sub rfl⟩
  obtain ⟨e,he⟩ := liftPolynomial hb (shift s).toRingEquiv
  have eq := he (X j)
  have step : (shift s).toRingEquiv (X j) = X j + 1 := aeval_X _ _
  rw [step,map_add,map_one,aeval_X,h] at eq
  change z = z + 1 at eq
  exact one_ne_zero (add_left_cancel (eq.symm.trans (add_zero z).symm))

theorem fixed_rational (z : ℂ) (h : ∀ e : Aut, e z = z) :
    ∃ q : ℚ, algebraMap ℚ ℂ q = z := by
  let k := algebraicClosure ℚ ℂ
  let x : k := ⟨z,mem_algebraicClosure_iff.mpr (fixed_algebraic z h)⟩
  have : IsGalois ℚ k := IsAlgClosure.isGalois _ _
  have fixed (u : k ≃ₐ[ℚ] k) : u x = x := by
    obtain ⟨s,hb⟩ := exists_isTranscendenceBasis k ℂ
    obtain ⟨e,he⟩ := liftPolynomial hb (mapEquiv s u.toRingEquiv)
    have eq := he (C x)
    rw [mapEquiv_apply,map_C,aeval_C,aeval_C] at eq
    change e z = algebraMap k ℂ (u x) at eq
    rw [h] at eq
    exact (algebraMap k ℂ).injective eq.symm
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed x).mpr fixed)
  exact ⟨q, congrArg (fun a : k => a.val) hq⟩

end Periods.HodgeWords
