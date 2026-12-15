import Periods.ScalarJets
import Periods.HodgeClosure
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Polynomial classes on an irreducible matrix locus

The space Q_d is the image of the degree-d piece in the coordinate ring.
A transcendence basis can be chosen among the entries of the generic
matrix. We construct independent polynomial classes, including in dimension
zero, and obtain the lower bound on the actual space of restrictions.
-/
noncomputable section
namespace Periods.Transport.PolynomialSpace
open MvPolynomial MatrixLocus Module Jets

variable {n d : ℕ} {σ : Type} {R : Type} [CommRing R] [Algebra ℂ R]

theorem card (n d : ℕ) : (indices n (d+1)).card = (d+n).choose n := by
  unfold indices
  rw [Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ,
      Fintype.card_fin,Nat.sum_range_multichoose]
  intro i _ k _ h
  apply Finset.disjoint_left.mpr
  intro a ha hb
  exact h ((Finset.mem_finsuppAntidiag.mp ha).1.symm.trans (Finset.mem_finsuppAntidiag.mp hb).1)

def polynomial (n d : ℕ) : Jet n (d+1) →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun v := ∑ a : indices n (d+1), monomial a.val (v a)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem reads (v : Jet n (d+1)) (a : indices n (d+1)) :
    (polynomial n d v).coeff a.val = v a := by
  change (∑ b : indices n (d+1), monomial b.val (v b)).coeff a.val = _
  rw [coeff_sum,Finset.sum_eq_single a]
  · simp
  · intro b _ h
    exact (coeff_monomial _ _ _).trans (ite_eq_right (fun e => h (Subtype.ext e)))
  · simp

theorem injective : Function.Injective (polynomial n d) := by
  intro v w h
  funext a
  rw [← reads v a,h,reads]

theorem degree (v : Jet n (d+1)) : (polynomial n d v).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro a _
  apply (totalDegree_monomial_le _ _).trans
  exact Nat.le_of_lt_succ (Jets.mem.mp a.property)

def classes (i : MvPolynomial σ ℂ →ₐ[ℂ] R) (d : ℕ) : Submodule ℂ R :=
  (i.toLinearMap.domRestrict (restrictTotalDegree σ ℂ d)).range

instance finite [Finite σ] (i : MvPolynomial σ ℂ →ₐ[ℂ] R) :
    FiniteDimensional ℂ (classes i d) := by unfold classes; infer_instance

theorem lower_of_independent [Finite σ] (i : MvPolynomial σ ℂ →ₐ[ℂ] R) (f : Fin n → σ)
    (h : AlgebraicIndependent ℂ (fun a => i (X (f a)))) :
    (d+n).choose n ≤ finrank ℂ (classes i d) := by
  let j := aeval (R := ℂ) (fun a => i (X (f a)))
  have eq : i.comp (rename f) = j := by ext; simp [j]
  let l := j.toLinearMap.comp (polynomial n d)
  have hl : l.range ≤ classes i d := by
    rintro _ ⟨v,rfl⟩
    refine ⟨⟨rename f (polynomial n d v), (mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_rename_le _ _).trans (degree v))⟩,?_⟩
    exact DFunLike.congr_fun eq _
  have hh : Function.Injective l :=
    (show Function.Injective j from h).comp injective
  have hq := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj hh,finrank_pi,Fintype.card_coe,card] at hq
  exact hq

theorem entries [IsDomain R] (i : MvPolynomial σ ℂ →ₐ[ℂ] R)
    (surj : Function.Surjective i) :
    ∃ s ⊆ Set.range (fun a => i (X a)), IsTranscendenceBasis ℂ ((↑) : s → R) := by
  let x := fun a => i (X a)
  have a : Algebra.adjoin ℂ (Set.range x) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    have eq : aeval (R := ℂ) x = i := by ext; simp [x]
    rw [eq, AlgHom.range_eq_top]
    exact surj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) R := by
    constructor
    intro r
    let z : Algebra.adjoin ℂ (Set.range x) := ⟨r,by rw [a]; trivial⟩
    exact isAlgebraic_algebraMap z
  exact exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)

theorem coordinates [Finite σ] [IsDomain R] (i : MvPolynomial σ ℂ →ₐ[ℂ] R)
    (surj : Function.Surjective i) (dim : Algebra.trdeg ℂ R = (n : Cardinal)) :
    ∃ f : Fin n → σ, AlgebraicIndependent ℂ (fun a => i (X (f a))) := by
  classical
  let x := fun a => i (X a)
  obtain ⟨s,hs,hb⟩ := entries i surj
  let : Fintype s := (Set.finite_range x |>.subset hs).fintype
  have e := hb.cardinalMk_eq_trdeg.trans dim
  rw [Cardinal.mk_fintype, Nat.cast_inj] at e
  let b := (Fintype.equivFinOfCardEq e).symm
  have hx (a : Fin n) : ∃ j, x j = (b a).val := hs (b a).property
  choose f hf using hx
  have ee : (fun a => i (X (f a))) = Subtype.val ∘ b := funext hf
  exact ⟨f, ee.symm ▸ hb.1.comp b b.injective⟩

variable {m : Type} (I : Ideal (Pol m))

abbrev quotient (d : ℕ) := classes (Ideal.Quotient.mkₐ ℂ I) d

theorem lower [Finite m] [I.IsPrime] (dim : Algebra.trdeg ℂ (Pol m ⧸ I) = (n : Cardinal)) :
    (d+n).choose n ≤ finrank ℂ (quotient I d) := by
  obtain ⟨f,hf⟩ := coordinates (Ideal.Quotient.mkₐ ℂ I) (Ideal.Quotient.mkₐ_surjective _ _) dim
  exact lower_of_independent _ f hf

def dimension : ℕ := (Algebra.trdeg ℂ (Pol m ⧸ I)).toNat

theorem size [Fintype m] [I.IsPrime] :
    Algebra.trdeg ℂ (Pol m ⧸ I) = (dimension I : Cardinal) ∧ dimension I ≤ Fintype.card m ^ 2 := by
  classical
  let i := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨s,hs,hb⟩ := entries i (Ideal.Quotient.mkₐ_surjective _ _)
  let : Fintype s := ((Set.finite_range _).subset hs).fintype
  have e := hb.cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype] at e
  have eq : dimension I = Fintype.card s := by simp [dimension,← e]
  rw [eq]
  refine ⟨e.symm,?_⟩
  choose f hf using (fun a : s => hs a.property)
  have inj : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    rw [← hf a,← hf b,h]
  simpa [sq] using Fintype.card_le_of_injective _ inj

theorem class_bound [Fintype m] [I.IsPrime] (d : ℕ) :
    (d+dimension I).choose (dimension I) ≤ finrank ℂ (quotient I d) :=
  lower I (size I).1

end Periods.Transport.PolynomialSpace
