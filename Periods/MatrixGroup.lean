import Periods.BoundedEquations

/-! # The algebraic subgroup defined by the orbit equations

The closure inside the affine matrix space is a monoid. An invertible
matrix of this monoid stabilizes each finite-dimensional degree piece,
so its inverse belongs to the monoid as well.
-/
noncomputable section
namespace Periods.MatrixLocus
open MvPolynomial

variable {σ τ : Type} {m : Type} [Fintype m] [DecidableEq m]

theorem linear_subst (r : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial τ ℂ)
    (h : ∀ i, (r (X i)).totalDegree ≤ 1) (p : MvPolynomial σ ℂ) :
    (r p).totalDegree ≤ p.totalDegree := by
  classical
  have e : (∑ a ∈ p.support, monomial a (p.coeff a)) = p := by
    ext i
    rw [coeff_sum]
    by_cases hi : i ∈ p.support
    · rw [Finset.sum_eq_single_of_mem i hi]
      · simp
      · intro j _ hji
        simp [coeff_monomial,hji]
    · simp [coeff_monomial,hi,notMem_support_iff.mp hi]
  conv_lhs => rw [← e,map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [monomial_eq, map_mul,show r (C (p.coeff a)) = C (p.coeff a) from r.commutes _]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply le_trans _ (le_totalDegree ha)
  rw [Finsupp.prod,map_prod,Finsupp.sum]
  apply (totalDegree_finsetProd _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [map_pow]
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (a i) (h i))

theorem right_degree (A : Sq m) (p : Pol m) :
    (right A p).totalDegree ≤ p.totalDegree := by
  apply linear_subst
  rintro ⟨i,j⟩
  have e : right A (X (i,j)) = (genericMatrix m * constant A) i j := by simp [right,translate]
  rw [e,Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  change (X (i,k) * C (A k j) : Pol m).totalDegree ≤ 1
  exact (totalDegree_mul _ _).trans (by simp)

theorem right_cancel {A B : Sq m} (e : B*A = 1) (f : Pol m) :
    right B (right A f) = f := by
  apply MvPolynomial.funext
  intro x
  let M : Sq m := Matrix.of fun i j => x (i,j)
  have h : ⇑(atMatrix M) = ⇑(eval x) := aeval_eq_eval x
  rw [← h, eval_right, eval_right,mul_assoc,e,mul_one]

theorem inverse_invariant (I : Ideal (Pol m)) {A B : Sq m} (e : B*A = 1) (h : Invariant I A) :
    Invariant I B := by
  intro f hf
  let Q := restrictTotalDegree (m × m) ℂ f.totalDegree
  let W := I.restrictScalars ℂ ⊓ Q
  have : FiniteDimensional ℂ W := Module.Finite.of_injective
    (Submodule.inclusion (show W ≤ Q from inf_le_right)) (Submodule.inclusion_injective _)
  let T : W →ₗ[ℂ] W := ((right A).toLinearMap.domRestrict W).codRestrict W (by
    intro p
    exact ⟨h _ p.property.1, (mem_restrictTotalDegree _ _ _).mpr
      ((right_degree A _).trans ((mem_restrictTotalDegree _ _ _).mp p.property.2))⟩)
  have inj : Function.Injective T := by
    intro p q eq
    have e' : right A p.val = right A q.val := congrArg Subtype.val eq
    apply Subtype.ext
    rw [← right_cancel e p.val,e',right_cancel e]
  have fw : f ∈ W := ⟨hf,(mem_restrictTotalDegree _ _ _).mpr le_rfl⟩
  obtain ⟨p,hp⟩ := LinearMap.surjective_of_injective inj ⟨f,fw⟩
  have eq : right A p.val = f := congrArg Subtype.val hp
  rw [← eq, right_cancel e]
  exact p.property.1

end Periods.MatrixLocus

namespace Periods.HodgeWords
open MatrixLocus
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}

def satisfies (Y : ι → Sq m) (A : Sq m) : Prop :=
  ∀ f ∈ closureIdeal Y, atMatrix A f = 0

theorem one_satisfies (Y : ι → Sq m) : satisfies Y 1 :=
  fun _ hf => relation_mem.mp hf [] 1 (Set.mem_singleton _)

theorem right_stable {A : Sq m} (h : satisfies Y A) : Invariant (closureIdeal Y) A := by
  intro f hf
  apply relation_mem.mpr
  intro w B hb
  rw [eval_right,← eval_left]
  apply h
  apply relation_mem.mpr
  intro v T ht
  rw [eval_left]
  exact relation_mem.mp hf _ _ (MatrixLocus.append hb ht)

theorem mul_satisfies {A B : Sq m} (a : satisfies Y A) (b : satisfies Y B) :
    satisfies Y (A*B) := by
  intro f hf
  rw [← eval_right]
  exact a _ (right_stable b f hf)

theorem inverse_satisfies {A B : Sq m} (e : B*A = 1) (h : satisfies Y A) :
    satisfies Y B := by
  intro f hf
  have t := one_satisfies Y _ (inverse_invariant _ e (right_stable h) f hf)
  simpa using t

def group (Y : ι → Sq m) : Subgroup (Sq m)ˣ where
  carrier := {g | satisfies Y g.val}
  one_mem' := one_satisfies _
  mul_mem' := fun ha hb => mul_satisfies ha hb
  inv_mem' := fun {g} hg => inverse_satisfies g.inv_val hg

theorem word_unit (sq : ∀ i, Y i * Y i = - Y i) {w : List (ι × Aut)} {A : Sq m}
    (ha : A ∈ word (orbit ∘ conjugates Y) w) : IsUnit A := by
  induction w generalizing A with
  | nil => exact (show A = 1 from ha).symm ▸ isUnit_one
  | cons i w ih =>
    obtain ⟨_,⟨t,ht,rfl⟩,B,hB,rfl⟩ := ha
    have s := squares Y sq i
    exact IsUnit.mul ⟨⟨cochar (conjugates Y i) t,cochar (conjugates Y i) t⁻¹,
      by rw [cochar_mul _ s,mul_inv_cancel₀ ht,cochar_one],
      by rw [cochar_mul _ s,inv_mul_cancel₀ ht,cochar_one]⟩,rfl⟩ (ih hB)

theorem word_mem (sq : ∀ i, Y i * Y i = - Y i) {w : List (ι × Aut)} {A : Sq m}
    (ha : A ∈ word (orbit ∘ conjugates Y) w) :
    ∃ g ∈ group Y, g.val = A := by
  obtain ⟨g,rfl⟩ := word_unit sq ha
  exact ⟨g,fun _ hf => relation_mem.mp hf w _ ha,rfl⟩

theorem defining (Y : ι → Sq m) (sq : ∀ i, Y i * Y i = - Y i) :
    vanishing (Units.val '' (group Y : Set (Sq m)ˣ)) = closureIdeal Y := by
  apply le_antisymm
  · intro f hf
    exact relation_mem.mpr fun _ _ ha => mem.mp hf _ (word_mem sq ha)
  · intro f hf
    apply mem.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact (show satisfies Y g.val from hg) _ hf

end Periods.HodgeWords
