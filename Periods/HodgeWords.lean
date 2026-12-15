import Periods.DenseWords
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Degrees

/-! # Polynomial words for the two Hodge indices of a 1-motive

For Y with eigenvalues 0 and −1, the cocharacter at inverse parameter
t is 1+(1−t)Y. The open condition t ≠ 0 does not change the vanishing
ideal of a polynomial parametrization. We retain it in the sets of points.
-/
noncomputable section
open MvPolynomial Periods.MatrixLocus
namespace Periods.HodgeWords

variable {ι m : Type} [Fintype m] [DecidableEq m]

def cochar {R : Type} [CommRing R] (A : Matrix m m R) (t : R) : Matrix m m R :=
  1 + (1-t) • A

omit [Fintype m] in
@[simp] theorem cochar_one {R : Type} [CommRing R] (A : Matrix m m R) :
    cochar A 1 = 1 := by simp [cochar]

theorem cochar_map {R S : Type} [CommRing R] [CommRing S] (A : Matrix m m R) (t : R)
    (f : R →+* S) : f.mapMatrix (cochar A t) = cochar (f.mapMatrix A) (f t) := by
  rw [cochar, cochar, map_add, map_one]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply]

theorem cochar_mul {R : Type} [CommRing R] (A : Matrix m m R) (hA : A*A = -A) (t u : R) :
    cochar A t * cochar A u = cochar A (t*u) := by
  simp only [cochar,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,hA,
    smul_neg]
  ext i j
  simp [Matrix.smul_apply]
  ring

def orbit (A : Sq m) : Set (Sq m) := {M | ∃ t : ℂ, t ≠ 0 ∧ M = cochar A t}

omit [Fintype m] in
@[simp] theorem identity (A : Sq m) : 1 ∈ orbit A := ⟨1,one_ne_zero,(cochar_one A).symm⟩

abbrev Ring (n : ℕ) := MvPolynomial (Fin n) ℂ

variable (Y : ι → Sq m)

def param : (w : List ι) → Matrix m m (Ring w.length)
  | [] => 1
  | i :: w =>
    cochar ((C : ℂ →+* Ring (w.length + 1)).mapMatrix (Y i)) (X 0) *
      (rename (R := ℂ) (Fin.succ : Fin w.length → Fin (w.length+1))).toRingHom.mapMatrix (param w)

def value (w : List ι) (t : Fin w.length → ℂ) := (eval t).mapMatrix (param Y w)

theorem cons (i : ι) (w : List ι) (t : Fin (w.length+1) → ℂ) :
    value Y (i :: w) t = cochar (Y i) (t 0) * value Y w (t ∘ Fin.succ) := by
  unfold value
  rw [param,map_mul,cochar_map,eval_X]
  congr 1
  · congr 1
    ext a b
    simp [RingHom.mapMatrix_apply]
  · ext a b
    simp [RingHom.mapMatrix_apply,eval_rename]

theorem parameterization (w : List ι) (A : Sq m) :
    A ∈ word (orbit ∘ Y) w ↔ ∃ t : Fin w.length → ℂ, (∀ j, t j ≠ 0) ∧ A = value Y w t := by
  induction w generalizing A with
  | nil =>
    constructor
    · intro h
      refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
      simpa [value, param,word] using h
    · rintro ⟨t,_,rfl⟩
      simp [word,value,param]
  | cons i w ih =>
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,B,hB,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (ih B).mp hB
      refine ⟨Fin.cons t u, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa using ht
        · simpa using hu k
      · rw [cons]
        have eq : (Fin.cons t u : Fin (w.length+1) → ℂ) ∘ Fin.succ = u :=
          funext fun j => Fin.cons_succ _ _ _
        rw [eq,Fin.cons_zero]
    · rintro ⟨t,ht,rfl⟩
      rw [cons]
      exact ⟨_,⟨t 0,ht 0,rfl⟩,_,(ih _).mpr ⟨t ∘ Fin.succ, fun j => ht j.succ,rfl⟩,rfl⟩

def substitution (w : List ι) : Pol m →ₐ[ℂ] Ring w.length :=
  aeval fun ij => param Y w ij.1 ij.2

theorem eval_substitution (w : List ι) (t : Fin w.length → ℂ) (f : Pol m) :
    (eval t) (substitution Y w f) = atMatrix (value Y w t) f := by
  simp only [substitution,aeval_eq_bind₁,← aeval_eq_eval t,aeval_bind₁]
  rfl

theorem relations (w : List ι) :
    vanishing (word (orbit ∘ Y) w) = RingHom.ker (substitution Y w) := by
  ext f
  rw [mem, RingHom.mem_ker]
  constructor
  · intro h
    apply funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton _).infinite_compl)
    intro t ht
    rw [map_zero,eval_substitution]
    exact h _ ((parameterization Y w _).mpr ⟨t,fun j => ht j (Set.mem_univ _),rfl⟩)
  · intro h A ha
    obtain ⟨t,_,rfl⟩ := (parameterization Y w A).mp ha
    rw [← eval_substitution, h, map_zero]

theorem prime (i : ι) : (vanishing (orbit (Y i))).IsPrime := by
  have e : word (orbit ∘ Y) [i] = orbit (Y i) := by
    ext A
    constructor
    · rintro ⟨B,hB,C,hC,rfl⟩
      have eq : C = 1 := hC
      change B * C ∈ orbit (Y i)
      rwa [eq,mul_one]
    · exact fun h => ⟨A,h,1,Set.mem_singleton _,mul_one A⟩
  rw [← e,relations]
  exact RingHom.ker_isPrime _

def equations : Ideal (Pol m) := ⨅ v : List ι, vanishing (word (orbit ∘ Y) v)

theorem dense : ∃ w : List ι, w.length ≤ Fintype.card m ^ 2 ∧
    equations Y = RingHom.ker (substitution Y w) := by
  obtain ⟨w,hw,e⟩ := bounded_dense_product (orbit ∘ Y) (fun _ => identity _) (prime Y)
  exact ⟨w,hw,e.symm.trans (relations Y w)⟩

/-- Degree of the parametrization before elimination. -/
theorem degree (w : List ι) (a b : m) : (param Y w a b).totalDegree ≤ w.length := by
  induction w generalizing a with
  | nil =>
    simp [param,Matrix.one_apply]
    split <;> simp
  | cons i w ih =>
    rw [param, Matrix.mul_apply]
    apply totalDegree_finsetSum_le
    intro k _
    apply le_trans _ (show 1 + w.length ≤ (i :: w).length by simp [Nat.add_comm])
    apply (totalDegree_mul _ _).trans
    refine Nat.add_le_add ?_ ((totalDegree_rename_le _ _).trans (ih k))
    rw [cochar,Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,Matrix.map_apply]
    apply (totalDegree_add _ _).trans
    refine max_le ?_ ((totalDegree_mul _ _).trans ?_)
    · rw [Matrix.one_apply]
      split <;> simp
    · rw [totalDegree_C,add_zero]
      rw [sub_eq_add_neg]
      apply (totalDegree_add _ _).trans
      refine max_le (by simp) ?_
      rw [← neg_one_mul]
      apply (totalDegree_mul _ _).trans
      rw [show (-1 : Ring (w.length + 1)) = C (-1) by simp, totalDegree_C]
      simp

end Periods.HodgeWords
