import Periods.Matrices
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Algebra.MvPolynomial.Funext

/-! # A bounded dense product of irreducible matrix sets

We work with the vanishing ideal in affine matrix space, so no choice of
coordinates on GL, or dimension theorem for algebraic groups, is required.
The indexing family may be infinite.
-/
noncomputable section
open MvPolynomial
namespace Periods.MatrixLocus

abbrev Pol (m : Type) := MvPolynomial (m × m) ℂ
variable {m ι : Type}

def atMatrix (A : Sq m) : Pol m →ₐ[ℂ] ℂ := aeval fun ij => A ij.1 ij.2

def vanishing (S : Set (Sq m)) : Ideal (Pol m) :=
  ⨅ A ∈ S, RingHom.ker (atMatrix A)

theorem mem {f : Pol m} {S : Set (Sq m)} :
    f ∈ vanishing S ↔ ∀ A ∈ S, atMatrix A f = 0 := by
  simp [vanishing,RingHom.mem_ker]

theorem mono {S T : Set (Sq m)} (h : S ⊆ T) : vanishing T ≤ vanishing S := by
  exact fun _ hf => mem.mpr fun A ha => mem.mp hf A (h ha)

theorem proper {S : Set (Sq m)} (s : S.Nonempty) : vanishing S ≠ ⊤ := by
  obtain ⟨A,hA⟩ := s
  intro h
  have e := mem.mp (show (1 : Pol m) ∈ vanishing S by rw [h]; trivial) A hA
  simp at e

variable [Fintype m] [DecidableEq m]

def genericMatrix (m : Type) : Matrix m m (Pol m) := Matrix.of fun i j => X (i,j)

/-- Polynomial substitution for translation by a fixed matrix. -/
def translate (A : Matrix m m (Pol m)) : Pol m →ₐ[ℂ] Pol m :=
  aeval fun ij => A ij.1 ij.2

theorem specialize (A : Sq m) (M : Matrix m m (Pol m)) (f : Pol m) :
    atMatrix A (translate M f) = atMatrix ((atMatrix A).toRingHom.mapMatrix M) f := by
  rw [atMatrix, translate, aeval_eq_bind₁, aeval_bind₁]
  rfl

theorem eval_genericMatrix (A : Sq m) : (atMatrix A).toRingHom.mapMatrix (genericMatrix m) = A := by
  ext i j
  change aeval (fun x : m × m => A x.1 x.2) (X (i,j)) = _
  rw [aeval_X]

def constant (A : Sq m) : Matrix m m (Pol m) := (C : ℂ →+* Pol m).mapMatrix A

theorem eval_constant (A B : Sq m) : (atMatrix A).toRingHom.mapMatrix (constant B) = B := by
  ext i j
  change aeval (fun x : m × m => A x.1 x.2) (C (B i j)) = _
  rw [aeval_C]
  rfl

def left (A : Sq m) := translate (constant A * genericMatrix m)
def right (B : Sq m) := translate (genericMatrix m * constant B)

@[simp] theorem eval_left (A B : Sq m) (f : Pol m) :
    atMatrix B (left A f) = atMatrix (A * B) f := by
  rw [left, specialize, map_mul, eval_constant, eval_genericMatrix]

@[simp] theorem eval_right (A B : Sq m) (f : Pol m) :
    atMatrix A (right B f) = atMatrix (A * B) f := by
  rw [right, specialize, map_mul, eval_constant, eval_genericMatrix]

def product (S T : Set (Sq m)) := Set.image2 (· * ·) S T

omit [DecidableEq m] in
theorem mem_product {f : Pol m} {S T : Set (Sq m)} :
    f ∈ vanishing (product S T) ↔ ∀ A ∈ S, ∀ B ∈ T, atMatrix (A * B) f = 0 := by
  simp only [mem,product,Set.forall_mem_image2]

/-- A direct proof of irreducibility using the two families of slices. -/
theorem prime_product {S T : Set (Sq m)} (s : S.Nonempty) (t : T.Nonempty)
    (p : (vanishing S).IsPrime) (q : (vanishing T).IsPrime) :
    (vanishing (product S T)).IsPrime := by
  refine ⟨proper (s.image2 t), ?_⟩
  intro f g hfg
  by_cases hf : f ∈ vanishing (product S T)
  · exact Or.inl hf
  right
  rw [mem_product] at hf ⊢
  push Not at hf
  obtain ⟨A,hA,B,hB,h⟩ := hf
  have column (D : Sq m) (hd : D ∈ T) (hne : atMatrix (A * D) f ≠ 0) :
      right D g ∈ vanishing S := by
    have h' : right D f * right D g ∈ vanishing S := by
      rw [← map_mul]
      exact mem.mpr fun U hu => by simpa using mem_product.mp hfg U hu D hd
    exact (p.mem_or_mem h').resolve_left fun h'' => hne (by simpa using mem.mp h'' A hA)
  intro U hu
  have h' : left A f * left U g ∈ vanishing T := by
    apply mem.mpr
    intro D hd
    rw [map_mul,eval_left,eval_left]
    by_cases e : atMatrix (A * D) f = 0
    · rw [e,zero_mul]
    exact mul_eq_zero_of_right _ (by simpa using mem.mp (column D hd e) U hu)
  have hg := (q.mem_or_mem h').resolve_left fun h'' => h (by simpa using mem.mp h'' B hB)
  intro D hd
  simpa using mem.mp hg D hd

variable (S : ι → Set (Sq m))

def word : List ι → Set (Sq m)
  | [] => {1}
  | i :: w => product (S i) (word w)

theorem word_one (e : ∀ i, 1 ∈ S i) (w : List ι) : 1 ∈ word S w := by
  induction w with
  | nil => exact Set.mem_singleton _
  | cons i w ih => exact ⟨1,e i,1,ih,one_mul 1⟩

theorem word_prime (e : ∀ i, 1 ∈ S i) (p : ∀ i, (vanishing (S i)).IsPrime) (w : List ι) :
    (vanishing (word S w)).IsPrime := by
  induction w with
  | nil =>
    have h : vanishing (word S []) = RingHom.ker (atMatrix (1 : Sq m)) := by
      ext f
      simp [mem,word,RingHom.mem_ker]
    rw [h]
    exact RingHom.ker_isPrime _
  | cons i w ih => exact prime_product ⟨_, e i⟩ ⟨_,word_one S e w⟩ (p i) ih

theorem drop (e : ∀ i, 1 ∈ S i) (i : ι) (w : List ι) :
    vanishing (word S (i :: w)) ≤ vanishing (word S w) :=
  mono fun A ha => ⟨1,e i,A,ha,one_mul A⟩

def Stable (w : List ι) : Prop :=
  ∀ i, vanishing (word S (i :: w)) = vanishing (word S w)

/-- Each strict step uses at least one unit of prime height. -/
theorem stabilize (e : ∀ i, 1 ∈ S i) (p : ∀ i, (vanishing (S i)).IsPrime)
    (n : ℕ) (w : List ι) (h : (vanishing (word S w)).height ≤ (n : ℕ∞)) :
    ∃ u, u.length ≤ w.length + n ∧ Stable S u := by
  induction n generalizing w with
  | zero =>
    refine ⟨w,by simp,?_⟩
    intro i
    by_contra bad
    have := word_prime S e p w
    have := word_prime S e p (i :: w)
    have a := (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne (drop S e i w) bad)).trans h
    simp at a
  | succ n ih =>
    by_cases ok : Stable S w
    · exact ⟨w,by omega,ok⟩
    unfold Stable at ok
    push Not at ok
    obtain ⟨i,hi⟩ := ok
    have := word_prime S e p w
    have := word_prime S e p (i :: w)
    have a := (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne (drop S e i w) hi)).trans h
    rw [Nat.cast_succ] at a
    obtain ⟨u,hu,v⟩ := ih (i :: w) ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp a)
    exact ⟨u, by simp only [List.length_cons] at hu; omega, v⟩

theorem universal {w : List ι} (e : ∀ i, 1 ∈ S i) (h : Stable S w) (v : List ι) :
    vanishing (word S w) ≤ vanishing (word S v) := by
  induction v with
  | nil => exact mono (Set.singleton_subset_iff.mpr (word_one S e w))
  | cons i v ih =>
    intro f hf
    apply mem_product.mpr
    intro A ha B hb
    rw [← h i] at hf
    have hl : left A f ∈ vanishing (word S w) :=
      mem.mpr fun D hd => by simpa using mem_product.mp hf A ha D hd
    simpa using mem.mp (ih hl) B hb

/-- The ideal cutting out all words is the prime ideal of a single word
of length at most the number of matrix entries. -/
theorem bounded_dense_product (e : ∀ i, 1 ∈ S i) (p : ∀ i, (vanishing (S i)).IsPrime) :
    ∃ w : List ι, w.length ≤ Fintype.card m ^ 2 ∧
      vanishing (word S w) = ⨅ v : List ι, vanishing (word S v) := by
  have := word_prime S e p []
  have a := Ideal.height_le_ringKrullDim_of_isPrime (I := vanishing (word S []))
  rw [show ringKrullDim (Pol m) = (↑(↑(Fintype.card m ^ 2) : ℕ∞) : WithBot ℕ∞) by
    simp [Pol,MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, Nat.card_eq_fintype_card, sq]] at a
  obtain ⟨w, hw, h⟩ := stabilize S e p (Fintype.card m ^ 2) [] (WithBot.coe_le_coe.mp a)
  exact ⟨w,by simpa using hw,le_antisymm (le_iInf (universal S e h)) (iInf_le _ w)⟩

end Periods.MatrixLocus
