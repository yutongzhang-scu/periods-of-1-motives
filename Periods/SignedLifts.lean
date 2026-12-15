import Periods.ClearDenominators

/-! # Signed columns of relations in a vector extension

The equality of base points is the only relation on the inputs.
We assemble the two lists of lifts, prove the bound on their lengths,
and identify the difference with the required vector-kernel element.
In particular one of the lists may be empty. -/
noncomputable section
namespace Periods.Heights
variable {I J : Type} [Fintype J] {X : Type}

def copies (v : J → X) (n : J → ℕ) : List X :=
  (Finset.univ.toList : List J).flatMap (fun j => List.replicate (n j) (v j))

theorem copies_sum {G : Type} [AddCommMonoid G] (v : J → X) (n : J → ℕ) (f : X → G) :
    ((copies v n).map f).sum = ∑ j, n j • f (v j) := by
  unfold copies
  have go (l : List J) :
      ((l.flatMap fun j => List.replicate (n j) (v j)).map f).sum =
        (l.map fun j => n j • f (v j)).sum := by
    induction l with
    | nil => simp
    | cons a l h =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_replicate,
        List.sum_replicate,h,List.map_cons,List.sum_cons]
  rw [go,Finset.sum_map_toList]

theorem copies_length (v : J → X) (n : J → ℕ) : (copies v n).length = ∑ j, n j := by
  have h := copies_sum v n (fun _ => (1:ℕ))
  simpa using h

theorem copies_mem {v : J → X} {n : J → ℕ} {x : X} (h : x ∈ copies v n) :
    ∃ j, x = v j := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  exact ⟨j,(List.mem_replicate.mp hj).2⟩

def lengthBudget (N : Matrix J I ℤ) [Fintype I] : ℕ := Fintype.card J * supEntry N

variable [Fintype I]

theorem copies_total (N : Matrix J I ℤ) (v : J → X) (i : I) :
    (copies v (fun j => (N j i).toNat)).length +
      (copies v (fun j => (-N j i).toNat)).length ≤ lengthBudget N := by
  rw [copies_length,copies_length,← Finset.sum_add_distrib]
  unfold lengthBudget
  rw [← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  have h := entry_sup N j i
  omega

/-- Coordinates of a homomorphism of extensions and one column of
marked points, at any one place. `D` is its discrepancy on sections.
The normals of the two vector spaces may be different. -/
structure Lifted (N : Matrix J I ℤ) (i : I) where
  A : Type
  [a : AddCommGroup A]
  B : Type
  [b : AddCommGroup B]
  VA : Type
  [va : NormedAddCommGroup VA]
  VB : Type
  [vb : NormedAddCommGroup VB]
  EA : Type
  [ea : AddCommGroup EA]
  EB : Type
  [eb : AddCommGroup EB]
  injA : VA →+ EA
  injB : VB →+ EB
  injective : Function.Injective injB
  f : A →+ B
  L : VA →+ VB
  F : EA →+ EB
  onKernel : ∀ v, F (injA v) = injB (L v)
  s : A → EA
  t : B → EB
  cA : A → A → VA
  cB : B → B → VB
  addA : ∀ x y, injA (cA x y) = s x + s y - s (x+y)
  addB : ∀ x y, injB (cB x y) = t x + t y - t (x+y)
  D : A → VB
  discrepancy : ∀ x, injB (D x) = F (s x) - t (f x)
  P : A
  Q : J → B
  relation : f P = ∑ j, N j i • Q j
  u : VA
  v : J → VB

attribute [instance] Lifted.a Lifted.b Lifted.va Lifted.vb Lifted.ea Lifted.eb

namespace Lifted
variable {N : Matrix J I ℤ} {i : I} (p : Lifted N i)

def Ptilde := p.s p.P + p.injA p.u
def Qtilde (j : J) := p.t (p.Q j) + p.injB (p.v j)
def marks (j : J) := (p.Q j,p.v j)

omit [Fintype I] in
theorem discrepancy_add (x y : p.A) :
    p.D x + p.D y - p.D (x+y) = p.L (p.cA x y) - p.cB (p.f x) (p.f y) := by
  apply p.injective
  simp only [map_sub,map_add,p.discrepancy,← p.onKernel,p.addA,p.addB]
  abel

omit [Fintype I] in
theorem marked_P : p.t (p.f p.P) + p.injB (p.D p.P + p.L p.u) = p.F p.Ptilde := by
  simp only [Ptilde,map_add,p.discrepancy,p.onKernel]
  abel

variable {E : ℝ}

structure Bounds (p : Lifted N i) (E : ℝ) : Prop where
  initial : ∃ M : ℝ, ∀ t, ‖p.D t‖ ≤ M
  diff : ∀ x y, ‖p.L (p.cA x y) - p.cB (p.f x) (p.f y)‖ ≤ E
  sum : ∀ x y, ‖p.cB x y‖ ≤ E
  source : ‖p.L p.u‖ ≤ E
  target : ∀ j, ‖p.v j‖ ≤ E

def column (h : p.Bounds E) : Relation E (lengthBudget N) where
  A := p.A
  B := p.B
  V := p.VB
  f := p.f
  x := p.P
  D := p.D
  C := p.cB
  init := h.initial
  cocycle := fun x y => by rw [p.discrepancy_add]; exact h.diff _ _
  addition := h.sum
  correction := p.L p.u
  bound := h.source
  pos := copies p.marks (fun j => (N j i).toNat)
  neg := copies p.marks (fun j => (-N j i).toNat)
  length := copies_total N p.marks i
  marks := by
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨j,rfl⟩ := copies_mem ht
      exact h.target j
    · obtain ⟨j,rfl⟩ := copies_mem ht
      exact h.target j
  equal := by
    rw [copies_sum,copies_sum]
    have k := signed_column p.Q (fun j => N j i) (p.f p.P)
    rw [← p.relation,sub_self] at k
    exact sub_eq_zero.mp k.symm

def Delta := (∑ j, N j i • p.Qtilde j) - p.F p.Ptilde

theorem column_value (h : p.Bounds E) : p.injB (p.column h).delta = p.Delta := by
  refine ((p.column h).lifted p.t p.injB p.addB).symm.trans ?_
  unfold Delta
  rw [signed_column]
  simp only [Relation.right,column,List.map_cons,List.sum_cons,copies_sum]
  rw [← p.marked_P]
  rfl

end Lifted
end Periods.Heights
