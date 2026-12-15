import Periods.PathComparison
import Mathlib.Tactic.Positivity

/-! # Inverse limit of the finite-level comparisons
Compatible sequences are an additive subgroup of the product. The
levelwise additive equivalence and its inverse preserve compatibility.
-/
noncomputable section
namespace Periods.Path

structure Tower where
  level : ℕ → Type
  [group : ∀ n, AddCommGroup (level n)]
  down : ∀ n, level (n+1) →+ level n

attribute [instance] Tower.group

def Tower.limit (T : Tower) : AddSubgroup (∀ n, T.level n) where
  carrier := {x | ∀ n, T.down n (x (n+1)) = x n}
  zero_mem' n := map_zero _
  add_mem' := by
    intro x y hx hy n
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx n) (hy n))
  neg_mem' := by
    intro x hx n
    exact (map_neg _ _).trans (congrArg Neg.neg (hx n))

def Tower.compare {A B : Tower} (f : ∀ n, A.level n →+ B.level n)
    (compat : ∀ n v, B.down n (f (n+1) v) = f n (A.down n v))
    (bij : ∀ n, Function.Bijective (f n)) : A.limit ≃+ B.limit where
  toFun x := ⟨fun n => f n (x.val n),fun n => (compat n _).trans (congrArg (f n) (x.property n))⟩
  invFun y := ⟨fun n => (AddEquiv.ofBijective (f n) (bij n)).symm (y.val n),by
    intro n
    have e (k : ℕ) : f k ((AddEquiv.ofBijective (f k) (bij k)).symm (y.val k)) = y.val k :=
      (AddEquiv.ofBijective (f k) (bij k)).apply_symm_apply _
    apply (bij n).injective
    rw [← compat,e,e]
    exact y.property n⟩
  left_inv x := Subtype.ext (funext fun n =>
    (AddEquiv.ofBijective (f n) (bij n)).symm_apply_apply (x.val n))
  right_inv y := Subtype.ext (funext fun n =>
    (AddEquiv.ofBijective (f n) (bij n)).apply_symm_apply (y.val n))
  map_add' x y := Subtype.ext (funext fun n => map_add (f n) (x.val n) (y.val n))

def levelSize : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 * levelSize n

theorem level_pow (n : ℕ) : levelSize n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [levelSize,ih,pow_succ,mul_comm]

variable {G : Type} [AddCommGroup G]

def dyadic (R : G) : Tower where
  level n := D R (levelSize n)
  down n := transition R (levelSize n)

/-- Finite relative homology, with the comparison supplied by evaluation
of the relative cohomology class. The maps on the absolute and boundary
terms are given independently of the comparison in the middle. -/
structure Relative (R : G) where
  H : Tower
  i : ∀ n, torsion G (levelSize n) →+ H.level n
  π : ∀ n, H.level n →+ Residues (levelSize n)
  onto : ∀ n, Function.Surjective (π n)
  kernel : ∀ n v, π n v = 0 ↔ ∃ t, i n t = v
  evaluate : ∀ n, H.level n →+ D R (levelSize n)
  left : ∀ n t, evaluate n (i n t) = iota R (levelSize n) t
  right : ∀ n v, boundary R (levelSize n) (evaluate n v) = π n v
  compat : ∀ n v, transition R (levelSize n) (evaluate (n+1) v) = evaluate n (H.down n v)

def Relative.comparison {R : G} (p : Relative R) : p.H.limit ≃+ (dyadic R).limit :=
  Tower.compare (B := dyadic R) p.evaluate p.compat fun n =>
    comparison_bijective (by rw [level_pow]; positivity) (p.i n) (p.π n)
      (p.onto n) (p.kernel n) (p.evaluate n) (p.left n) (p.right n)

end Periods.Path
