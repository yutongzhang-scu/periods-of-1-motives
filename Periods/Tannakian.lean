import Periods.RealizedQuotient
import Periods.Conclusion

/-! # Realizations of tensor words and Tannakian descent

A word is syntax. Its comparison matrix, infinitesimal action, chain
rule, and bracket compatibility are computed by recursion. An object of
the generated tensor category is used through its exact fiber functors.
The Tannakian input and André's identification concern the groups.
There is no period lower bound in either input. -/
noncomputable section
open Module
namespace Periods.Realization
open Transport
variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

inductive Word
  | generator
  | copies (rank : ℕ)
  | dual (a : Word)
  | tensor (a b : Word)
  | sum (a b : Word)
  deriving Repr

structure Evaluated (P : Sq m) where
  carrier : Type
  [f : Fintype carrier]
  [d : DecidableEq carrier]
  tensor : Tensor P carrier
  bracket : tensor.LieCompatible

attribute [instance] Evaluated.f Evaluated.d

def Word.eval (P : Sq m) (hp : IsUnit P.det) : Word → Evaluated P
  | .generator => ⟨m, Tensor.generator P hp, Tensor.generator_lieCompatible P hp⟩
  | .copies a => ⟨Fin a, Tensor.trivial P (Fin a), Tensor.trivial_lieCompatible P (Fin a)⟩
  | .dual a =>
    let u := a.eval P hp
    ⟨u.carrier, u.tensor.dual, u.tensor.dual_lieCompatible u.bracket⟩
  | .tensor a b =>
    let u := a.eval P hp
    let v := b.eval P hp
    ⟨u.carrier × v.carrier, u.tensor.tensor v.tensor,
      u.tensor.tensor_lieCompatible v.tensor u.bracket v.bracket⟩
  | .sum a b =>
    let u := a.eval P hp
    let v := b.eval P hp
    ⟨u.carrier ⊕ v.carrier, u.tensor.sum v.tensor,
      u.tensor.sum_lieCompatible v.tensor u.bracket v.bracket⟩

/-- The two group dimensions are computed in the same faithful
representation. Smoothness of algebraic groups in characteristic zero
identifies each group dimension with the rank of its tangent space. -/
structure Object (n : Type) [Fintype n] [DecidableEq n] where
  comparison : Sq n
  iso : IsUnit comparison.det
  MT : Subgroup (End ℂ (n → ℂ))ˣ
  Gal : Subgroup (End ℂ (n → ℂ))ˣ

def tangent (H : Subgroup (End ℂ (m → ℂ))ˣ) :=
  MatrixLocus.tangent (groupRelations H)

def dimension (H : Subgroup (End ℂ (m → ℂ))ˣ) := finrank ℂ (tangent H)

structure SumRealization where
  index : Type
  [f : Fintype index]
  [d : DecidableEq index]
  M : Object index
  actions : Bool → Sq index
  deligne : IsMarked M.MT actions

attribute [instance] SumRealization.f SumRealization.d

/-- Tannakian generation and exactness for the given two fiber
functors. The final field is the faithfully flat image theorem on
Lie algebras in characteristic zero. -/
structure Generated (F : Ground) (M : SumRealization) (N : Object n) where
  word : Word
  k : ℕ
  diagram : Diagram F (word.eval M.M.comparison M.M.iso).tensor (tangent M.M.MT)
    N.comparison (Fin k)
  image : diagram.onQuot.range = tangent N.MT

variable {F : Ground} {M : SumRealization} {N : Object n}

theorem SumRealization.lie (A : SumRealization) :
    tangent A.M.MT = HodgeWords.Lie A.actions :=
  congrArg MatrixLocus.tangent A.deligne.relations

theorem Generated.bound (p : Generated F M N)
    (s : Spread F M.M.comparison (tangent M.M.MT)) :
    (dimension N.MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F N.comparison) := by
  obtain ⟨S,hQ,hA⟩ := p.diagram.realize
  have h := s.bound S
  rw [hQ,hA,p.image] at h
  exact h

/-- Only the finite transcendence degree case requires a local proof.
Motive-specific data occur in the generation and spreading inputs. -/
theorem period_inequality (F : Ground) (N : Object n) (andre : N.MT = N.Gal)
    (generators : SumRealization → Prop)
    (generation : ∃ M, generators M ∧ Nonempty (Generated F M N))
    (localTheory : FinTrdeg ℚ F → ∀ M, generators M →
      Nonempty (Spread F M.M.comparison (tangent M.M.MT))) :
    (dimension N.MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F N.comparison) ∧
      dimension N.MT = dimension N.Gal := by
  refine ⟨?_,congrArg dimension andre⟩
  by_cases hf : FinTrdeg ℚ F
  · obtain ⟨A,ha,⟨p⟩⟩ := generation
    obtain ⟨s⟩ := localTheory hf A ha
    exact p.bound s
  · exact infinite_base F N.comparison _ hf

end Periods.Realization
