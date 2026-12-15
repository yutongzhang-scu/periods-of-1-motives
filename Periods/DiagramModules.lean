import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # The finite-diagram algebra calculation

For a finite rational diagram, the algebra of endomorphisms embeds
as a left module in a finite direct sum of its vertex representations.
Every finite left module is consequently a quotient of a submodule
of finitely many copies of these representations.
-/
noncomputable section
open Module
namespace Periods.Geometry.FiniteDiagram

variable {ι : Type} [Fintype ι] (V : ι → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, FiniteDimensional ℚ (V i)]

structure Arrow where
  src : ι
  dst : ι
  map : V src →ₗ[ℚ] V dst

def algebra (arrows : Set (Arrow V)) : Subalgebra ℚ (∀ i, End ℚ (V i)) where
  carrier := {a | ∀ e ∈ arrows, ∀ x, a e.dst (e.map x) = e.map (a e.src x)}
  zero_mem' := by intro e _ x; simp
  one_mem' := by intro e _ x; simp
  add_mem' {a b} ha hb := by
    intro e he x
    change a _ _ + b _ _ = e.map (a _ _ + b _ _)
    rw [ha e he,hb e he,map_add]
  mul_mem' {a b} ha hb := by
    intro e he x
    change a _ (b _ (e.map x)) = e.map (a _ (b _ x))
    rw [hb e he,ha e he]
  algebraMap_mem' := by
    intro c e he x
    change c • e.map x = e.map (c • x)
    rw [map_smul]

variable (R : Type) [Ring R] [Algebra ℚ R]
    [∀ i, Module R (V i)]

abbrev Rows := ∀ i, Fin (finrank ℚ (V i)) → V i

def evaluate : R →ₗ[R] Rows V where
  toFun a i j := a • finBasis ℚ (V i) j
  map_add' a b := by funext i j; exact add_smul a b _
  map_smul' a b := by funext i j; exact mul_smul a b _

def Faithful : Prop := ∀ a b : R, (∀ i, ∀ x : V i, a • x = b • x) → a = b

omit [Fintype ι] [Algebra ℚ R] in
theorem injection (h : Faithful V R) : Function.Injective (evaluate V R) := by
  intro a b e
  apply h
  intro i x
  have step (j : Fin (finrank ℚ (V i))) :
      a • finBasis ℚ (V i) j = b • finBasis ℚ (V i) j := congrFun (congrFun e i) j
  conv_lhs => rw [← (finBasis ℚ (V i)).sum_repr x]
  conv_rhs => rw [← (finBasis ℚ (V i)).sum_repr x]
  rw [Finset.smul_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_comm a,smul_comm b,step]

def many (n : ℕ) : (Fin n → R) →ₗ[R] (Fin n → Rows V) :=
  LinearMap.pi fun i => (evaluate V R).comp (LinearMap.proj i)

variable (M : Type) [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
  [Module R M] [IsScalarTower ℚ R M]

omit [Fintype ι] in
theorem subquotient (h : Faithful V R) :
    ∃ n, ∃ S : Submodule R (Fin n → Rows V), ∃ q : S →ₗ[R] M, Function.Surjective q := by
  let : Module.Finite R M := Module.Finite.of_restrictScalars_finite ℚ R M
  obtain ⟨n,S,⟨e⟩⟩ := Module.Finite.exists_fin_quot_equiv R M
  have inj : Function.Injective (many V R n) :=
    fun a b h' => funext fun i => injection V R h (congrFun h' i)
  let j := LinearEquiv.ofInjective (many V R n) inj
  exact ⟨n,(many V R n).range,e.toLinearMap.comp (S.mkQ.comp j.symm.toLinearMap),
    e.surjective.comp (S.mkQ_surjective.comp j.symm.surjective)⟩

section Evaluation

variable (arrows : Set (Arrow V))

def vertexMap (i : ι) : algebra V arrows →+* End ℚ (V i) where
  toFun a := a.val i
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The canonical left action of diagram endomorphisms on a vertex. -/
@[instance_reducible] def vertexAction (i : ι) : Module (algebra V arrows) (V i) :=
  Module.compHom (V i) (vertexMap V arrows i)

attribute [local instance] vertexAction

omit [Fintype ι] [∀ i, FiniteDimensional ℚ (V i)] in
theorem joint_faithful : Faithful V (algebra V arrows) := by
  intro a b h
  exact Subtype.ext (funext (fun i => LinearMap.ext (fun x => h i x)))

variable (W : Type) [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    [Module (algebra V arrows) W] [IsScalarTower ℚ (algebra V arrows) W]

omit [Fintype ι] in
theorem diagram_subquotient :
    ∃ n, ∃ S : Submodule (algebra V arrows) (Fin n → Rows V),
      ∃ q : S →ₗ[algebra V arrows] W, Function.Surjective q :=
  subquotient V (algebra V arrows) W (joint_faithful V arrows)

end Evaluation
end Periods.Geometry.FiniteDiagram
