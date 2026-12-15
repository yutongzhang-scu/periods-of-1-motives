import Periods.AdjacentBlocks
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Group

/-! # Recovering the graded and adjacent blocks, §5 -/
noncomputable section
namespace Periods.Packet
open Module
variable {k : Type*} [Field k] {B U : Type*} [AddCommGroup B] [Module k B]
    [AddCommGroup U] [Module k U] {G : Type*} [Group G]

/-- A collection of endomorphisms commuting with a given operator
is closed under linear combinations. Apply to an equivariant projector
expanded in an invariant basis. -/
theorem commute_span (g P : End k B) (S : Set (End k B))
    (comm : ∀ X ∈ S, g * X = X * g) (hp : P ∈ Submodule.span k S) :
    g * P = P * g := by
  induction hp using Submodule.span_induction with
  | mem x hx => exact comm x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, add_mul, hx, hy]
  | smul a x _ hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- Test membership using the bounded-degree polynomial representation.
The evaluation identity encodes the inverse in the left action. -/
theorem graded (J : Subgroup G) (g : G) (R : G → End k B) (ev : G → Module.Dual k B)
    (I : Submodule k B) (cuts : ∀ a, (∀ f ∈ I, ev a f = 0) ↔ a ∈ J)
    (translate : ∀ f, ev g⁻¹ f = ev 1 (R g f))
    (P : End k B) (image : P.range = I)
    (S : Set (End k B)) (hp : P ∈ Submodule.span k S)
    (exactness : ∀ X ∈ S, R g * X = X * R g) :
    g ∈ J := by
  have h := commute_span (R g) P S exactness hp
  apply J.inv_mem_iff.mp
  apply (cuts _).mp
  intro f hf
  rw [translate]
  apply (cuts 1).mpr J.one_mem
  rw [← image] at hf ⊢
  obtain ⟨a, rfl⟩ := hf
  exact ⟨R g a, DFunLike.congr_fun h.symm a⟩

/-- The two linear equations in the paper imply that R is a projector
with *exactly* the prescribed kernel. -/
theorem projection (R : End k U) (B₁ : Submodule k U)
    (kill : ∀ u ∈ B₁, R u = 0) (lift : ∀ u, R u - u ∈ B₁) :
    R * R = R ∧ R.ker = B₁ := by
  constructor
  · apply LinearMap.ext
    intro u
    have h := kill _ (lift u)
    rw [map_sub, sub_eq_zero] at h
    exact h
  · ext u
    rw [LinearMap.mem_ker]
    refine ⟨fun h => ?_, kill u⟩
    have a := lift u
    rw [h, zero_sub] at a
    exact B₁.neg_mem_iff.mp a

/-- Map of the auxiliary extension to its pure part. -/
def auxMap (R : End k U) (c : U) : U × k →ₗ[k] U where
  toFun v := R (v.1 - v.2 • c)
  map_add' := by
    intro a b
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_sub, map_add]
    abel
  map_smul' := by
    intro t a
    simp [smul_sub, mul_smul]

theorem aux_equivariant (R A : End k U) (c b : U) (B₁ : Submodule k U)
    (hR : R.ker = B₁) (comm : R*A = A*R) (fixed : A c + b - c ∈ B₁)
    (y : U) (t : k) :
    auxMap R c (A y + t • b, t) = A (auxMap R c (y,t)) := by
  rw [← hR, LinearMap.mem_ker] at fixed
  have h : ∀ v, R (A v) = A (R v) := DFunLike.congr_fun comm
  rw [map_sub, map_add, h, sub_eq_zero] at fixed
  change R (A y + t • b - t • c) = A (R (y - t • c))
  rw [map_sub, map_add, h, map_smul, map_smul, map_sub, map_smul, map_sub, map_smul]
  have hh := congrArg (fun v => t • v) fixed
  simp only [smul_add] at hh
  rw [← hh]
  abel

theorem translation_mem (R : End k U) (c b : U) (B₁ : Submodule k U)
    (hR : R.ker = B₁) (respects : auxMap R c (b,1) = auxMap R c (0,1)) :
    b ∈ B₁ := by
  rw [← hR, LinearMap.mem_ker]
  change R (b - (1 : k) • c) = R (0 - (1 : k) • c) at respects
  rw [map_sub, map_sub, map_zero] at respects
  exact sub_left_inj.mp respects

/-- Surjectivity of the adjacent projection also covers zero-sized blocks. -/
theorem adjacent_surjective (k L H T : Type*) [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup H] [Module k H] [AddCommGroup T] [Module k T] :
    Function.Surjective (adjacent k L H T) := by
  rintro ⟨a,b⟩
  exact ⟨(a,-b,0), by simp [adjacent]⟩

theorem central_commutes (k L H T : Type*) [Field k] [AddCommGroup L] [Module k L]
    [AddCommGroup H] [Module k H] [AddCommGroup T] [Module k T]
    (x y : BlockData k L H T) (hx : adjacent k L H T x = 0) :
    blockMul k L H T x y = blockMul k L H T y x := by
  obtain ⟨ha,hb⟩ := (adjacent_eq_zero_iff k L H T x).mp hx
  simp [blockMul, ha, hb, add_comm]

/-- Lift the graded component, then remove the translation of the
remaining unitriangular element. π only needs to be additive on K. -/
theorem mod_central (J K D : Subgroup G) (π : G → U)
    (mul : ∀ a ∈ K, ∀ b ∈ K, π (a*b) = π a + π b)
    (ker : ∀ a ∈ K, π a = 0 ↔ a ∈ D)
    (g j : G) (hj : j ∈ J) (hk : j⁻¹ * g ∈ K)
    (R : End k U) (c : U)
    (image : ∀ b ∈ R.ker, ∃ a ∈ J, a ∈ K ∧ π a = b)
    (respect : auxMap R c (π (j⁻¹*g),1) = auxMap R c (0,1)) :
    ∃ a ∈ J, ∃ b ∈ D, g = a * b := by
  obtain ⟨a, ha, hK, hπ⟩ := image _ (translation_mem R c _ _ rfl respect)
  refine ⟨j*a, J.mul_mem hj ha, a⁻¹*(j⁻¹*g), ?_, by group⟩
  apply (ker _ (K.mul_mem (K.inv_mem hK) hk)).mp
  have z := (ker 1 K.one_mem).mpr D.one_mem
  have h := mul _ (K.inv_mem hK) _ hK
  rw [inv_mul_cancel, z, hπ] at h
  rw [mul _ (K.inv_mem hK) _ hk, ← h]

end Periods.Packet

