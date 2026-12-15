import Periods.OrbitFrame

/-! # Small invariant maps, simultaneously for the two types of tests

A fixed integral matrix of linear forms represents the differentiated
action on the space of maps. Applying it to the Lie generators gives
one rectangular integer matrix. We take a spanning set of its kernel
over the integers, including rank zero. -/
noncomputable section
open Module
namespace Periods.Packet
open Orbit
variable {m W S T : Type} [Fintype m] [DecidableEq m] [AddCommGroup W] [Module ℂ W]
    [Fintype S] [Fintype T] {b c : ℝ}



/-- A matrix of integral linear forms in the entries of the Lie
element. Fixed rational changes of basis can be cleared once. -/
structure LinearSystem (m S T : Type) [Fintype m] [DecidableEq m]
    [Fintype S] [Fintype T] (W : Type) [AddCommGroup W] [Module ℂ W] where
  coordinates : (S → ℂ) ≃ₗ[ℂ] W
  numerator : T → S → (m × m) → ℤ
  differential : End ℂ (m → ℂ) →ₗ[ℂ] W →ₗ[ℂ] T → ℂ
  entries : ∀ A : End ℂ (m → ℂ), ∀ v : S → ℂ, ∀ i, differential A (coordinates v) i =
    ∑ j, (∑ p : m × m, (numerator i j p : ℂ) * LinearMap.toMatrix' A p.1 p.2) * v j

namespace LinearSystem
variable (u : LinearSystem m S T W) {A : Submodule ℂ (End ℂ (m → ℂ))}
  (f : LieFrame m A b c)

def weight := 1 + ∑ i, ∑ j, ∑ p, ‖u.numerator i j p‖
def size (b : ℝ) := cost (Fintype.card S) (u.weight * b)
def matrix : Matrix ((m × m) × T) S ℤ :=
  Matrix.of fun i j => ∑ p, u.numerator i.2 j p * f.gens i.1 p

theorem weight_ge : 1 ≤ u.weight := le_add_of_nonneg_right (by positivity)

theorem entry_bound (i : (m × m) × T) (j : S) (hb : 1 ≤ b) :
    ‖u.matrix f i j‖ ≤ u.weight * b := by
  have h0 := zero_le_one.trans hb
  have h : ∑ p, ‖u.numerator i.2 j p‖ ≤ u.weight := by
    unfold weight
    apply le_add_of_nonneg_of_le zero_le_one
    apply (Finset.single_le_sum (f := fun j => ∑ p, ‖u.numerator i.2 j p‖)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f := fun i => ∑ j, ∑ p, ‖u.numerator i j p‖)
      (fun _ _ => by positivity) (Finset.mem_univ i.2)
  apply (norm_sum_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right h h0)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro p _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (f.small _ _) (norm_nonneg _)

theorem evaluate (v : S → ℂ) (i : m × m) (j : T) :
    ((Orbit.cast ℂ (u.matrix f)).mulVecLin v) (i,j) =
      u.differential (Adapted.ofZ (f.gens i)) (u.coordinates v) j := by
  rw [u.entries]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Orbit.cast,Matrix.map_apply,
    matrix,Matrix.of_apply,Int.cast_sum,Int.cast_mul,Adapted.ofZ_coord]

def fixed (A : Submodule ℂ (End ℂ (m → ℂ))) : Submodule ℂ W where
  carrier := {w | ∀ X ∈ A, u.differential X w = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {_ _} h k X hx => by rw [map_add,h X hx,k X hx,add_zero]
  smul_mem' := fun a _ h X hx => by rw [map_smul,h X hx,smul_zero]

theorem fixed_iff (v : S → ℂ) :
    u.coordinates v ∈ u.fixed A ↔ v ∈ (Orbit.cast ℂ (u.matrix f)).mulVecLin.ker := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    funext ⟨i,j⟩
    rw [u.evaluate]
    have hm : Adapted.ofZ (f.gens i) ∈ A := by
      exact f.span.le (Submodule.subset_span (Set.mem_range_self i))
    exact congrFun (h _ hm) j
  intro h X hx
  rw [← f.span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    funext j
    exact (u.evaluate f v i j).symm.trans (congrFun h (i,j))
  | zero => simp
  | add a b _ _ h k => rw [map_add,LinearMap.add_apply,h,k,add_zero]
  | smul a x _ h => rw [map_smul,LinearMap.smul_apply,h,smul_zero]

def small (A : Submodule ℂ (End ℂ (m → ℂ))) (b : ℝ) : Set W :=
  {w | w ∈ u.fixed A ∧ ∃ v : S → ℤ, (∀ i, ‖v i‖ ≤ u.size b) ∧
    u.coordinates (fun i => (v i : ℂ)) = w}

include f in
theorem spans (hb : 1 ≤ b) : Submodule.span ℂ (u.small A b) = u.fixed A := by
  classical
  obtain ⟨v,bound,sp⟩ := small_kernel ℂ (u.matrix f)
    (one_le_mul_of_one_le_of_one_le u.weight_ge hb) (fun i j => u.entry_bound f i j hb)
  apply le_antisymm (Submodule.span_le.mpr (fun _ h => h.1))
  intro w hw
  obtain ⟨z,rfl⟩ := u.coordinates.surjective w
  rw [u.fixed_iff f,← sp] at hw
  induction hw using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    apply Submodule.subset_span
    refine ⟨(u.fixed_iff f _).mpr ?_,v i,bound i,rfl⟩
    rw [← sp]
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ h k => rw [map_add]; exact Submodule.add_mem _ h k
  | smul a x _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

end LinearSystem
end Periods.Packet
