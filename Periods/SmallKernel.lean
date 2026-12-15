import Periods.KernelColumns
import Periods.DeterminantCost

/-! # Bounded integral bases for linear kernels

An integer matrix with bounded entries defines a kernel over any
characteristic zero field. Its spanning columns have common integer
coordinates, bounded by the number of variables and the entry bound.
This does not assert they form a basis of the saturated integral lattice.
-/
noncomputable section
open Module Matrix Filter
namespace Periods.Orbit
open Packet
variable {R S K : Type} [Fintype R] [Fintype S] [DecidableEq S] [Field K] [CharZero K]
  {b : ℝ} {n : ℕ}

theorem int_det (M : Matrix (Fin n) (Fin n) ℤ) (hb : 0 ≤ b) (h : ∀ i j, ‖M i j‖ ≤ b) :
    ‖M.det‖ ≤ (n.factorial : ℝ) * b^n := by
  have t := minor_bound hb (M.map (fun z => (z : ℂ))) (by intro i j; simpa only [map_apply,Complex.norm_intCast,Int.norm_eq_abs] using h i j)
  rw [← Int.cast_det,Complex.norm_intCast] at t
  rwa [Int.norm_eq_abs]

def cost (n : ℕ) (b : ℝ) := (1+(n:ℝ)) * ((n.factorial:ℝ) * b^n)

def intColumns (M : Matrix R S ℤ) (c : Fin n → S) (r : Fin n → R) (s j : S) :=
  (M.submatrix r c).det * (Pi.single s 1 : S → ℤ) j -
    ∑ i, ((M.submatrix r c).updateCol i (M.col s ∘ r)).det * (Pi.single (c i) 1 : S → ℤ) j

omit [Fintype R] [Fintype S] in
theorem smallColumns (M : Matrix R S ℤ) (h : ∀ i j, ‖M i j‖ ≤ b)
    (hb : 1 ≤ b) (c : Fin n → S) (r : Fin n → R) (s j : S) :
    ‖intColumns M c r s j‖ ≤ cost n b := by
  have h0 : 0 ≤ b := by linarith
  have bound (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, ‖A i j‖ ≤ b) (u : S) :
      ‖A.det * (Pi.single u 1 : S → ℤ) j‖ ≤ (n.factorial:ℝ) * b^n := by
    by_cases hj : j = u
    · simpa [hj] using int_det A h0 hA
    rw [Pi.single_eq_of_ne hj,mul_zero,norm_zero]
    positivity
  unfold intColumns
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add (bound _ (fun i k => h (r i) (c k)) _) (norm_sum_le _ _))
  rw [cost,add_mul,one_mul]
  apply add_le_add le_rfl
  apply (Finset.sum_le_sum (fun (i : Fin n) _ =>
    bound ((M.submatrix r c).updateCol i (M.col s ∘ r)) (by
      intro a z
      rw [Matrix.updateCol_apply]
      split <;> exact h _ _) (c i))).trans
  simp

def cast (K : Type) [Field K] (M : Matrix R S ℤ) : Matrix R S K := M.map (fun z => (z : K))

omit [CharZero K] [Fintype R] in
theorem castColumns (M : Matrix R S ℤ) (p : RankMinor (cast K M)) (s j : S) :
    (intColumns M p.cols p.rows s j : K) = generator p s j := by
  let r := p.rows
  let c := p.cols
  have det : ((M.submatrix r c).det : K) = ((cast K M).submatrix r c).det := Int.cast_det _
  have upd (i : Fin (cast K M).rank) :
      (((M.submatrix r c).updateCol i (M.col s ∘ r)).det : K) =
      (((cast K M).submatrix r c).updateCol i ((cast K M).col s ∘ r)).det := by
    rw [Int.cast_det]
    apply congrArg Matrix.det
    ext a z
    simp only [map_apply,Matrix.updateCol_apply]
    split <;> rfl
  change (intColumns M c r s j : K) = _
  simp only [intColumns, Int.cast_sub, Int.cast_sum,Int.cast_mul,det,upd,generator,Pi.sub_apply,
    Pi.smul_apply, extend, Fintype.linearCombination_apply, Finset.sum_apply,solution,
    Matrix.cramer_apply,smul_eq_mul,Pi.single_apply,apply_ite (fun z : ℤ => (z:K)),Int.cast_one,Int.cast_zero]
  rfl

theorem cost_mono (hb : 1 ≤ b) {k n : ℕ} (h : k ≤ n) : cost k b ≤ cost n b := by
  unfold cost
  have := Nat.factorial_le h
  gcongr

theorem small_kernel (K : Type) [Field K] (M : Matrix R S ℤ)
    (hb : 1 ≤ b) (h : ∀ i j, ‖M i j‖ ≤ b) :
    ∃ v : S → S → ℤ, (∀ i j, ‖v i j‖ ≤ cost (Fintype.card S) b) ∧
      Submodule.span K (Set.range (fun i j => (v i j : K))) = (cast K M).mulVecLin.ker := by
  let p := RankMinor.select (cast K M)
  refine ⟨intColumns M p.cols p.rows,fun i j =>
    (smallColumns M h hb _ _ _ _).trans (cost_mono hb (cast K M).rank_le_card_width),?_⟩
  simp_rw [castColumns M p]
  exact spans p

theorem small_basis (K : Type) [Field K] (M : Matrix R S ℤ)
    (hb : 1 ≤ b) (h : ∀ i j, ‖M i j‖ ≤ b) :
    ∃ v : Fin (finrank K (cast K M).mulVecLin.ker) → S → ℤ,
      (∀ i j, ‖v i j‖ ≤ cost (Fintype.card S) b) ∧
      LinearIndependent K (fun i j => (v i j : K)) ∧
      Submodule.span K (Set.range (fun i j => (v i j : K))) = (cast K M).mulVecLin.ker := by
  obtain ⟨u,hu,he⟩ := small_kernel K M hb h
  obtain ⟨c,_,hc,sp⟩ := independent (fun i j => (u i j : K)) _ (congrArg (fun A : Submodule K (S → K) => finrank K A) he)
  exact ⟨u ∘ c,fun _ _ => hu _ _,hc,sp.trans he⟩

theorem subpower {scale bits : ℕ → ℝ} (grow : Tendsto scale atTop atTop) (n : ℕ)
    (one : ∀ i, 1 ≤ bits i) (h : Sheet.Subpower scale bits) :
    Sheet.Subpower scale (fun i => cost n (bits i)) := by
  intro ε he
  let a := ε / ((n:ℝ)+1)
  have ha : 0 < a := by unfold a; positivity
  have h1 := (tendsto_rpow_atTop ha).comp grow
  filter_upwards [h a ha,h1.eventually (eventually_ge_atTop ((1+(n:ℝ))*n.factorial)),
    grow.eventually (eventually_gt_atTop 0)] with i hi h2 hk
  change _ ≤ (scale i)^a at h2
  have := one i
  unfold cost
  rw [← mul_assoc]
  calc
    _ ≤ scale i ^ a * (scale i ^ a)^n := by gcongr
    _ = _ := by
      rw [← pow_succ',← Real.rpow_mul_natCast hk.le, Nat.cast_succ,
        show a * ((n:ℝ)+1) = ε from div_mul_cancel₀ _ (by positivity)]

end Periods.Orbit
