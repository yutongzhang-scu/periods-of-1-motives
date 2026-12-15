import Periods.ArrayHeight

/-! # A single local profile for a finite family of coordinates

The finite and infinite parts are bounded simultaneously. The costs
only use the number of functions, their common degree bounds and
their logarithmic heights. -/
noncomputable section
open Real NumberField
namespace Periods.Heights.Profile
variable {F : Type} [Field F] [NumberField F] {I J : Type}
  [Fintype I] [Fintype J] {H : ℝ}

def joint (x : I → F) : Profile F where
  arch v := ∑ i, (coordinate (x i)).arch v
  fin v := ∑ i, (coordinate (x i)).fin v
  arch_nn _ := Finset.sum_nonneg fun _ _ => arch_nn _ _
  fin_nn _ := Finset.sum_nonneg fun _ _ => fin_nn _ _

theorem joint_fits (x : I → F) (h : ∀ i, height (x i) ≤ H) :
    (joint x).Fits (Fintype.card I * H) := by
  intro S
  have bounds := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    ((coordinate_fits (x i)).mono (h i)) S)
  unfold joint
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_comm (s := S),← Finset.sum_add_distrib]
  apply bounds.trans_eq
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_left_comm]

theorem joint_controls (x : I → F) (i : I) : (joint x).Controls (x i) := by
  constructor
  · intro v
    exact ((coordinate_controls (x i)).1 v).trans (exp_le_exp.mpr
      (Finset.single_le_sum (f := fun j => (coordinate (x j)).arch v)
        (fun _ _ => arch_nn _ _) (Finset.mem_univ i)))
  · intro v
    exact ((coordinate_controls (x i)).2 v).trans (exp_le_exp.mpr
      (Finset.single_le_sum (f := fun j => (coordinate (x j)).fin v)
        (fun _ _ => fin_nn _ _) (Finset.mem_univ i)))

def matrix (A : Matrix I J F) := joint (fun s : I × J => A s.1 s.2)

theorem matrix_fits (A : Matrix I J F) :
    (matrix A).Fits ((Fintype.card (I × J) : ℝ) * matHeight A) :=
  joint_fits _ (fun i => entry_le A i.1 i.2)

theorem matrix_controls (A : Matrix I J F) (i j) : (matrix A).Controls (A i j) :=
  joint_controls (fun s : I × J => A s.1 s.2) (i,j)

/-- Normalized monomials from an affine chart on a projective
variety contribute absolute value at most one. -/
theorem monomial_bound {K : Type} [NormedField K] (x : I → K)
    (small : ∀ i, ‖x i‖ ≤ 1) (n : I → ℕ) : ‖∏ i, x i ^ n i‖ ≤ 1 := by
  classical
  suffices ∀ s : Finset I, ‖∏ i ∈ s, x i ^ n i‖ ≤ 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,norm_mul,norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (small i)) ih
      (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem terms_arch {V : Type} [NormedAddCommGroup V] (v : I → V)
    {a : ℝ} (h : ∀ i, ‖v i‖ ≤ a) : ‖∑ i, v i‖ ≤ (Fintype.card I : ℝ) * a := by
  apply (norm_sum_le _ _).trans
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => ‖v i‖) a (fun i _ => h i)

theorem terms_fin {V : Type} [NormedAddCommGroup V] (v : I → V)
    (ultra : ∀ x y : V, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ‖v i‖ ≤ a) : ‖∑ i, v i‖ ≤ a := by
  classical
  suffices ∀ s : Finset I, ‖∑ i ∈ s, v i‖ ≤ a from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (ultra _ _).trans (max_le (h i) ih)

end Periods.Heights.Profile
