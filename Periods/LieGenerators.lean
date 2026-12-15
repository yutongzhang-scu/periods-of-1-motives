import Periods.IntegralDifferential
import Periods.GradedRecovery

/-! # From small orbit rows to simultaneous generators for Lie J and its annihilator

The operations after the orbit estimate are over ordinary integer matrices.
The height costs depend only on the dimension, the fixed degree and
the input bound, independently of the number of arithmetic translates.
-/
noncomputable section
open Module Matrix MvPolynomial
namespace Periods.Orbit
open Packet MatrixLocus Transport
variable {m R ι Γ : Type} [Fintype m] [DecidableEq m] [Fintype R]
  {d : ℕ} {Y : ι → Sq m} {G : Γ → Matrix m m ℚ_[2]} {b : ℝ}

theorem cost_ge (n : ℕ) (hb : 1 ≤ b) : 1 ≤ cost n b := by
  unfold cost
  apply one_le_mul_of_one_le_of_one_le (by simp)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.factorial_pos n) (one_le_pow₀ hb)

def diffCost (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) (b : ℝ) :=
  cost (Fintype.card (Exps m d)) b * jacBound m d

theorem diff_ge (hb : 1 ≤ b) : 1 ≤ diffCost m d b :=
  one_le_mul_of_one_le_of_one_le (cost_ge _ hb) jac_ge

def lieCost (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) (b : ℝ) :=
  cost (Fintype.card (m × m)) (diffCost m d b)

theorem cost_increases (n : ℕ) (h : 0 < n) (hb : 1 ≤ b) : b ≤ cost n b := by
  have pos := zero_le_one.trans hb
  calc
    b = 1 * (1 * b^1) := by simp
    _ ≤ _ := by
      unfold cost
      have e : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      gcongr <;> first | simp | exact h

theorem equation_basis (h : Matching Y G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G)))
    (one : 1 ≤ b) (bound : ∀ i j, ‖M i j‖ ≤ b) :
    ∃ (n : ℕ) (v : Fin n → Exps m d → ℤ),
      (∀ i a, ‖v i a‖ ≤ cost (Fintype.card (Exps m d)) b) ∧
      LinearIndependent ℂ (fun i => integralPoly (v i)) ∧
      Submodule.span ℂ (Set.range (fun i => integralPoly (v i))) = HodgeWords.piece Y d := by
  obtain ⟨v,hv,li,he⟩ := small_basis ℂ M one bound
  refine ⟨_,v,hv,li.map' (poly d) (LinearMap.ker_eq_bot.mpr (fun _ _ => unique _ _)),?_⟩
  have hh := congrArg (Submodule.map (poly d)) he
  rw [Submodule.map_span,← Set.range_comp,equations Y G h M span] at hh
  exact hh

theorem whole_ideal {n : ℕ} (v : Fin n → Exps m d → ℤ)
    (gen : Elimination.byDegree (HodgeWords.closureIdeal Y) d)
    (span : Submodule.span ℂ (Set.range (fun i => integralPoly (v i))) = HodgeWords.piece Y d) :
    HodgeWords.closureIdeal Y = Ideal.span (Set.range (fun i => integralPoly (v i))) := by
  apply le_antisymm
  · conv_lhs => rw [gen]
    apply Ideal.span_le.mpr
    intro f hf
    have a : f ∈ HodgeWords.piece Y d := ⟨hf.1,(mem_restrictTotalDegree _ _ _).mpr hf.2⟩
    rw [← span] at a
    exact (Submodule.span_le.mpr (show Set.range (fun i => integralPoly (v i)) ⊆
      (Ideal.span (Set.range (fun i => integralPoly (v i)))).restrictScalars ℂ from
        fun _ h => Ideal.subset_span h)) a
  · apply Ideal.span_le.mpr
    intro f hf
    exact (show f ∈ HodgeWords.piece Y d by rw [← span];exact Submodule.subset_span hf).1

local notation "E" => End ℂ (m → ℂ)

def fromEntries : (m × m → ℂ) ≃ₗ[ℂ] E :=
  (show (m × m → ℂ) ≃ₗ[ℂ] Sq m from
    { toFun := fun f => Matrix.of fun i j => f (i,j)
      invFun := vector
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).trans LinearMap.toMatrix'.symm

def functional (u : m × m → ℤ) : Dual ℂ E where
  toFun X := (fun p => (u p : ℂ)) ⬝ᵥ vector (LinearMap.toMatrix' X)
  map_add' A B := by rw [map_add]; exact dotProduct_add _ _ _
  map_smul' t A := by
    rw [map_smul]
    change (fun p => (u p : ℂ)) ⬝ᵥ (t • vector (LinearMap.toMatrix' A)) = _
    rw [dotProduct_smul]
    rfl

theorem functional_single (u : m × m → ℤ) (i j : m) :
    functional u (LinearMap.toMatrix'.symm (Matrix.single i j 1)) = u (i,j) := by
  change _ ⬝ᵥ vector (LinearMap.toMatrix' (LinearMap.toMatrix'.symm (Matrix.single i j 1))) = _
  rw [LinearEquiv.apply_symm_apply]
  simp [dotProduct,Fintype.sum_prod_type,vector,Matrix.single_apply,ite_and]

theorem dual_eq {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Submodule ℂ V) {α : Type} (v : α → Dual ℂ V)
    (h : ∀ a, a ∈ A ↔ ∀ i, v i a = 0) :
    Submodule.span ℂ (Set.range v) = A.dualAnnihilator := by
  let B := Submodule.span ℂ (Set.range v)
  have e : B.dualCoannihilator = A := by
    ext a
    rw [Submodule.mem_dualCoannihilator,h]
    constructor
    · intro z i
      exact z _ (Submodule.subset_span (Set.mem_range_self i))
    intro hh l hl
    induction hl using Submodule.span_induction with
    | mem l hl => obtain ⟨i,rfl⟩ := hl; exact hh i
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul c f _ hf => simp [hf]
  rw [← e,Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem basis_inside {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A : Submodule ℂ V) {α : Type} [Fintype α] (v : α → V)
    (sp : Submodule.span ℂ (Set.range v) = A) :
    ∃ (B : Basis (Fin (finrank ℂ A)) ℂ A) (f : Fin (finrank ℂ A) → α),
      ∀ i, (B i : V) = v (f i) := by
  obtain ⟨c,_,hc,hc'⟩ := independent v (finrank ℂ A) (by rw [sp])
  have e := hc'.trans sp
  exact ⟨(Basis.span hc).map (LinearEquiv.ofEq _ _ e),c,fun i => Basis.coe_span_apply hc i⟩

structure LieFrame (m : Type) [Fintype m] [DecidableEq m]
    (A : Submodule ℂ (End ℂ (m → ℂ))) (b c : ℝ) where
  gens : (m × m) → (m × m) → ℤ
  span : Submodule.span ℂ (Set.range (fun i => fromEntries (fun p => (gens i p : ℂ)))) = A
  small : ∀ i j, ‖gens i j‖ ≤ b
  basis : Basis (Fin (finrank ℂ A.dualAnnihilator)) ℂ A.dualAnnihilator
  tests : Fin (finrank ℂ A.dualAnnihilator) → (m × m) → ℤ
  smallDual : ∀ i j, ‖tests i j‖ ≤ c
  coord : ∀ i j k, (basis i : Dual ℂ (End ℂ (m → ℂ)))
    (LinearMap.toMatrix'.symm (Matrix.single j k 1)) = tests i (j,k)

variable {J : Subgroup (End ℂ (m → ℂ))ˣ}

theorem lie_frame (mark : IsMarked J Y) (gen : Elimination.byDegree (HodgeWords.closureIdeal Y) d)
    (h : Matching Y G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G)))
    (one : 1 ≤ b) (bound : ∀ i j, ‖M i j‖ ≤ b) :
    Nonempty (LieFrame m (Weights.lie J) (lieCost m d b) (diffCost m d b)) := by
  obtain ⟨n,v,hv,_,he⟩ := equation_basis h M span one bound
  let T : Matrix (Fin n) (m × m) ℤ := Matrix.of (fun i => matrixForm (v i))
  have ht : ∀ i j, ‖T i j‖ ≤ diffCost m d b := fun i => form_bound _ (cost_ge _ one) (hv i)
  have cut (a : E) : a ∈ Weights.lie J ↔ ∀ i, functional (T i) a = 0 := by
    change LinearMap.toMatrix' a ∈ tangent (groupRelations J) ↔ _
    rw [mark.relations,tangent_iff (HodgeWords.one_satisfies _) _ (whole_ideal v gen he)]
    apply forall_congr'
    intro i
    rw [← form_apply]
    rfl
  obtain ⟨B,c,hB⟩ := basis_inside _ _ (dual_eq _ _ cut)
  obtain ⟨u,hu,sp⟩ := small_kernel ℂ T (diff_ge one) ht
  refine ⟨⟨u,?_,hu,B,fun i => T (c i),fun i => ht _,?_⟩⟩
  · change Submodule.span ℂ (Set.range (fromEntries.toLinearMap ∘ (fun i j => (u i j : ℂ)))) = _
    rw [Set.range_comp,← Submodule.map_span,sp]
    ext a
    rw [cut]
    constructor
    · rintro ⟨x,hx,rfl⟩ i
      change (fun p => (T i p : ℂ)) ⬝ᵥ vector (LinearMap.toMatrix' (fromEntries x)) = _
      have e : vector (LinearMap.toMatrix' (fromEntries x)) = x := fromEntries.symm_apply_apply _
      rw [e]
      exact congrFun (LinearMap.mem_ker.mp hx) i
    · intro hh
      exact ⟨fromEntries.symm a,LinearMap.mem_ker.mpr (funext hh),fromEntries.apply_symm_apply _⟩
  · intro i j k
    rw [hB]
    exact functional_single _ _ _

end Periods.Orbit
