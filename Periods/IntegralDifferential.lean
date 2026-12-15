import Periods.RationalOrbit
import Periods.TangentIdentities

/-! # Integral differentials of the monomial basis at the identity

The map from coefficients to the Jacobian is an integer matrix
independent of the arithmetic group. We construct it by evaluating the
polynomial vector fields on the matrix units. -/
noncomputable section
open Module MvPolynomial
namespace Periods.Orbit
open MatrixLocus
variable {m : Type} [Fintype m] [DecidableEq m] {d : ℕ}

def differential (f : Pol m) : Dual ℂ (Sq m) where
  toFun V := atMatrix 1 (field V f)
  map_add' A B := by rw [field_sum,Derivation.add_apply,map_add]
  map_smul' c A := by rw [field_scale,Derivation.smul_apply,map_smul];rfl

theorem entry (a b : m) (V : Sq m) :
    differential (X (a,b)) V = V a b := by
  change atMatrix 1 (field V (X (a,b))) = _
  rw [field_X]
  change ((atMatrix 1).toRingHom.mapMatrix (constant V * genericMatrix m)) a b = _
  rw [map_mul,eval_constant,eval_genericMatrix,mul_one]

theorem integer (f : MvPolynomial (m × m) ℤ) (a b : m) :
    let p := MvPolynomial.map (Int.castRingHom ℂ) f
    (∃ i : ℤ, (i:ℂ) = atMatrix 1 p) ∧
    (∃ j : ℤ, (j:ℂ) = differential p (Matrix.single a b 1)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨⟨c,?_⟩,⟨0,?_⟩⟩
    · simp [atMatrix]
    · simp [differential]
  | add f g hf hg =>
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hf
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hg
    refine ⟨⟨i+u,?_⟩,⟨j+v,?_⟩⟩
    · rw [Int.cast_add,hi,hu,map_add,map_add]
    · rw [Int.cast_add,hj,hv,map_add]
      simp [differential]
  | mul_X f p hf =>
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := hf
    rcases p with ⟨r,s⟩
    have u : ∃ c : ℤ, (c:ℂ) = atMatrix 1 (X (r,s)) :=
      ⟨if r = s then 1 else 0,by simp [atMatrix,Matrix.one_apply]⟩
    have v : ∃ c : ℤ, (c:ℂ) = differential (X (r,s)) (Matrix.single a b 1) :=
      ⟨if a = r ∧ b = s then 1 else 0, by rw [entry];simp [Matrix.single_apply]⟩
    obtain ⟨x,hx⟩ := u
    obtain ⟨y,hy⟩ := v
    refine ⟨⟨i*x,?_⟩,⟨i*y+x*j,?_⟩⟩
    · rw [Int.cast_mul,hi,hx,map_mul,map_X,map_mul]
    · rw [Int.cast_add,Int.cast_mul,Int.cast_mul,hi,hy,hx,hj,map_mul,map_X]
      simp only [differential,LinearMap.coe_mk,AddHom.coe_mk,Derivation.leibniz,
        smul_eq_mul,map_add,map_mul]

def jac (t : Exps m d) (p : m × m) : ℤ :=
  (integer (monomial t.val 1) p.1 p.2).2.choose

theorem jac_spec (t : Exps m d) (p : m × m) :
    (jac t p : ℂ) = differential (monomial t.val 1) (Matrix.single p.1 p.2 1) := by
  have h : (jac t p : ℂ) = differential (MvPolynomial.map (Int.castRingHom ℂ) (monomial t.val 1)) (Matrix.single p.1 p.2 1) := (integer (monomial t.val 1) p.1 p.2).2.choose_spec
  rwa [map_monomial,map_one] at h

def jacBound (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) : ℝ :=
  1 + ∑ t : Exps m d, ∑ p, ‖jac t p‖

theorem jac_ge : 1 ≤ jacBound m d := le_add_of_nonneg_right (by positivity)

def matrixForm (v : Exps m d → ℤ) (p : m × m) := ∑ t, v t * jac t p

theorem form_bound {b : ℝ} (v : Exps m d → ℤ) (hb : 1 ≤ b)
    (h : ∀ t, ‖v t‖ ≤ b) (p : m × m) :
    ‖matrixForm v p‖ ≤ b * jacBound m d := by
  unfold matrixForm jacBound
  rw [mul_add,Finset.mul_sum]
  apply le_add_of_nonneg_of_le (by positivity)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro t _
  exact (norm_mul_le _ _).trans (mul_le_mul (h t)
    (Finset.single_le_sum (f := fun q => ‖jac t q‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p))
    (norm_nonneg _) (by linarith))

def integralPoly (v : Exps m d → ℤ) := poly d (fun i => (v i : ℂ))

theorem form_entry (v : Exps m d → ℤ) (p : m × m) :
    (matrixForm v p : ℂ) = differential (integralPoly v) (Matrix.single p.1 p.2 1) := by
  unfold matrixForm integralPoly
  change _ = atMatrix 1 (field (Matrix.single p.1 p.2 1) (∑ i, monomial i.val (v i : ℂ)))
  simp only [Int.cast_sum,Int.cast_mul,jac_spec,differential,LinearMap.coe_mk,AddHom.coe_mk,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have e : monomial i.val (v i : ℂ) = (v i : ℂ) • (monomial i.val 1 : Pol m) := by
    rw [← map_smul,smul_eq_mul,mul_one]
  have s := (field (Matrix.single p.1 p.2 1)).toLinearMap.map_smul (v i : ℂ) (monomial i.val 1)
  rw [e]
  have h := congrArg (atMatrix (1 : Sq m)) s
  conv_rhs at h => rw [map_smul,smul_eq_mul]
  exact h.symm

def vector (A : Sq m) (p : m × m) := A p.1 p.2

theorem form_apply (v : Exps m d → ℤ) (A : Sq m) :
    (fun p => (matrixForm v p : ℂ)) ⬝ᵥ vector A = differential (integralPoly v) A := by
  rw [← MatrixLocus.expand, dotProduct,Fintype.sum_prod_type]
  simp only [form_entry,vector]

theorem tangent_iff {I : Ideal (Pol m)} (unit : ∀ f ∈ I, atMatrix 1 f = 0)
    {α : Type} (f : α → Pol m) (gen : I = Ideal.span (Set.range f)) (A : Sq m) :
    A ∈ tangent I ↔ ∀ i, differential (f i) A = 0 := by
  constructor
  · intro h i
    exact h _ (by rw [gen]; exact Ideal.subset_span (Set.mem_range_self i))
  intro h p hp
  rw [gen] at hp
  have e : atMatrix 1 p = 0 ∧ atMatrix 1 (field A p) = 0 := by
    induction hp using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact ⟨unit _ (by rw [gen]; exact Ideal.subset_span (Set.mem_range_self i)),h i⟩
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1,hx.2,hy.1,hy.2]
    | smul c x _ hx => simp [smul_eq_mul,Derivation.leibniz,hx.1,hx.2]
  exact e.2

end Periods.Orbit
