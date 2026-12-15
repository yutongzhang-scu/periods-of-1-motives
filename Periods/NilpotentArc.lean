import Periods.MarkedGroup
import Mathlib.Tactic.Module

/-! # Exponentials of strictly lowering endomorphisms

For nilpotence order at most three the exponential is a quadratic
polynomial. Its values lie in a closed group if and only if the initial
velocity lies in its Lie algebra. The converse uses integer powers only.
-/

noncomputable section
namespace Periods.NilpotentArc
variable {A : Type} [Ring A] [Algebra ℂ A]

def arc (v : A) (t : ℂ) := 1 + t • v + (t*t*(2:ℂ)⁻¹) • (v*v)
def logTerm (x : A) := x - (2:ℂ)⁻¹ • (x*x)

omit [Algebra ℂ A] in
theorem cubic {x : A} (h : x*x*x = 0) : x*(x*x) = 0 ∧ x*x*(x*x) = 0 :=
  ⟨by rw [← mul_assoc,h],by rw [← mul_assoc,h,zero_mul]⟩

theorem add {x : A} (h : x*x*x = 0) (s t : ℂ) : arc x (s+t) = arc x s * arc x t := by
  obtain ⟨a,b⟩ := cubic h
  simp only [arc,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,h,a,b,smul_zero]
  module

@[simp] theorem zero (x : A) : arc x 0 = 1 := by simp [arc]

def unit (x : A) (h : x*x*x = 0) (t : ℂ) : Aˣ where
  val := arc x t
  inv := arc x (-t)
  val_inv := by rw [← add h,add_neg_cancel,zero]
  inv_val := by rw [← add h,neg_add_cancel,zero]

theorem nat {x : A} (h : x*x*x = 0) (n : ℕ) : arc x n = arc x 1 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add h,ih,pow_succ]

theorem log_sq {x : A} (h : x*x*x = 0) : logTerm x * logTerm x = x*x := by
  obtain ⟨a,b⟩ := cubic h
  simp only [logTerm,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,h,a,b,smul_zero,sub_zero]

theorem log_cube {x : A} (h : x*x*x = 0) : logTerm x * logTerm x * logTerm x = 0 := by
  rw [log_sq h,logTerm,mul_sub,h,mul_smul_comm,(cubic h).2,smul_zero,sub_zero]

theorem exp_log {x : A} (h : x*x*x = 0) : arc (logTerm x) 1 = 1+x := by
  rw [arc,log_sq h,one_smul,one_mul,one_mul,logTerm]
  abel

open MatrixLocus HodgeWords Polynomial
variable {m ι : Type} [Fintype m] [DecidableEq m] {v : Sq m} {Y : ι → Sq m}

def path (v : Sq m) : Pol m →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun p => C ((1 : Sq m) p.1 p.2) + X * C (v p.1 p.2) +
    X * X * C ((2:ℂ)⁻¹) * C ((v*v) p.1 p.2)

theorem specialize (v : Sq m) (f : Pol m) (t : ℂ) :
    eval t (path v f) = atMatrix (arc v t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [path,atMatrix,Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul]
    simp [path,atMatrix,arc]
    exact Or.inl (mul_comm _ _)

theorem derivative_eq (h : v*v*v = 0) (f : Pol m) :
    derivative (path v f) = path v (field v f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [path,Polynomial.algebraMap_eq,MvPolynomial.derivation_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    let V : Matrix m m (Polynomial ℂ) := C.mapMatrix v
    have ea : (path v).toRingHom.mapMatrix (constant v) = V :=
      Matrix.ext fun i j => (path v).commutes _
    have ex : (path v).toRingHom.mapMatrix (genericMatrix m) =
        1 + (X : Polynomial ℂ) • V + (X * X * C ((2:ℂ)⁻¹) : Polynomial ℂ) • (V*V) := by
      unfold V
      rw [← map_mul]
      apply Matrix.ext
      intro i j
      change path v (MvPolynomial.X (i,j)) = _
      simp [path, Matrix.one_apply,RingHom.mapMatrix_apply,apply_ite C]
      exact congrArg (fun A : Matrix m m (Polynomial ℂ) => A i j) (map_mul C.mapMatrix v v)
    have hv : V*(V*V) = 0 := by
      unfold V
      rw [← map_mul,← map_mul,(cubic h).1,map_zero]
    have ed : path v (field v (MvPolynomial.X (a,b))) =
        C (v a b) + X * C ((v*v) a b) := by
      rw [field_X]
      change ((path v).toRingHom.mapMatrix (constant v * genericMatrix m)) a b = _
      rw [map_mul,ea,ex,mul_add,mul_add,mul_one,mul_smul_comm,mul_smul_comm,hv,smul_zero,add_zero]
      unfold V
      rw [← map_mul]
      rfl
    have ef : derivative (path v (MvPolynomial.X (a,b))) =
        C (v a b) + X * C ((v*v) a b) := by
      have e : (2:Polynomial ℂ)*C ((2:ℂ)⁻¹) = 1 := by
        rw [← map_ofNat C 2,← map_mul,mul_inv_cancel₀ (by norm_num), map_one]
      simp only [path,MvPolynomial.aeval_X,map_add,derivative_mul,derivative_X,derivative_C]
      linear_combination X * C ((v*v) a b) * e
    rw [map_mul,derivative_mul,hp,ef,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,
      map_mul,map_mul,ed]
    ring

theorem integrate (h : v*v*v = 0) (hv : v ∈ Lie Y) (t : ℂ) :
    satisfies Y (arc v t) := by
  suffices aux : ∀ n : ℕ, ∀ g ∈ closureIdeal Y, (path v g).natDegree ≤ n → path v g = 0 by
    intro f hf
    rw [← specialize,aux _ _ hf le_rfl,eval_zero]
  intro n
  induction n with
  | zero =>
    intro f hf hd
    have e := specialize v f 0
    rw [zero,one_satisfies _ _ hf] at e
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hd)
    rw [eq,eval_C] at e
    rw [eq,e,map_zero]
  | succ n ih =>
    intro f hf hd
    have e := natDegree_derivative_le (path v f)
    rw [derivative_eq h] at e
    have eq := eq_C_of_derivative_eq_zero (show derivative (path v f) = 0 by
      rw [derivative_eq h,ih _ (stable hv hf) (by omega)])
    apply ih _ hf
    rw [eq,natDegree_C]
    exact Nat.zero_le _

theorem infinitesimal (h : v*v*v = 0) (h1 : satisfies Y (arc v 1)) : v ∈ Lie Y := by
  intro f hf
  have hs : ∀ n : ℕ, satisfies Y (arc v 1 ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact one_satisfies _
    | succ n ih => rw [pow_succ]; exact mul_satisfies ih h1
  have e : path v f = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ)))
    rintro _ ⟨n,rfl⟩
    change eval (n:ℂ) (path v f) = eval (n:ℂ) 0
    rw [eval_zero,specialize,nat h,hs n _ hf]
  have d := derivative_eq h f
  rw [e,map_zero] at d
  have z := specialize v (field v f) 0
  rwa [← d,eval_zero,zero,eq_comm] at z

theorem logarithm (h : v*v*v = 0) (ha : satisfies Y (1+v)) : logTerm v ∈ Lie Y := by
  apply infinitesimal (log_cube h)
  rwa [exp_log h]

end Periods.NilpotentArc
