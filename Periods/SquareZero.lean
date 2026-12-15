import Periods.CocharacterTangent
import Periods.LastBlock

/-! # Integration of a square-zero direction

Along the line 1+(1−t)V the invariant vector field for V becomes
minus polynomial differentiation. Stability of the ideal therefore
implies vanishing on the entire line in characteristic zero.
-/
noncomputable section
namespace Periods.HodgeWords
open MatrixLocus Polynomial
variable {m ι : Type} [Fintype m] [DecidableEq m] {V : Sq m} {Y : ι → Sq m}

theorem along_derivative (hV : V * V = 0) (f : Pol m) :
    derivative (along V f) = -along V (field V f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [along,Polynomial.algebraMap_eq,MvPolynomial.derivation_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,neg_add]
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    let A : Matrix m m (Polynomial ℂ) := C.mapMatrix V
    have ea : (along V).toRingHom.mapMatrix (constant V) = A :=
      Matrix.ext fun i j => (along V).commutes _
    have ex : (along V).toRingHom.mapMatrix (genericMatrix m) = 1 + (1-X : Polynomial ℂ) • A := by
      apply Matrix.ext
      intro i j
      change along V (MvPolynomial.X (i,j)) = _
      simp only [along,MvPolynomial.aeval_X,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      simp [A, Matrix.one_apply,RingHom.mapMatrix_apply,apply_ite C]
    have ha : A*A = 0 := by unfold A; rw [← map_mul,hV,map_zero]
    have ed : along V (field V (MvPolynomial.X (a,b))) = C (V a b) := by
      rw [field_X]
      change ((along V).toRingHom.mapMatrix (constant V * genericMatrix m)) a b = _
      rw [map_mul,ea,ex,mul_add,mul_one,mul_smul_comm,ha,smul_zero,add_zero]
      rfl
    have ef : derivative (along V (MvPolynomial.X (a,b))) = -C (V a b) := by simp [along]
    rw [map_mul,derivative_mul,hp,ef,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,
      map_mul,map_mul,ed]
    ring

theorem along_vanish (hV : V * V = 0) (hv : V ∈ Lie Y) {f : Pol m} (hf : f ∈ closureIdeal Y) :
    along V f = 0 := by
  suffices aux : ∀ n : ℕ, ∀ g ∈ closureIdeal Y, (along V g).natDegree ≤ n → along V g = 0 from
    aux _ f hf le_rfl
  intro n
  induction n with
  | zero =>
    intro g hg h
    have atOne := along_one V g
    rw [relation_mem.mp hg [] 1 (Set.mem_singleton _)] at atOne
    have e := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
    rw [e,eval_C] at atOne
    rw [e,atOne,map_zero]
  | succ n ih =>
    intro g hg h
    have e := natDegree_derivative_le (along V g)
    rw [along_derivative hV,natDegree_neg] at e
    have de : derivative (along V g) = 0 := by
      rw [along_derivative hV,ih _ (stable hv hg) (by omega),neg_zero]
    have eq := eq_C_of_derivative_eq_zero de
    apply ih _ hg
    rw [eq,natDegree_C]
    exact Nat.zero_le _

theorem integrate (hV : V * V = 0) (hv : V ∈ Lie Y) (c : ℂ) :
    ∀ f ∈ closureIdeal Y, atMatrix (1 + c • V) f = 0 := by
  intro f hf
  have e := along_eval V f (1-c)
  rw [along_vanish hV hv hf,eval_zero,cochar,sub_sub_cancel] at e
  exact e.symm

end Periods.HodgeWords
