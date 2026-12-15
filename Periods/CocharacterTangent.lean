import Periods.RationalEquations

/-! # From a cocharacter in a matrix group to a tangent vector

Specialize the affine line 1+(1−t)V and differentiate the resulting
univariate polynomial at t=1. This uses only inclusion at nonzero t.
-/
noncomputable section
namespace Periods.HodgeWords
open MatrixLocus
variable {m ι : Type} [Fintype m] [DecidableEq m]

def along (V : Sq m) : Pol m →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval fun p => Polynomial.C ((1 : Sq m) p.1 p.2) +
    (1 - Polynomial.X) * Polynomial.C (V p.1 p.2)

omit [Fintype m] in
theorem along_eval (V : Sq m) (f : Pol m) (t : ℂ) :
    Polynomial.eval t (along V f) = atMatrix (cochar V t) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [along,atMatrix,Polynomial.algebraMap_eq]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp,map_mul]
    simp [along,atMatrix,cochar]

omit [Fintype m] in
theorem along_one (V : Sq m) (f : Pol m) :
    Polynomial.eval 1 (along V f) = atMatrix 1 f := by rw [along_eval, cochar_one]

theorem along_diff (V : Sq m) (f : Pol m) :
    Polynomial.eval 1 (Polynomial.derivative (along V f)) = -atMatrix 1 (field V f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [along,Polynomial.algebraMap_eq,MvPolynomial.derivation_C]
  | add p q hp hq => rw [map_add,map_add,Polynomial.eval_add,hp,hq,map_add,map_add,neg_add]
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    have step : Polynomial.eval 1 (Polynomial.derivative (along V (MvPolynomial.X (a,b)))) =
        - V a b := by simp [along]
    have entry : atMatrix 1 (field V (MvPolynomial.X (a,b))) = V a b := by
      rw [field_X]
      change ((atMatrix 1).toRingHom.mapMatrix (constant V * genericMatrix m)) a b = _
      rw [map_mul,eval_constant,eval_genericMatrix,mul_one]
    rw [map_mul,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_mul,hp,step,along_one,along_one,Derivation.leibniz,smul_eq_mul,
      smul_eq_mul,map_add,map_mul,map_mul,entry]
    ring

theorem tangent_of_orbit (I : Ideal (Pol m)) (V : Sq m) (h : I ≤ vanishing (orbit V)) :
    V ∈ tangent I := by
  intro f hf
  have z : along V f = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro a ha
    change Polynomial.eval a (along V f) = Polynomial.eval a 0
    rw [Polynomial.eval_zero, along_eval]
    exact mem.mp (h hf) _ ⟨a,ha,rfl⟩
  have he := along_diff V f
  rw [z,map_zero,Polynomial.eval_zero] at he
  exact neg_eq_zero.mp he.symm

theorem cocharacter (Y : ι → Sq m) (i : ι) : Y i ∈ Lie Y := by
  apply tangent_of_orbit
  intro f hf
  apply mem.mpr
  intro A hA
  exact relation_mem.mp hf [(i,AlgEquiv.refl)] A ⟨A,hA,1,Set.mem_singleton _,mul_one _⟩

end Periods.HodgeWords
