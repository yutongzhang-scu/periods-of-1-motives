import Periods.WeightSplitting
import Mathlib.Data.Matrix.Basis

/-! # Brackets, conjugation, and filtration constraints on matrix tangents

These arguments only use the equations of the marked group and
differentiation of polynomials at the identity.
-/

noncomputable section
open Module MvPolynomial
namespace Periods.MatrixLocus
variable {m : Type} [Fintype m] [DecidableEq m]

theorem field_constant_mul (A V : Sq m) (a b : m) :
    field V ((constant A * genericMatrix m) a b) =
      (constant (A*V) * genericMatrix m) a b := by
  have h : constant (A*V) = constant A * constant V := map_mul _ _ _
  rw [h,mul_assoc,Matrix.mul_apply,Matrix.mul_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change field V (C (A a i) * X (i,b)) = C (A a i) * _
  rw [Derivation.leibniz,derivation_C,smul_zero,add_zero,field_X,smul_eq_mul]

theorem bracket (A B : Sq m) (f : Pol m) :
    field (A*B-B*A) f = field B (field A f) - field A (field B f) := by
  have ex (a b : m) : field (A*B-B*A) (X (a,b)) =
      field B (field A (X (a,b))) - field A (field B (X (a,b))) := by
    rw [field_X,field_X,field_X,field_constant_mul,field_constant_mul,
      constant,map_sub,sub_mul,Matrix.sub_apply]
    rfl
  induction f using MvPolynomial.induction_on with
  | C c => simp [derivation_C]
  | add p q hp hq => rw [map_add,hp,hq,map_add,map_add,map_add,map_add]; abel
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    simp only [Derivation.leibniz,smul_eq_mul,map_add,hp,ex]
    ring

theorem field_left {A B : Sq m} (h : B*A = 1) (V : Sq m) (f : Pol m) :
    field V (left A f) = left A (field (A*V*B) f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [show left A (C c) = C c from (left A).commutes c,derivation_C,derivation_C,map_zero]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    have ex : field V (left A (X (a,b))) = left A (field (A*V*B) (X (a,b))) := by
      have et : (left A).toRingHom.mapMatrix (genericMatrix m) = constant A * genericMatrix m := by
        apply Matrix.ext
        intro i j
        exact aeval_X _ _
      have ec : (left A).toRingHom.mapMatrix (constant (A*V*B)) = constant (A*V*B) := by
        apply Matrix.ext
        intro i j
        exact (left A).commutes _
      have e : left A (X (a,b)) = (constant A * genericMatrix m) a b := aeval_X _ _
      rw [e,field_constant_mul,field_X]
      change _ = ((left A).toRingHom.mapMatrix (constant (A*V*B) * genericMatrix m)) a b
      have hc : constant (A*V*B)*constant A = constant (A*V) := by
        unfold constant
        rw [← map_mul,mul_assoc (A*V),h,mul_one]
      rw [map_mul,ec,et,← mul_assoc,hc]
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,ex,hp]
    simp only [smul_eq_mul,map_add,map_mul]

theorem conjugation {A B : Sq m} (h : B*A = 1) (k : A*B = 1) (V : Sq m) (f : Pol m) :
    atMatrix 1 (field V (right B (left A f))) = atMatrix 1 (field (A*V*B) f) := by
  rw [field_right,field_left h,eval_right,one_mul,eval_left,k]

def linearEquation (L : Dual ℂ (Sq m)) : Pol m :=
  ∑ i, ∑ j, C (L (Matrix.single i j 1)) * X (i,j)

theorem expand (L : Dual ℂ (Sq m)) (A : Sq m) :
    (∑ i, ∑ j, L (Matrix.single i j 1) * A i j) = L A := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single A,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,← smul_eq_mul,← map_smul,Matrix.smul_single,smul_eq_mul,mul_one]

theorem eval_linear (L : Dual ℂ (Sq m)) (A : Sq m) :
    atMatrix A (linearEquation L) = L A := by
  unfold linearEquation
  simp only [map_sum,map_mul]
  simpa [atMatrix] using expand L A

theorem diff_linear (L : Dual ℂ (Sq m)) (V : Sq m) :
    atMatrix 1 (field V (linearEquation L)) = L V := by
  have e (i j : m) : atMatrix 1 (field V (X (i,j))) = V i j := by
    rw [field_X]
    change ((atMatrix 1).toRingHom.mapMatrix (constant V * genericMatrix m)) i j = _
    rw [map_mul,eval_constant,eval_genericMatrix,mul_one]
  unfold linearEquation
  rw [← expand L V,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz,derivation_C,smul_zero,add_zero,smul_eq_mul,map_mul,e]
  rw [show atMatrix (1 : Sq m) (C (L (Matrix.single i j 1))) = L (Matrix.single i j 1) from
    (atMatrix 1).commutes _]

theorem linear_tangent {S : Set (Sq m)} {V : Sq m} (h : V ∈ tangent (vanishing S))
    (L : Dual ℂ (Sq m)) (e : ∀ A ∈ S, L A = 0) : L V = 0 := by
  rw [← diff_linear]
  exact h _ (mem.mpr (fun a ha => (eval_linear L a).trans (e a ha)))

end Periods.MatrixLocus

namespace Periods.Packet.Weights
open Transport MatrixLocus
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}
  {J : Subgroup (End ℂ (m → ℂ))ˣ}
local notation "V" => (m → ℂ)
local notation "E" => End ℂ (m → ℂ)

theorem lie_bracket (mark : IsMarked J Y) (A : E) (ha : A ∈ lie J) (B : E) (hb : B ∈ lie J) :
    A*B-B*A ∈ lie J := by
  simp only [lie,Submodule.mem_comap,LinearEquiv.coe_coe,mark.relations] at ha hb ⊢
  rw [map_sub,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul]
  intro f hf
  rw [bracket,map_sub,hb _ (HodgeWords.stable ha hf),ha _ (HodgeWords.stable hb hf),sub_self]

theorem lie_conjugate (j : Eˣ) (hj : j ∈ J) (A : E) (ha : A ∈ lie J) :
    (↑j⁻¹ : E) * A * j.val ∈ lie J := by
  let B := LinearMap.toMatrix' j.val
  let C := LinearMap.toMatrix' (↑j⁻¹ : E)
  have e : B*C = 1 := by unfold B C; rw [← LinearMap.toMatrix'_mul,Units.mul_inv,LinearMap.toMatrix'_one]
  have k : C*B = 1 := by unfold B C; rw [← LinearMap.toMatrix'_mul,Units.inv_mul,LinearMap.toMatrix'_one]
  simp only [lie,Submodule.mem_comap,LinearEquiv.coe_coe] at ha ⊢
  rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul]
  intro f hf
  rw [← conjugation e k]
  apply ha
  apply mem.mpr
  rintro _ ⟨g,hg,rfl⟩
  rw [eval_right,eval_left,← mul_assoc]
  apply mem.mp hf
  exact ⟨j⁻¹*g*j,J.mul_mem (J.mul_mem (J.inv_mem hj) hg) hj,
    by simp only [Units.val_mul,LinearMap.toMatrix'_mul];rfl⟩

theorem lie_stable (W : Submodule ℂ V) (s : ∀ j ∈ J, ∀ v ∈ W, j.val v ∈ W)
    (A : E) (ha : A ∈ lie J) (v : V) (hv : v ∈ W) : A v ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro l hl
  let ev : E →ₗ[ℂ] V := ⟨⟨fun a => a v,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  let L := l.comp (ev.comp LinearMap.toMatrix'.symm.toLinearMap)
  have h : L (LinearMap.toMatrix' A) = 0 := by
    apply linear_tangent (show LinearMap.toMatrix' A ∈ tangent (groupRelations J) from ha)
    rintro _ ⟨g,hg,rfl⟩
    change l (LinearMap.toMatrix'.symm (LinearMap.toMatrix' g.val) v) = 0
    rw [LinearEquiv.symm_apply_apply]
    rw [Submodule.mem_dualAnnihilator] at hl
    exact hl _ (s _ hg _ hv)
  change l (LinearMap.toMatrix'.symm (LinearMap.toMatrix' A) v) = 0 at h
  rwa [LinearEquiv.symm_apply_apply] at h

end Periods.Packet.Weights
