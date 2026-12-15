import Periods.HodgeWords
import Mathlib.Algebra.MvPolynomial.Derivation

/-! # The tangent space defined by polynomial equations

At the identity the linearized equations are obtained by evaluating a
right-invariant vector field. Translation extends their vanishing to all
words. This gives an invariant ideal and a derivation of the coordinate
ring without assuming a smoothness statement for the group.
-/
noncomputable section
open MvPolynomial
namespace Periods.MatrixLocus
variable {m : Type} [Fintype m] [DecidableEq m]

def field (V : Sq m) : Derivation ℂ (Pol m) (Pol m) :=
  mkDerivation ℂ fun ij => (constant V * genericMatrix m) ij.1 ij.2

@[simp] theorem field_X (V : Sq m) (a b : m) :
    field V (X (a,b)) = (constant V * genericMatrix m) a b :=
  mkDerivation_X ℂ _ _

theorem field_sum (V W : Sq m) : field (V + W) = field V + field W := by
  apply derivation_ext
  rintro ⟨i,j⟩
  simp only [field_X,Derivation.add_apply,constant,map_add,add_mul,Matrix.add_apply]

theorem field_scale (c : ℂ) (V : Sq m) : field (c • V) = c • field V := by
  apply derivation_ext
  rintro ⟨i,j⟩
  have e : constant (c • V) = c • constant V := by
    apply Matrix.ext
    intro a b
    change C (c * V a b) = c • (C (V a b) : Pol m)
    rw [map_mul, Algebra.smul_def]
    rfl
  simp only [field_X,Derivation.smul_apply,e,smul_mul_assoc,Matrix.smul_apply]

def tangent (I : Ideal (Pol m)) : Submodule ℂ (Sq m) where
  carrier := {V | ∀ f ∈ I, atMatrix 1 (field V f) = 0}
  zero_mem' := by
    have hz : field (0 : Sq m) = 0 := by
      simpa using field_scale 0 (0 : Sq m)
    intro f _
    simp [hz]
  add_mem' := by
    intro v w hv hw f hf
    rw [field_sum,Derivation.add_apply,map_add,hv f hf, hw f hf,add_zero]
  smul_mem' := by
    intro c v hv f hf
    rw [field_scale,Derivation.smul_apply,map_smul,hv f hf,smul_zero]

theorem field_right_X (V A : Sq m) (a b : m) :
    field V (right A (X (a,b))) = right A (field V (X (a,b))) := by
  rw [field_X]
  have et : (right A).toRingHom.mapMatrix (genericMatrix m) = genericMatrix m * constant A := by
    apply Matrix.ext
    intro i j
    change right A (X (i,j)) = _
    simp [right,translate]
  have ec : (right A).toRingHom.mapMatrix (constant V) = constant V := by
    apply Matrix.ext
    intro i j
    exact (right A).commutes (V i j)
  change field V (right A (X (a,b))) =
    ((right A).toRingHom.mapMatrix (constant V * genericMatrix m)) a b
  rw [map_mul,et,ec,← Matrix.mul_assoc]
  have ex : right A (X (a,b)) = (genericMatrix m * constant A) a b := aeval_X _ _
  rw [ex,Matrix.mul_apply,map_sum,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  change field V (X (a,j) * C (A j b)) = _ * C (A j b)
  rw [Derivation.leibniz,derivation_C,smul_zero,zero_add,field_X,smul_eq_mul,mul_comm]

theorem field_right (V A : Sq m) (f : Pol m) :
    field V (right A f) = right A (field V f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [show right A (C a) = C a from (right A).commutes a,derivation_C,map_zero]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    rcases i with ⟨a,b⟩
    rw [map_mul,Derivation.leibniz,Derivation.leibniz,hp,field_right_X]
    simp only [smul_eq_mul,map_add,map_mul]

def Invariant (I : Ideal (Pol m)) (A : Sq m) : Prop :=
  ∀ f ∈ I, right A f ∈ I

theorem translate_tangent {I : Ideal (Pol m)} {V A : Sq m}
    (hv : V ∈ tangent I) (ha : Invariant I A) {f : Pol m} (hf : f ∈ I) :
    atMatrix A (field V f) = 0 := by
  have e := hv (right A f) (ha f hf)
  rwa [field_right, eval_right,one_mul] at e

theorem append {ι : Type} {S : ι → Set (Sq m)} {w v : List ι} {A B : Sq m}
    (ha : A ∈ word S w) (hb : B ∈ word S v) : A * B ∈ word S (w ++ v) := by
  induction w generalizing A with
  | nil =>
    have e : A = 1 := ha
    simpa [e]
  | cons i w ih =>
    obtain ⟨U,hu,T,ht,rfl⟩ := ha
    exact ⟨U,hu,T*B,ih ht,(mul_assoc U T B).symm⟩

end Periods.MatrixLocus

namespace Periods.HodgeWords
open MatrixLocus
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}

theorem relation_mem {f : Pol m} :
    f ∈ equations Y ↔ ∀ v : List ι, ∀ A ∈ word (orbit ∘ Y) v, atMatrix A f = 0 := by
  simp [equations,mem]

theorem invariant {w : List ι} {A : Sq m} (ha : A ∈ word (orbit ∘ Y) w) :
    Invariant (equations Y) A := by
  intro f hf
  apply relation_mem.mpr
  intro v B hb
  rw [eval_right]
  exact relation_mem.mp hf _ _ (MatrixLocus.append hb ha)

theorem stable {V : Sq m} (hv : V ∈ tangent (equations Y)) {f : Pol m} (hf : f ∈ equations Y) :
    field V f ∈ equations Y :=
  relation_mem.mpr fun _ _ ha => translate_tangent hv (invariant ha) hf

end Periods.HodgeWords
