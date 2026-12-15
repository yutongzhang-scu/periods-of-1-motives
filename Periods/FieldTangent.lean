import Periods.GenericLift
import Mathlib.RingTheory.Derivation.Basic

/-! # Extension of derivations along a generically dominant map -/
noncomputable section
open TrivSqZeroExt
namespace Periods.GenericLift
variable {k R K : Type} [Field k] [CommRing R] [Algebra k R]
    [Field K] [CharZero K] [Algebra k K]

def perturb (i : R →ₐ[k] K) (D : Derivation k R R) : R →+* DualNumber K where
  toFun r := (i r, i (D r))
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' r s := by
    apply TrivSqZeroExt.ext
    · exact map_add i _ _
    · exact (congrArg i (map_add D r s)).trans (map_add i _ _)
  map_mul' r s := by
    apply TrivSqZeroExt.ext
    · exact map_mul i _ _
    · change i (D (r * s)) = i r * i (D s) + i (D r) * i s
      simp [Derivation.leibniz,smul_eq_mul,mul_comm]

theorem derivation (i : R →ₐ[k] K) (D : Derivation k R R)
    (stable : ∀ r, i r = 0 → i (D r) = 0) :
    ∃ d : Derivation k K K, ∀ r, d (i r) = i (D r) := by
  have h : RingHom.ker i ≤ RingHom.ker (perturb i D) := by
    intro r hr
    exact TrivSqZeroExt.ext hr (stable _ hr)
  obtain ⟨d,h₁,h₂⟩ := of_relations i.toRingHom (perturb i D) (fun _ => rfl) h
  have e (r : R) : (d (i r)).snd = i (D r) := congrArg TrivSqZeroExt.snd (h₂ r)
  have mul (x y : K) : (d (x*y)).snd = x * (d y).snd + y * (d x).snd := by
    simp [snd_mul,h₁,smul_eq_mul,mul_comm,add_comm]
  have c (a : k) : (d (algebraMap k K a)).snd = 0 := by
    rw [← i.commutes, e,D.map_algebraMap,map_zero]
  exact ⟨{
    toFun x := (d x).snd
    map_add' := by intros; simp
    map_smul' := by
      intro a x
      simp only [Algebra.smul_def, mul, c, mul_zero, add_zero, RingHom.id_apply]
    map_one_eq_zero' := by simp
    leibniz' := mul
  }, e⟩

end Periods.GenericLift
