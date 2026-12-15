import Mathlib.RingTheory.LocalRing.Module
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Integral translates and finite-depth markings

The basis is extracted from actual translates over the local ring;
an arbitrary rational or dyadic vector space basis would not suffice.
The congruence is descended first to a saturated submodule and then
to its quotient. The marking estimate uses all square matrices.
-/
noncomputable section
open Module
namespace Periods.Orbit

variable {R M N Γ : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

theorem translates [IsLocalRing R] [Module.FinitePresentation R M] [Module.Flat R M]
    (v : Γ → M) (spans : Submodule.span R (Set.range v) = ⊤) :
    ∃ (a : Fin (finrank R M) → Γ) (b : Basis (Fin (finrank R M)) R M),
      ∀ i, b i = v (a i) := by
  classical
  obtain ⟨κ,a,b,hb⟩ := Module.exists_basis_of_span_of_flat v spans
  have := Module.Finite.finite_basis b
  let _ : Fintype κ := Fintype.ofFinite κ
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis b).symm
  exact ⟨a ∘ e.symm,b.reindex e,fun i => (b.reindex_apply e i).trans (hb _)⟩

theorem from_span (v : Γ → M) :
    Submodule.span R (Set.range (fun g => (⟨v g,Submodule.subset_span (Set.mem_range_self g)⟩ :
      Submodule.span R (Set.range v)))) = ⊤ := by
  let S := Submodule.span R (Set.range v)
  let u := fun g => (⟨v g,Submodule.subset_span (Set.mem_range_self g)⟩ : S)
  apply top_unique
  intro x _
  have h : (Submodule.span R (Set.range u)).map S.subtype = S := by
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have t : x.val ∈ (Submodule.span R (Set.range u)).map S.subtype := h.symm ▸ x.property
  obtain ⟨y,hy,eq⟩ := t
  exact (show y = x from Subtype.ext eq) ▸ hy

theorem dyadic_basis {q : ℕ} (v : Γ → (Fin q → ℤ_[2]))
    (rank : finrank ℤ_[2] (Submodule.span ℤ_[2] (Set.range v)) = q) :
    ∃ (a : Fin q → Γ) (b : Basis (Fin q) ℤ_[2] (Submodule.span ℤ_[2] (Set.range v))),
      ∀ i, (b i).val = v (a i) := by
  classical
  have := Module.finitePresentation_of_finite ℤ_[2] ↥(Submodule.span ℤ_[2] (Set.range v))
  obtain ⟨a,b,hb⟩ := translates _ (from_span (R := ℤ_[2]) v)
  let e := finCongr rank
  exact ⟨a ∘ e.symm,b.reindex e,fun i => congrArg Subtype.val ((b.reindex_apply e i).trans (hb _))⟩

def Congruent (r : R) (x y : M) := ∃ z : M, x-y = r • z

theorem Congruent.map {r : R} {x y : M} (h : Congruent r x y) (f : M →ₗ[R] N) :
    Congruent r (f x) (f y) := by
  obtain ⟨z,hz⟩ := h
  exact ⟨f z,by rw [← map_sub,hz,map_smul]⟩

def Saturated (P : Submodule R M) :=
  ∀ r : R, r ≠ 0 → ∀ z : M, r • z ∈ P → z ∈ P

theorem Congruent.subquotient {P : Submodule R M} (sat : Saturated P) {r : R}
    (hr : r ≠ 0) {x y : P} (h : Congruent r x.val y.val) (Q : Submodule R P) :
    Congruent r (Q.mkQ x) (Q.mkQ y) := by
  obtain ⟨z,hz⟩ := h
  have hm := sat r hr z (hz ▸ P.sub_mem x.property y.property)
  exact Congruent.map (show Congruent r x y from ⟨⟨z,hm⟩,Subtype.ext hz⟩) Q.mkQ

theorem receiving {r : R} (g h : M ≃ₗ[R] M) (e : M →ₗ[R] R)
    (digits : ∀ x, Congruent r (g x) (h x)) (x : M) :
    Congruent r ((e.comp g.toLinearMap) (h.symm x)) (e x) := by
  simpa using (digits (h.symm x)).map e

theorem depth_card (m n : ℕ) (g : Γ → Matrix (Fin m) (Fin m) (ZMod (2^n))) :
    Nat.card (Set.range g) ≤ 2^(n*m^2) := by
  classical
  have h := Nat.card_le_card_of_injective (Subtype.val : Set.range g →
    Matrix (Fin m) (Fin m) (ZMod (2^n))) Subtype.val_injective
  refine h.trans ?_
  change Nat.card (Fin m → Fin m → ZMod (2^n)) ≤ _
  simp [Nat.card_eq_fintype_card,ZMod.card,← pow_mul,sq,mul_assoc]

open Real
theorem depth_bound {ε K : ℝ} (m : ℕ) (he : 0 ≤ ε) (hk : 1 ≤ K) :
    (2:ℝ) ^ (⌊ε * logb 2 K⌋₊ * m^2) ≤ K ^ (ε * (m:ℝ)^2) := by
  have h : 0 ≤ ε * logb 2 K := mul_nonneg he (logb_nonneg (by norm_num) hk)
  have k : 0 < K := by linarith
  rw [← Real.rpow_natCast (2:ℝ), Nat.cast_mul,Nat.cast_pow]
  calc
    _ ≤ (2:ℝ) ^ ((ε * logb 2 K) * (m:ℝ)^2) := by
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      exact mul_le_mul_of_nonneg_right (Nat.floor_le h) (sq_nonneg _)
    _ = _ := by
      rw [show ε * logb 2 K * (m:ℝ)^2 = logb 2 K * (ε * (m:ℝ)^2) by ring,
        Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) k]

end Periods.Orbit
