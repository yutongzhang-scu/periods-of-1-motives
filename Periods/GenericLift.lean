import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.DualNumber
import Mathlib.FieldTheory.Perfect

/-! # Lifting tangent vectors at a generic point in characteristic zero

If a tuple in a field admits an infinitesimal deformation preserving its
relations, the deformation is induced by a single lift on the ambient
field. The source need not be of finite type. -/
noncomputable section
open Algebra TrivSqZeroExt
namespace Periods.GenericLift

variable {R K : Type} [CommRing R] [Field K] [CharZero K]

/-- The ambient field is formally smooth over any of its subdomains. -/
theorem smooth [IsDomain R] [Algebra R K] (h : Function.Injective (algebraMap R K)) :
    FormallySmooth R K := by
  let F := FractionRing R
  let i : F →+* K := IsFractionRing.lift h
  let : Algebra F K := i.toAlgebra
  have : IsScalarTower R F K :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap h x).symm
  have : CharZero F := ⟨by
    intro m n eq
    change (m : F) = (n : F) at eq
    exact Nat.cast_injective (R := K) (by rw [← map_natCast i m, ← map_natCast i n, eq])⟩
  have : FormallySmooth R F := .of_isLocalization (nonZeroDivisors R)
  have : FormallySmooth F K := by
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis F K
    have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
      hs.isAlgebraic_field
    exact .of_algebraicIndependent_of_isSeparable hs.1
  exact .comp R F K

/-- A first-order perturbation of an embedding of a domain extends over K. -/
theorem extend [IsDomain R] (i : R →+* K) (hi : Function.Injective i)
    (p : R →+* DualNumber K) (hp : ∀ r, (p r).fst = i r) :
    ∃ d : K →+* DualNumber K, (∀ x, (d x).fst = x) ∧ ∀ r, d (i r) = p r := by
  let : Algebra R K := i.toAlgebra
  let : Algebra R (DualNumber K) := p.toAlgebra
  have : FormallySmooth R K := smooth hi
  let π : DualNumber K →ₐ[R] K := {
    (fstHom K K K).toRingHom with
    commutes' := hp }
  have surj : Function.Surjective π := fun x => ⟨inl x,rfl⟩
  have nil : IsNilpotent (RingHom.ker π.toRingHom) := by
    refine ⟨2, ?_⟩
    change (RingHom.ker π.toRingHom : Ideal (DualNumber K)) ^ (2 : ℕ) = ⊥
    refine le_antisymm ?_ bot_le
    exact (show (RingHom.ker π.toRingHom : Ideal (DualNumber K)) ^ (2 : ℕ) ≤
        RingHom.ker π.toRingHom * RingHom.ker π.toRingHom from
      le_of_eq (_root_.pow_two (RingHom.ker π.toRingHom))).trans (Ideal.mul_le.mpr (by
      intro a ha b hb
      change a.fst = 0 at ha
      change b.fst = 0 at hb
      rw [Ideal.mem_bot]
      exact TrivSqZeroExt.ext (by simp [ha]) (by simp [ha,hb])))
  let d := FormallySmooth.liftOfSurjective (AlgHom.id R K) π surj nil
  exact ⟨d.toRingHom, FormallySmooth.liftOfSurjective_apply _ π surj nil, d.commutes⟩

/-- The source may have relations. Factoring both maps through the
coordinate ring removes the injectivity hypothesis. -/
theorem of_relations (i : R →+* K) (p : R →+* DualNumber K)
    (hp : ∀ r, (p r).fst = i r) (hker : RingHom.ker i ≤ RingHom.ker p) :
    ∃ d : K →+* DualNumber K, (∀ x, (d x).fst = x) ∧ ∀ r, d (i r) = p r := by
  let q := Ideal.Quotient.lift (RingHom.ker i) p (fun _ h => hker h)
  have hq (r : R ⧸ RingHom.ker i) : (q r).fst = i.kerLift r := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective r
    exact hp r
  have : (RingHom.ker i).IsPrime := RingHom.ker_isPrime i
  have : IsDomain (R ⧸ RingHom.ker i) := Ideal.Quotient.isDomain _
  obtain ⟨d,h₁,h₂⟩ := extend i.kerLift i.kerLift_injective q hq
  exact ⟨d,h₁,fun r => h₂ (Ideal.Quotient.mk _ r)⟩

end Periods.GenericLift
