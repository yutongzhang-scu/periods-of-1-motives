import Periods.BaireMatrices
import Periods.GenericTuple

/-! # Embeddings on the generic fibers of a countable affine model

The regular functions on a model over the algebraic numbers form a
countable domain. The model may be shrunk to include the coefficients of
both de Rham maps. At points that kill no nonzero function, an embedding
of the domain extends first to its fraction field and then to the
algebraic field of definition. Only fiberwise comparisons are used.
-/
noncomputable section
open Filter Topology Matrix
namespace Periods.Realization.Branch
variable {A B : Type} [CommRing A] [IsDomain A] {F : Ground}

omit [IsDomain A] in
/-- The extension of an injective specialization of the affine model.
The auxiliary fraction field is explicitly included to keep the usual
inclusion of the ground field in the complex numbers fixed. -/
theorem extend {K : Type} [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra K F] [Algebra A F] [IsScalarTower A K F] [Algebra.IsAlgebraic K F]
    (s : A →+* ℂ) (hs : Function.Injective s) :
    ∃ e : F →+* ℂ, ∀ a, e (algebraMap A F a) = s a := by
  let f : K →+* ℂ := IsFractionRing.lift hs
  let : Algebra K ℂ := f.toAlgebra
  let e : F →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨e.toRingHom,fun a => ?_⟩
  change e (algebraMap A F a) = s a
  rw [IsScalarTower.algebraMap_apply A K F,e.commutes]
  exact IsFractionRing.lift_algebraMap hs a

variable [NormedAddCommGroup B] [NormedSpace ℂ B] {x : B} {U : Set B}

/-- Parameter ring on one branch of a smooth affine model.
The identity for evaluation at the marked point fixes the embedding. -/
structure Model (F : Ground) (A : Type) [CommRing A] [IsDomain A] [Algebra A F]
    (x : B) (U : Set B) where
  op : IsOpen U
  connected : IsPreconnected U
  mem : x ∈ U
  atPoint : B → A →+* ℂ
  base : ∀ a, atPoint x a = (algebraMap A F a : ℂ)
  analytic : ∀ a, AnalyticOnNhd ℂ (fun z => atPoint z a) U

namespace Model
variable [Algebra A F] (p : Model F A x U)

def exceptions (i : {a : A // a ≠ 0}) (z : B) : ℂ := p.atPoint z i.val

theorem generic {z : B} (hz : Outside U p.exceptions z) :
    Function.Injective (p.atPoint z) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  exact hz.2 ⟨a,hn⟩ ha

theorem center (inj : Function.Injective (algebraMap A F)) (a : {a : A // a ≠ 0}) :
    p.exceptions a x ≠ 0 := by
  unfold exceptions
  rw [p.base]
  exact (map_ne_zero_iff (algebraMap F ℂ) (algebraMap F ℂ).injective).mpr
    ((map_ne_zero_iff _ inj).mpr a.property)

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
  [Countable A] [BaireSpace B]
  {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K F]
  [IsScalarTower A K F] [Algebra.IsAlgebraic K F]

def specialize (t : Matrix m n A) (z : B) := t.map (p.atPoint z)

omit [Fintype m] [DecidableEq m] [Fintype n] [Countable A] [BaireSpace B] in
theorem hol (t : Matrix m n A) : Hol U (p.specialize t) :=
  fun i j => p.analytic (t i j)

omit [Fintype m] [DecidableEq m] [Fintype n] [Countable A] [BaireSpace B] in
theorem at_base (t : Matrix m n A) :
    p.specialize t x = deRham (t.map (algebraMap A F)) :=
  Matrix.ext fun i j => p.base (t i j)

include K in
theorem square [DecidableEq n] (P : B → Sq m) (Q : B → Sq n)
    (hp : Hol U P) (hq : Hol U Q) (unit : IsUnit (P x).det)
    (b : Matrix m n ℚ) (t : Matrix m n A)
    (base : P x * betti b = deRham (t.map (algebraMap A F)) * Q x)
    (fibers : ∀ z ∈ U, ∀ e : F →+* ℂ,
      (∀ a, e (algebraMap A F a) = p.atPoint z a) →
      ∃ c : Matrix m n ℚ, P z * betti c = (t.map (algebraMap A F)).map e * Q z) :
    ∀ z ∈ U, P z * betti b = p.specialize t z * Q z := by
  have inj : Function.Injective (algebraMap A F) := by
    rw [IsScalarTower.algebraMap_eq A K F]
    exact (algebraMap K F).injective.comp (IsFractionRing.injective A K)
  apply rational_continuation p.op p.connected p.mem p.exceptions
    (fun i => p.analytic i.val) (p.center inj) hp ((p.hol t).mul hq) b unit
  · rw [p.at_base,base]
  · intro z hz
    obtain ⟨e,he⟩ := extend (K := K) (F := F) (p.atPoint z) (p.generic hz)
    obtain ⟨c,hc⟩ := fibers z hz.1 e he
    have eq : (t.map (algebraMap A F)).map e = p.specialize t z :=
      Matrix.ext fun i j => he (t i j)
    exact ⟨c,by rw [hc,eq]⟩

end Model
end Periods.Realization.Branch
