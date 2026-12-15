import Periods.BranchTangent
import Periods.ConnectionTensor

/-! # From the comparisons at individual embeddings to the two moving squares

The comparison of each object is holomorphic and horizontal on its own.
No morphism of connections or compatibility between markings at different
embeddings is required. The two maps at a given embedding are allowed
to use arbitrary rational Betti matrices.
-/
noncomputable section
open Filter Topology Matrix
namespace Periods.Realization.Branch

variable {A B : Type} [CommRing A] [IsDomain A] {F k : Ground}
  [Algebra A F] [NormedAddCommGroup B] [NormedSpace ℂ B]
  {U : Set B} {x : B} {m n r j : Type} {p : Model F A x U}
  [Algebra.IsAlgebraic ℚ k] {s : Smooth p k}

/-- A single comparison in a local marking. Only its Gauss–Manin
equation at the base point will be used. -/
structure PeriodsAt (s : Smooth p k) (P : Sq m) (d : Differential F m) where
  C : B → Sq m
  atBase : C x = P
  hol : Hol U C
  horizontal : ∀ D : AmbientDer, ∀ i j,
    fderiv ℂ (fun z => C z i j) x (s.lift D) = d (restrictDer F D) i j

namespace PeriodsAt
variable {P : Sq m} {Q : Sq n} {d : Differential F m} {e : Differential F n}
    (c : PeriodsAt s P d) (g : PeriodsAt s Q e)

theorem velocity (D : AmbientDer) :
    Velocity (c.C ∘ line x (s.lift D)) (d (restrictDer F D)) :=
  line_velocity c.hol p.mem _ (c.horizontal D)

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Naturality after changing the embedding of the field of definition.
The Betti matrix may depend both on the point and the embedding. -/
structure Arrow (a : Matrix m n F) where
  regular : Matrix m n A
  descends : regular.map (algebraMap A F) = a
  realization : ∀ z ∈ U, ∀ ι : F →+* ℂ,
    (∀ t, ι (algebraMap A F t) = p.atPoint z t) →
    ∃ b : Matrix m n ℚ, c.C z * betti b = a.map ι * g.C z

variable [Countable A] [BaireSpace B]
  {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K F]
  [IsScalarTower A K F] [Algebra.IsAlgebraic K F]

include K in
theorem equality {a : Matrix m n F} (w : c.Arrow g a) (b : Matrix m n ℚ)
    (hp : IsUnit P.det) (comm : P * betti b = deRham a * Q) :
    ∀ z ∈ U, c.C z * betti b = p.specialize w.regular z * g.C z := by
  refine p.square (K := K) _ _ c.hol g.hol ?_ b w.regular ?_ ?_
  · rw [c.atBase]
    exact hp
  · rw [c.atBase,g.atBase,w.descends,comm]
  · rw [w.descends]
    exact w.realization

include K in
theorem on_line {a : Matrix m n F} (w : c.Arrow g a) (b : Matrix m n ℚ)
    (hp : IsUnit P.det) (comm : P * betti b = deRham a * Q) (v : B) :
    (fun z => c.C (line x v z) * betti b) =ᶠ[𝓝 0]
      (fun z => p.specialize w.regular (line x v z) * g.C (line x v z)) := by
  filter_upwards [(line_tendsto x v).eventually (p.op.eventually_mem p.mem)] with z hz
  exact c.equality (K := K) g w b hp comm _ hz

end PeriodsAt

variable [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]
  {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}

def induced (T : Tensor P r) (a : Differential F m) : Differential F r where
  toFun D := tensorChange T (a D)
  map_add' := by intros; simp [tensorChange,Matrix.mul_add]
  map_smul' := by intros; simp [tensorChange]

theorem induced_connection (h : T.Natural) (hp : IsUnit P.det)
    (a : FlatConnection F m) (D : Derivation ℚ F ℂ) :
    induced T (a.differential P) D = -(connectionAction T a D * T.matrix) :=
  tensorConnection T h hp a D

/-- A triple of comparisons of individual objects and their two arrows
in the fiber categories. -/
structure Triple (s : Smooth p k) (f : Diagram F T L Q j)
    (a : Differential F m) (b : Differential F n) where
  middleForm : Differential F j
  large : PeriodsAt s T.matrix (induced T a)
  small : PeriodsAt s Q b
  middle : PeriodsAt s f.U middleForm
  incl : large.Arrow middle f.a
  proj : small.Arrow middle f.t

namespace Triple
variable [Countable A] [BaireSpace B]
    {K : Type} [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K F]
    [IsScalarTower A K F] [Algebra.IsAlgebraic K F]
    {a : Differential F m} {b : Differential F n} {f : Diagram F T L Q j}
    (t : Triple s f a b)

def germ (K : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Algebra K F]
    [IsScalarTower A K F] [Algebra.IsAlgebraic K F] (D : AmbientDer) :
    f.Germ a b t.middleForm D where
  large := t.large.C ∘ line x (s.lift D)
  small := t.small.C ∘ line x (s.lift D)
  middle := t.middle.C ∘ line x (s.lift D)
  incl := p.specialize t.incl.regular ∘ line x (s.lift D)
  proj := p.specialize t.proj.regular ∘ line x (s.lift D)
  baseMiddle := by rw [Function.comp_apply,line_zero,t.middle.atBase]
  baseIn := by rw [Function.comp_apply,line_zero,p.at_base,t.incl.descends]
  baseOut := by rw [Function.comp_apply,line_zero,p.at_base,t.proj.descends]
  dLarge := t.large.velocity D
  dSmall := t.small.velocity D
  dMiddle := t.middle.velocity D
  dIn := by
    have h := s.regular D t.incl.regular
    rw [t.incl.descends] at h
    exact h
  dOut := by
    have h := s.regular D t.proj.regular
    rw [t.proj.descends] at h
    exact h
  naturalIn := t.large.on_line (K := K) t.middle t.incl f.b T.unit f.compIn _
  naturalOut := (t.small.on_line (K := K) t.middle t.proj f.q f.iso f.compOut.symm _).symm

include K t in
theorem descend (hp : IsUnit P.det) (inc : L ≤ (theta F P a).range) :
    f.onQuot.range ≤ (theta F Q b).range := by
  exact f.descend (f.horizontal_of_germs t.middleForm (t.germ K)) hp inc

end Triple
end Periods.Realization.Branch
