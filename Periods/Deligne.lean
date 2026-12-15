import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! # Deligne 1-motives over a splitting field

Over an algebraically closed field a torus and a lattice are split.
An abelian variety is given by a smooth proper geometrically integral
group scheme. A semi-abelian variety is presented by a smooth surjective
homomorphism to an abelian variety with torus kernel. Exactness at the
middle is tested on all affine points, including nonreduced rings.
-/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj

namespace Periods.Geometry

abbrev Base (K : Type) [Field K] := Spec (.of K)
abbrev Variety (K : Type) [Field K] := Over (Base K)
variable {K : Type} [Field K]

def test (K R : Type) [Field K] [CommRing R] [Algebra K R] : Variety K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K R)))

def points (G : Variety K) (R : Type) [CommRing R] [Algebra K R] := test K R ⟶ G

variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

def testMap (f : R →ₐ[K] S) : test K S ⟶ test K R :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext t
    exact f.commutes t)

structure Torus (K : Type) [Field K] where
  T : Variety K
  [group : GrpObj T]
  [comm : IsCommMonObj T]
  rank : ℕ
  split : ∀ (R : Type) [CommRing R] [Algebra K R], (test K R ⟶ T) ≃* (Fin rank → Rˣ)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S) (x : test K R ⟶ T) i,
    split S (testMap f ≫ x) i = Units.map f.toMonoidHom (split R x i)

attribute [instance] Torus.group Torus.comm

structure Abelian (K : Type) [Field K] where
  A : Variety K
  [group : GrpObj A]
  [smooth : Smooth A.hom]
  [proper : IsProper A.hom]
  [integral : GeometricallyIntegral A.hom]

attribute [instance] Abelian.group Abelian.smooth Abelian.proper Abelian.integral

instance (A : Abelian K) : IsCommMonObj A.A :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.A

structure SemiAbelian (K : Type) [Field K] where
  A : Abelian K
  T : Torus K
  G : Variety K
  [group : GrpObj G]
  [comm : IsCommMonObj G]
  [smooth : Smooth G.hom]
  [separated : IsSeparated G.hom]
  incl : T.T ⟶ G
  proj : G ⟶ A.A
  [inclGroup : IsMonHom incl]
  [projGroup : IsMonHom proj]
  [closed : IsClosedImmersion incl.left]
  [submersion : Smooth proj.left]
  [surj : AlgebraicGeometry.Surjective proj.left]
  exact : ∀ (R : Type) [CommRing R] [Algebra K R] (g : test K R ⟶ G),
    g ≫ proj = 1 ↔ ∃ t : test K R ⟶ T.T, t ≫ incl = g

attribute [instance] SemiAbelian.group SemiAbelian.comm SemiAbelian.smooth
  SemiAbelian.separated SemiAbelian.inclGroup SemiAbelian.projGroup
  SemiAbelian.closed SemiAbelian.submersion SemiAbelian.surj

/-- A choice of a basis for the lattice is part of the presentation. -/
structure Deligne (K : Type) [Field K] where
  extension : SemiAbelian K
  rank : ℕ
  u : (Fin rank → ℤ) →+ Additive (test K K ⟶ extension.G)

namespace Deligne
variable (M N : Deligne K)

abbrev lattice := Fin M.rank → ℤ
abbrev torusRank := M.extension.T.rank

def projected : M.lattice →+ Additive (test K K ⟶ M.extension.A.A) :=
  (IsMonHom.monoidHom M.extension.proj (test K K)).toAdditive.comp M.u

theorem projected_zero (v : M.lattice) :
    M.projected v = 0 ↔ ∃ t : test K K ⟶ M.extension.T.T,
      t ≫ M.extension.incl = (M.u v).toMul :=
  M.extension.exact K _

/-- Morphisms of the two-term complexes in degrees −1 and 0. -/
structure Hom where
  latticeMap : M.lattice →+ N.lattice
  groupMap : M.extension.G ⟶ N.extension.G
  [hom : IsMonHom groupMap]
  square : ∀ v, (M.u v).toMul ≫ groupMap = (N.u (latticeMap v)).toMul

attribute [instance] Hom.hom

def identity : M.Hom M where
  latticeMap := AddMonoidHom.id _
  groupMap := 𝟙 _
  square := by intro v; simp

def compose {L M N : Deligne K} (f : L.Hom M) (g : M.Hom N) : L.Hom N where
  latticeMap := g.latticeMap.comp f.latticeMap
  groupMap := f.groupMap ≫ g.groupMap
  square := by intro v; rw [← Category.assoc, f.square, g.square]; rfl

end Deligne

/-- Index for a finite direct sum, allowing the empty sum. -/
abbrev System (K : Type) [Field K] := List (Deligne K)

end Periods.Geometry
