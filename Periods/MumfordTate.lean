import Periods.AllHodgeNumbers

/-! # The smallest rational algebraic group of a bigrading

Define the Mumford–Tate group by the two Deligne cocharacters.
Identify its polynomial ideal using arbitrary products of their
field conjugates, and bound its generators uniformly in the projectors.
-/
noncomputable section
open MvPolynomial
namespace Periods.Torus
open MatrixLocus HodgeWords Elimination
variable {m ι : Type} [Fintype m] [DecidableEq m] {d : ℕ}
  {Y : ι → Curve m d} {J : Subgroup (Sq m)ˣ}

def Loc (Y : ι → Curve m d) (A : Sq m) : Prop := ∀ f ∈ closure Y, atMatrix A f = 0

theorem stable {A : Sq m} (h : Loc Y A) : Invariant (closure Y) A := by
  intro f hf
  apply in_closure.mpr
  intro w B hb
  rw [eval_right,← eval_left]
  apply h
  apply in_closure.mpr
  intro v T ht
  rw [eval_left]
  exact in_closure.mp hf _ _ (MatrixLocus.append hb ht)

theorem loc_one (Y : ι → Curve m d) : Loc Y 1 := fun _ hf =>
  in_closure.mp hf [] 1 (Set.mem_singleton _)

def algebraicHull (Y : ι → Curve m d) : Subgroup (Sq m)ˣ where
  carrier := {g | Loc Y g.val}
  one_mem' := loc_one Y
  mul_mem' := by
    intro a b ha hb f hf
    change atMatrix (a.val*b.val) f = 0
    rw [← eval_right]
    exact ha _ (stable hb _ hf)
  inv_mem' := by
    intro a ha f hf
    have h := loc_one Y _ (inverse_invariant _ a.inv_val (stable ha) f hf)
    simpa [eval_right] using h

def idealOf (J : Subgroup (Sq m)ˣ) := vanishing (Units.val '' (J : Set (Sq m)ˣ))

def RationalClosed (J : Subgroup (Sq m)ˣ) : Prop :=
  Orbit.Rational.Defined (idealOf J) ∧
    ∀ g : (Sq m)ˣ, (∀ f ∈ idealOf J, atMatrix g.val f = 0) → g ∈ J

def Contains (J : Subgroup (Sq m)ˣ) (Y : ι → Curve m d) : Prop :=
  ∀ i t, t ≠ 0 → ∃ g ∈ J, g.val = (Y i).atPoint t

def Smallest (J : Subgroup (Sq m)ˣ) (Y : ι → Curve m d) : Prop :=
  RationalClosed J ∧ Contains J Y ∧
  ∀ G : Subgroup (Sq m)ˣ, RationalClosed G → Contains G Y → J ≤ G

theorem conjugate_mem (r : RationalClosed J) {g : (Sq m)ˣ} (h : g ∈ J) (e : Aut) :
    ∃ u ∈ J, u.val = changeEntries e g.val := by
  let u := Units.map e.toRingEquiv.toRingHom.mapMatrix.toMonoidHom g
  refine ⟨u,r.2 _ ?_,rfl⟩
  intro f hf
  have v := mem.mp (r.1 _ hf e.symm) _ ⟨g,h,rfl⟩
  have c : changeCoeffs e (changeCoeffs e.symm f) = f := by
    ext i
    simp [changeCoeffs,coeff_map]
  have a := change_eval g.val e (changeCoeffs e.symm f)
  rw [c,v,map_zero] at a
  exact a

theorem contains_words (r : RationalClosed J) (h : Contains J Y)
    {w : List (ι × Aut)} {A : Sq m}
    (ha : A ∈ word (Curve.orbit ∘ allConjugates Y) w) :
    ∃ g ∈ J, g.val = A := by
  induction w generalizing A with
  | nil => exact ⟨1,J.one_mem,(show A = 1 from ha).symm⟩
  | cons i w ih =>
    obtain ⟨_,⟨t,ht,rfl⟩,B,hb,rfl⟩ := ha
    obtain ⟨b,bb,rfl⟩ := ih hb
    obtain ⟨a,aa,eq⟩ := h i.1 (i.2.symm t) ((map_ne_zero_iff _ i.2.symm.injective).mpr ht)
    obtain ⟨u,hu,he⟩ := conjugate_mem r aa i.2
    refine ⟨u*b,J.mul_mem hu bb,?_⟩
    rw [Units.val_mul,he,eq,Curve.at_conjugate,AlgEquiv.apply_symm_apply]
    rfl

theorem least (r : RationalClosed J) (h : Contains J Y) : algebraicHull Y ≤ J := by
  intro a ha
  apply r.2
  intro f hf
  exact ha _ (in_closure.mpr fun _ _ hw => mem.mp hf _ (contains_words r h hw))

theorem identity_mem (Y : ι → Curve m d) (i : ι) (t : ℂ) (h : t ≠ 0) :
    Loc Y ((Y i).atPoint t) := by
  intro f hf
  let e : Aut := AlgEquiv.refl
  have he : (Y i).atPoint t = (allConjugates Y (i,e)).atPoint t := by
    simpa [e,allConjugates,changeEntries] using (Y i).at_conjugate e t
  apply in_closure.mp hf [(i,e)] _
  exact ⟨_,⟨t,h,he⟩,1,Set.mem_singleton _,mul_one _⟩

theorem hull_contains (h : ∀ i t, t ≠ 0 → IsUnit ((Y i).atPoint t)) :
    Contains (algebraicHull Y) Y := by
  intro i t ht
  obtain ⟨g,hg⟩ := h i t ht
  exact ⟨g,show Loc Y g.val from hg.symm ▸ identity_mem Y i t ht,hg⟩

theorem hull_ideal (h : ∀ i t, t ≠ 0 → IsUnit ((Y i).atPoint t)) :
    idealOf (algebraicHull Y) = closure Y := by
  apply le_antisymm
  · intro f hf
    apply in_closure.mpr
    intro w A ha
    have hu : IsUnit A := by
      clear hf
      induction w generalizing A with
      | nil => exact (show A = 1 from ha).symm ▸ isUnit_one
      | cons i w ih =>
        obtain ⟨_,⟨t,ht,rfl⟩,B,hb,rfl⟩ := ha
        have v := (h i.1 (i.2.symm t) ((map_ne_zero_iff _ i.2.symm.injective).mpr ht)).map
          i.2.toRingEquiv.toRingHom.mapMatrix
        change IsUnit (changeEntries i.2 _) at v
        rw [Curve.at_conjugate,AlgEquiv.apply_symm_apply] at v
        exact v.mul (ih B hb)
    obtain ⟨g,rfl⟩ := hu
    exact mem.mp hf _ ⟨g,fun _ he => in_closure.mp he _ _ ha,rfl⟩
  · intro f hf
    apply mem.mpr
    rintro _ ⟨g,hg,rfl⟩
    exact hg f hf

theorem hull_smallest (h : ∀ i t, t ≠ 0 → IsUnit ((Y i).atPoint t)) :
    Smallest (algebraicHull Y) Y := by
  refine ⟨⟨?_,?_⟩,hull_contains h,fun _ => least⟩
  · rw [hull_ideal h]
    exact rational _
  · rw [hull_ideal h]
    exact fun _ hg => hg

namespace Bigrading
variable {k : ℕ} (w : Bool → Fin k → ℤ)

def MT (p : Bigrading m k) := algebraicHull (curves w p)

theorem mt_smallest (p : Bigrading m k) : Smallest (MT w p) (curves w p) :=
  hull_smallest (unit w p)

theorem mt_identification (p : Bigrading m k) (a : Smallest J (curves w p)) :
    J = MT w p :=
  le_antisymm (a.2.2 _ (mt_smallest w p).1 (mt_smallest w p).2.1) (least a.1 a.2.1)

theorem mt_bounded (h : Uniform) (m : Type) [Fintype m] [DecidableEq m] :
    ∃ D : ℕ, ∀ (p : Bigrading m k) (J : Subgroup (Sq m)ˣ),
      Smallest J (curves w p) → ∃ S : Finset (Pol m),
      idealOf J = Ideal.span (↑S : Set (Pol m)) ∧
      ∀ f ∈ S, f.totalDegree ≤ D ∧ ∀ i, ∃ q : ℚ, algebraMap ℚ ℂ q = f.coeff i := by
  obtain ⟨D,hD⟩ := bounded w h m
  refine ⟨D,fun p J a => hD p _ ?_⟩
  rw [mt_identification w p a]
  exact hull_ideal (unit w p)

end Bigrading
end Periods.Torus
