import Periods.FixedPeriods

/-! # The fixed period orbit in ordinary matrix coordinates

Clear inverse coordinates using det(g) g⁻¹ = adj(g). This proves
equality of the two polynomial loci over every ground field,
including the case of an empty matrix. -/
noncomputable section
open Matrix MvPolynomial
namespace Periods.Fixed
variable {m : Type} [Fintype m] [DecidableEq m] {k : Ground}

abbrev regular (k : Ground) (P : Frame m) :=
  eval₂Hom (algebraMap k ℂ) (fun t : m × m => P.val t.1 t.2)

def ordinary (k : Ground) (P : Frame m) : Set (Frame m) :=
  {Q | ∀ f : MvPolynomial (m × m) k, regular k P f = 0 → regular k Q f = 0}

def generic (k : Ground) (m : Type) : Matrix m m (MvPolynomial (m × m) k) :=
  Matrix.of (fun i j => X (i,j))

theorem actual (k : Ground) (P : Frame m) :
    (regular k P).mapMatrix (generic k m) = P.val := by
  ext i j
  simp [generic,regular]

theorem adjugate_value (k : Ground) (P : Frame m) (i j : m) :
    regular k P ((generic k m).adjugate i j) = P.val.det * P.inv i j := by
  have h := (regular k P).map_adjugate (generic k m)
  rw [actual] at h
  have e : P.val.adjugate = P.val.det • P.inv := by
    calc
      _ = P.val.adjugate * (P.val * P.inv) := by rw [P.val_inv,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,Matrix.one_mul]
  rw [e] at h
  exact congrArg (fun A : Sq m => A i j) h

theorem clear_coordinate (k : Ground) (t : Bool × m × m) :
    ∃ g : MvPolynomial (m × m) k, ∀ P : Frame m,
      regular k P g = P.val.det * coords P t := by
  obtain ⟨b,i,j⟩ := t
  cases b
  · exact ⟨(generic k m).adjugate i j,fun P => adjugate_value k P i j⟩
  · refine ⟨(generic k m).det * X (i,j),fun P => ?_⟩
    rw [map_mul,RingHom.map_det,actual]
    simp [regular,coords]

theorem clear_det (f : MvPolynomial (Bool × m × m) k) :
    ∃ d : ℕ, ∃ g : MvPolynomial (m × m) k, ∀ P : Frame m,
      regular k P g = P.val.det ^ d * eval₂Hom (algebraMap k ℂ) (coords P) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,fun P => by simp [regular]⟩
  | add f f' ih jh =>
    obtain ⟨d,g,hg⟩ := ih
    obtain ⟨e,h,hh⟩ := jh
    refine ⟨d+e, (generic k m).det^e*g + (generic k m).det^d*h,fun P => ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,RingHom.map_det,actual,hg,hh,map_add,pow_add]
    ring
  | mul_X f t ih =>
    obtain ⟨d,g,hg⟩ := ih
    obtain ⟨u,hu⟩ := clear_coordinate k t
    refine ⟨d+1,g*u,fun P => ?_⟩
    rw [map_mul,hg,hu,map_mul,pow_succ]
    simp only [eval₂Hom_X']
    ring

theorem ordinary_eq (k : Ground) (P : Frame m) : ordinary k P = locus k P := by
  ext Q
  constructor
  · intro h f hf
    obtain ⟨d,g,hg⟩ := clear_det f
    have e := h g (by rw [hg,hf,mul_zero])
    rw [hg] at e
    have hu := (Matrix.isUnit_iff_isUnit_det Q.val).mp Q.isUnit
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ hu.ne_zero)
  · intro h f hf
    have v := h (rename (fun t : m × m => (true,t)) f)
    rw [eval₂Hom_rename,eval₂Hom_rename] at v
    exact v hf

theorem fixed {P : Frame m} (H : Subgroup (Frame m))
    (torsor : ordinary k P ⊆ {Q | ∃ h ∈ H, Q = P * h})
    (orbit : ∀ h ∈ H, h * P⁻¹ ∈ ordinary k P⁻¹) :
    ordinary k P = {Q | ∃ h ∈ H, Q = P * h} := by
  simp only [ordinary_eq] at torsor orbit ⊢
  exact locus_eq H torsor orbit

end Periods.Fixed
