import Periods.FieldTangent
import Periods.Matrices
import Mathlib.Algebra.MvPolynomial.Eval

/-! # The full tangent space of the algebraic locus of a complex tuple

A tangent is a dual-number solution to the polynomial relations over
the coefficient field. In characteristic zero, for an algebraic
coefficient field, exactly the ambient rational derivations give these
solutions. No dimension count or choice of coordinates is involved.
-/
noncomputable section
open MvPolynomial TrivSqZeroExt
namespace Periods.GenericTuple

variable {ι : Type} {k : Ground}

def evaluation (k : Ground) (x : ι → ℂ) := eval₂Hom (algebraMap k ℂ) x

def dual (a b : ℂ) : TrivSqZeroExt ℂ ℂ := (a,b)

def deformation (k : Ground) (x v : ι → ℂ) :=
  eval₂Hom ((inlHom ℂ ℂ).comp (algebraMap k ℂ)) (fun i => dual (x i) (v i))

def Tangent (k : Ground) (x v : ι → ℂ) : Prop :=
  RingHom.ker (evaluation k x) ≤ RingHom.ker (deformation k x v)

theorem base (k : Ground) (x v : ι → ℂ) (p : MvPolynomial ι k) :
    (deformation k x v p).fst = evaluation k x p := by
  change (fstHom ℂ ℂ ℂ).toRingHom (deformation k x v p) = _
  unfold deformation
  rw [map_eval₂Hom]
  rfl

theorem ext_der {x v : ι → ℂ} (h : Tangent k x v) :
    ∃ D : AmbientDer, ∀ i, D (x i) = v i := by
  obtain ⟨d,h₁,h₂⟩ := GenericLift.of_relations _ _ (base k x v) h
  have mul (a b : ℂ) : (d (a*b)).snd = a * (d b).snd + b * (d a).snd := by
    simp [snd_mul,h₁,smul_eq_mul,mul_comm,add_comm]
  have c (r : ℚ) : (d (algebraMap ℚ ℂ r)).snd = 0 := by
    have e := h₂ (C (algebraMap ℚ k r))
    simp only [evaluation,deformation,eval₂Hom_C,RingHom.comp_apply] at e
    rw [IsScalarTower.algebraMap_apply ℚ k ℂ,e]
    rfl
  have a (i : ι) : (d (x i)).snd = v i := by
    have e := h₂ (X i)
    simp only [evaluation,deformation,eval₂Hom_X'] at e
    rw [e]
    rfl
  exact ⟨{
    toFun z := (d z).snd
    map_add' := by intros; simp
    map_smul' := by
      intro r z
      simp only [Algebra.smul_def,mul,c,mul_zero,add_zero,RingHom.id_apply]
    map_one_eq_zero' := by simp
    leibniz' := mul
  },a⟩

def perturbation (D : AmbientDer) : ℂ →+* DualNumber ℂ :=
  GenericLift.perturb (AlgHom.id ℚ ℂ) D

theorem constants [Algebra.IsAlgebraic ℚ k] (D : AmbientDer) (a : k) :
    D (algebraMap k ℂ a) = 0 := by
  let d := restrictDer k D
  have zero : ∀ y : (⊥ : IntermediateField ℚ k), d y.val = 0 := by
    intro y
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp y.property
    rw [← hr,d.map_algebraMap]
  exact zero_of_separable d _ zero a (Algebra.IsSeparable.isSeparable _ _)

theorem from_der [Algebra.IsAlgebraic ℚ k] (x : ι → ℂ) (D : AmbientDer) :
    Tangent k x (fun i => D (x i)) := by
  have e : (perturbation D).comp (evaluation k x) = deformation k x (fun i => D (x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,evaluation,deformation,eval₂Hom_C,eval₂Hom_C]
      apply TrivSqZeroExt.ext
      · rfl
      · exact constants D a
    · intro j
      rw [RingHom.comp_apply,evaluation,deformation,eval₂Hom_X',eval₂Hom_X']
      rfl
  intro p hp
  rw [RingHom.mem_ker] at hp ⊢
  rw [← e,RingHom.comp_apply,hp,map_zero]

def differential (x : ι → ℂ) : AmbientDer →ₗ[ℂ] (ι → ℂ) where
  toFun D i := D (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem tangent_iff [Algebra.IsAlgebraic ℚ k] (x v : ι → ℂ) :
    Tangent k x v ↔ v ∈ (differential x).range := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := ext_der h
    exact ⟨D,funext hD⟩
  · rintro ⟨D,rfl⟩
    exact from_der x D

end Periods.GenericTuple
