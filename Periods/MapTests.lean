import Periods.CoordinateBuild
import Periods.InvariantFamily

/-! # Realized map comparisons and the two block tests

Apply each of the comparison functors to Hom(V,W). The two resulting
matrices in de Rham coordinates detect the commutator with the
relative comparison on Betti coordinates. The linear system for the
Lie action selects the required small maps. -/
noncomputable section
open Module
namespace Periods.Packet
open Orbit

variable {m ι Γ V W : Type} [Fintype m] [DecidableEq m]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {G : Γ → Matrix m m ℚ_[2]} {Y : ι → Sq m}
    {K α C b c : ℝ} {p : Return K α} {A : Submodule ℂ (End ℂ (m → ℂ))}

/-- Coordinates of one comparison functor at a given object. -/
structure Frames (V : Type) [AddCommGroup V] [Module ℂ V] where
  σ : V ≃ₗ[ℂ] V
  horizontal : V ≃ₗ[ℂ] V

namespace Frames
variable (a : Frames V) (b : Frames W)
def action : End ℂ V := (a.σ.trans a.horizontal.symm).toLinearMap

def regularMap (f : V →ₗ[ℂ] W) := b.σ.toLinearMap.comp (f.comp a.σ.symm.toLinearMap)
def comparisonMap (f : V →ₗ[ℂ] W) :=
  b.horizontal.toLinearMap.comp (f.comp a.horizontal.symm.toLinearMap)

theorem commute (f : V →ₗ[ℂ] W) (e : a.regularMap b f = a.comparisonMap b f) (v : V) :
    b.action (f v) = f (a.action v) := by
  have h := DFunLike.congr_fun e (a.σ v)
  change b.σ (f (a.σ.symm (a.σ v))) = b.horizontal (f (a.horizontal.symm (a.σ v))) at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact b.horizontal.symm_apply_eq.mpr h

end Frames

/-- The infinitesimal fixed-space theorem is used at the level of
a representation of a connected algebraic group. All remaining
elimination and propagation to coordinates is done internally. -/
structure MapData (G : Γ → Matrix m m ℚ_[2]) (Y : ι → Sq m) (p : Return K α)
    (C b : ℝ) (A : Submodule ℂ (End ℂ (m → ℂ))) (I : Submodule ℂ (V →ₗ[ℂ] W)) where
  cols : ℕ
  rows : ℕ
  system : LinearSystem m (Fin cols) (Fin rows) (V →ₗ[ℂ] W)
  invariants : system.fixed A = I
  source : Frames V
  target : Frames W
  dim : ℕ
  read : (V →ₗ[ℂ] W) ≃ₗ[ℂ] (Fin dim → ℂ)
  B : ℝ
  N : ℕ
  hb : 1 ≤ B
  budget : Heights.coefficient B N ≤ C
  arithmetic : ∀ f ∈ I, ∀ v : Fin cols → ℤ, (∀ i, ‖v i‖ ≤ system.size b) →
    system.coordinates (fun i => (v i : ℂ)) = f → ∀ i,
    ScalarData G Y p B N (read (source.regularMap target f) i) (read (source.comparisonMap target f) i)

namespace MapData
variable {I : Submodule ℂ (V →ₗ[ℂ] W)} (t : MapData G Y p C b A I)

def family := t.system.small A b

theorem spans (frame : LieFrame m A b c) (hb : 1 ≤ b) :
    Submodule.span ℂ t.family = I :=
  (t.system.spans frame hb).trans t.invariants

theorem compare (mt : Matching Y G) (f : V →ₗ[ℂ] W) (hf : f ∈ t.family)
    {Z : Type} {x y : Z} (functorial :
      (∀ v, t.target.action (f v) = f (t.source.action v)) → x = y) :
    Nonempty (Tests K α C x y) := by
  obtain ⟨h,v,hv,e⟩ := hf
  have hi : f ∈ I := t.invariants.le h
  exact ⟨{
    n := t.dim
    original := t.read (t.source.regularMap t.target f)
    transported := t.read (t.source.comparisonMap t.target f)
    covariance := fun eq => functorial (t.source.commute t.target f (t.read.injective eq))
    coord := fun i => Classical.choice ((t.arithmetic f hi v hv e i).coordinate mt t.hb t.budget) }⟩

theorem pure {J : Submodule ℂ (End ℂ V)} (s : MapData G Y p C b A J)
    (mt : Matching Y G) (g : End ℂ V) (left : s.target.action = g)
    (right : s.source.action = g) (f : End ℂ V) (hf : f ∈ s.family) :
    Nonempty (Tests K α C (g*f) (f*g)) := by
  apply s.compare mt f hf
  intro h
  rw [left,right] at h
  exact LinearMap.ext h

theorem mixed {J : Submodule ℂ (V × ℂ →ₗ[ℂ] V)} (s : MapData G Y p C b A J)
    (mt : Matching Y G) (g : End ℂ V) (z : V)
    (target : s.target.action = g) (source : s.source.action (0,1) = (z,1))
    (f : V × ℂ →ₗ[ℂ] V) (hf : f ∈ s.family) :
    Nonempty (Tests K α C (f (z,1)) (g (f (0,1)))) := by
  apply s.compare mt f hf
  intro h
  have e := h (0,1)
  rwa [target,source,eq_comm] at e

end MapData
end Periods.Packet
