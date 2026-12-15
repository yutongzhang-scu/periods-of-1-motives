import Periods.ProductTangent

/-! # A rational closure of the two Deligne cocharacters

The coefficient field of the Betti frame is ℚ. Form the ideal of every
word in every field conjugate of the cocharacters. Its tangent at the
identity satisfies the infinitesimal generation property used by the
moving-group argument. No generator remains to be chosen for that step.
-/
noncomputable section
namespace Periods.HodgeWords
open MatrixLocus Transport

abbrev Aut := ℂ ≃ₐ[ℚ] ℂ

variable {m ι : Type} [Fintype m] [DecidableEq m] (Y : ι → Sq m)

def conjugates (i : ι × Aut) : Sq m := i.2.toRingEquiv.toRingHom.mapMatrix (Y i.1)
def closureIdeal := equations (conjugates Y)
def Lie := tangent (closureIdeal Y)

theorem squares (sq : ∀ i, Y i * Y i = -Y i) (a : ι × Aut) :
    conjugates Y a * conjugates Y a = - conjugates Y a := by
  unfold conjugates
  rw [← map_mul, sq, map_neg]

theorem conjugate_mem (A : Submodule ℚ (Matrix m m ℚ)) {Z : Sq m}
    (h : Z ∈ complexify A) (σ : Aut) :
    σ.toRingEquiv.toRingHom.mapMatrix Z ∈ complexify A := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,rfl⟩ := hx
    have he : σ.toRingEquiv.toRingHom.mapMatrix (betti z) = betti z :=
      Matrix.ext fun _ _ => σ.commutes _
    rw [he]
    exact Submodule.subset_span (Set.mem_image_of_mem betti hz)
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (complexify A).add_mem hx hy
  | smul c x _ hx =>
    have he : σ.toRingEquiv.toRingHom.mapMatrix (c • x) =
        (σ c) • σ.toRingEquiv.toRingHom.mapMatrix x := by
      ext i j
      exact map_mul σ c (x i j)
    rw [he]
    exact (complexify A).smul_mem _ hx

theorem infinitesimal (sq : ∀ i, Y i * Y i = -Y i) : generated Y (Lie Y) := by
  intro A hA hy
  have ca : Closed A := hA
  have h : Closed (complexify A) := ca.baseChange (K := ℂ)
  exact tangent_le h (fun i => conjugate_mem A (hy i.1) i.2) (squares Y sq)

/-- A bounded-degree polynomial map with the desired ideal as kernel.
This is a bound on the map, before elimination to get ideal generators. -/
theorem parametrization :
    ∃ w : List (ι × Aut), w.length ≤ Fintype.card m ^ 2 ∧
      closureIdeal Y = RingHom.ker (substitution (conjugates Y) w) ∧
      ∀ a b, (param (conjugates Y) w a b).totalDegree ≤ Fintype.card m ^ 2 := by
  obtain ⟨w,hw,h⟩ := dense (conjugates Y)
  exact ⟨w,hw,h,fun a b => (degree _ _ a b).trans hw⟩

end Periods.HodgeWords
