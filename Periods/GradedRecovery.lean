import Periods.AdjacentRecovery

/-! # Combining the graded and adjacent tests

The graded action uses the diagonal blocks of the same filtered space
as the central kernel. The graded group is identified with the image
of J on that realization, as in the Tannakian description of gr.
-/

noncomputable section
open Module
namespace Periods.Packet
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}
local notation "V" => (m → ℂ)
local notation "AutV" => (End ℂ (m → ℂ))ˣ

def degree (m : Type) [Fintype m] [DecidableEq m] (h : Elimination.Uniform) :=
  Classical.choose (Graded.uniform h m)

theorem generates (h : Elimination.Uniform) (Y : ι → Sq m) {d : ℕ}
    (hd : degree m h ≤ d) : Elimination.byDegree (HodgeWords.closureIdeal Y) d :=
  (Classical.choose_spec (Graded.uniform h m)) ι Y d hd

def gradedMatrix {w : Weights V} (s : w.Split) (g : AutV) (hg : w.preserves g.val) : (Sq m)ˣ :=
  Units.map (LinearMap.toMatrixAlgEquiv' : End ℂ V ≃ₐ[ℂ] Sq m).toMonoidHom
    (s.unit_diag g hg).unit

structure TestData (K α C : ℝ) (J : Subgroup AutV) (g : AutV) where
  elimination : Elimination.Uniform
  w : Weights V
  split : w.Split
  filtered : w.preserves g.val
  U : Type
  [addU : AddCommGroup U]
  [modU : Module ℂ U]
  ext : Extension J w U
  mixed : Extension.Comparison ext g K α C
  ι : Type
  Y₀ : ι → Sq m
  indices : ∀ i, Y₀ i * Y₀ i = -Y₀ i
  image : Set.range (fun j : J => gradedMatrix split j.val (ext.preserves _ j.property)) =
    (HodgeWords.group Y₀ : Set (Sq m)ˣ)
  red : (Graded.restricted Y₀ (degree m elimination)).IsSemisimpleRepresentation
  family : Set (End ℂ (Graded.Space m (degree m elimination)))
  spans : Submodule.span ℂ family = commutant (Graded.restricted Y₀ (degree m elimination))
  pure : ∀ X ∈ family, Tests K α C
    (Graded.action _ (gradedMatrix split g filtered) * X)
    (X * Graded.action _ (gradedMatrix split g filtered))

attribute [instance] TestData.addU TestData.modU
namespace TestData
variable {K α C : ℝ} {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
    (p : TestData K α C J g)

theorem graded (h : Exact K α C) : gradedMatrix p.split g p.filtered ∈ HodgeWords.group p.Y₀ :=
  Graded.recover p.Y₀ _ (generates p.elimination _ le_rfl) p.red p.family p.spans.ge _
    (fun X hX => (p.pure X hX).equal h)

theorem lift (h : Exact K α C) : ∃ j : J, j.val⁻¹*g ∈ p.w.kernel := by
  have a := p.graded h
  rw [← SetLike.mem_coe,← p.image] at a
  obtain ⟨j,hj⟩ := a
  refine ⟨j, p.split.compare _ _ (p.ext.preserves _ j.property) p.filtered ?_⟩
  exact LinearMap.toMatrix'.injective (congrArg Units.val hj)

theorem remove (marked : Transport.IsMarked J Y) (h : Exact K α C) :
    ∃ j ∈ J, ∃ b ∈ p.w.last, g = j*b := by
  obtain ⟨j,hj⟩ := p.lift h
  exact p.ext.remove marked p.mixed h j hj

end TestData
end Periods.Packet
