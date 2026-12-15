import Periods.PacketTransport

/-! # Original proof, after the arithmetic estimates

This entry uses the unselected, realized return packets. It does not
need a surface comparison, an experiment on a selected tail or a
statement about the image germs. The scope of the external
applicability assumptions is given in FORMALIZATION_STATUS.md. -/
noncomputable section
open Filter Topology Module
open scoped Matrix.Norms.Operator
namespace Periods.Realization
open Transport LogChart

variable {F : Ground} {M : SumRealization} {R : Realizations F}

/-- Geometric data are chosen for the same chart as the one specified
in the differential assertion. -/
structure Marking (M : SumRealization) (p : Locus F M.M) where
  image : Image p.Φ p.x
  actions : p.B → Bool → Sq M.index
  base : actions p.x = M.actions
  scales : Scales image actions

namespace Marking
variable {p : Locus F M.M} (v : Marking M p)

def Inputs : Prop := ∃ c, v.scales.Arithmetic c

theorem inclusion (car : Carlson) (h : v.Inputs) :
    tangent M.M.MT ≤ p.directions ∧ dimension M.M.MT ≤ finrank ℂ p.directions ∧
    finrank ℂ p.directions ≤ finrank ℂ p.B := by
  obtain ⟨c,hc⟩ := h
  have gen : generated (v.actions p.x) (tangent M.M.MT) := by
    rw [v.base,M.lie]
    exact HodgeWords.infinitesimal M.actions M.deligne.2
  exact v.scales.mttransport car hc (p.chart.identity M.M.iso) p.chart.regular
    (p.connection.form _ M.M.iso) (p.chart.tangent M.M.iso) gen

end Marking

namespace Paper

theorem original_finite (car : Carlson) (andre : R.Andre) (tann : R.Tannakian)
    (q : Charts R) (mark : ∀ i, Marking (R.gen i) (q i))
    (estimates : ∀ i, (mark i).Inputs) :
    Prediction R ∧ DifferentialConclusion R q := by
  have inc (i) := ((mark i).inclusion car (estimates i)).1
  constructor
  · intro N
    obtain ⟨i,⟨g⟩⟩ := tann N
    exact ⟨g.from_directions (q i) (inc i),congrArg dimension (andre N)⟩
  · intro i
    rw [(q i).derivative]
    exact ⟨(q i).values.1,(q i).values.2.1,inc i⟩

theorem original (car : Carlson) (andre : R.Andre) (tann : R.Tannakian)
    (q : FinTrdeg ℚ F → Charts R)
    (mark : ∀ h i, Marking (R.gen i) (q h i))
    (estimates : ∀ h i, (mark h i).Inputs) :
    Prediction R ∧ ∀ h, DifferentialConclusion R (q h) := by
  by_cases h : FinTrdeg ℚ F
  · have r := original_finite car andre tann (q h) (mark h) (estimates h)
    exact ⟨r.1,fun _ => r.2⟩
  · exact ⟨fun N => ⟨infinite_base F _ _ h,congrArg dimension (andre N)⟩,
      fun hf => (h hf).elim⟩

end Paper
end Periods.Realization
