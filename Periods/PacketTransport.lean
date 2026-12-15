import Periods.EntirePacket
import Periods.ArithmeticGroup
import Periods.PaperMain

/-! # Applying both general transport statements to the original packets

The chart is shared by the analytic germs for all auxiliary degrees.
We fix the scale before choosing L and d. The small-error test applies
to the whole packet. No estimates on the image germs are inputs. -/
noncomputable section
open Filter Topology Module
open scoped Matrix.Norms.Operator
namespace Periods.Transport
open LogChart Orbit Packet

variable {m ι B : Type} [Fintype m] [DecidableEq m]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {Y : B → ι → Sq m}
    {n L d : ℕ} {graph : Jets.Equations} {K : ℕ → ℝ} {α γ C c : ℝ}
    {e : Elimination.Uniform} {a : Image Φ x}

namespace ReturnSequence
variable (s : ReturnSequence a Y n graph e K α C)

def original (grow : Tendsto K atTop atTop) (a1 : s.A1 γ) :
    Original a graph (degree m e) where
  points := fun i => ↥(s.packet i).P
  J := fun i => (s.component i).J
  connected := by
    intro i
    rw [(s.component i).marked.relations]
    obtain ⟨w,_,eq,_⟩ := HodgeWords.parametrization (Y (s.component i).fiber)
    rw [eq]
    exact RingHom.ker_isPrime _
  equations := by
    intro i
    rw [(s.component i).marked.relations]
    exact LocalDegree.global (generates e _ le_rfl)
  y := fun i z => (s.fiber i z).y
  g := fun i z => (s.fiber i z).g
  valueAt := fun i z => (s.fiber i z).val
  analytic := fun i z => (s.fiber i z).graphData
  approaches := fun z => (a1.rapid z).converges grow

theorem factors (a3 : s.A3) (i : ℕ) (z : (s.packet i).P) (j : ι) :
    Y (s.fiber i z).y j ∈ MatrixLocus.tangent (groupRelations (s.component i).J) := by
  apply (MatrixLocus.tangent _).closed_of_finiteDimensional.mem_of_frequently_of_tendsto
    _ ((s.fiber i z).continuous j)
  exact ((s.component i).frequently (a3 i) _ (s.fiber i z).dense).mono fun b hb => by
    rw [hb.relations]
    exact HodgeWords.cocharacter _ _

theorem rational (i : ℕ) :
    complexify (HodgeWords.rationalPart (MatrixLocus.tangent (groupRelations (s.component i).J))) =
      MatrixLocus.tangent (groupRelations (s.component i).J) := by
  rw [(s.component i).marked.relations]
  exact HodgeWords.rational_lie _

end ReturnSequence

/-- A2 is applied after the selection of both fixed auxiliary degrees.
Each application can concern a different refinement of the same model. -/
structure Scales {Φ : B → Sq m} {x : B} (a : Image Φ x) (Y : B → ι → Sq m) where
  vars : ℕ
  graph : Jets.Equations
  elimination : Elimination.Uniform
  scale : ℕ → ℝ
  grows : Tendsto scale atTop atTop
  α : ℝ
  γ : ℝ
  C : ℝ
  ha : α < 1
  hg : γ < 1
  hc : 0 < C
  continuous : ∀ j, ContinuousAt (fun b => Y b j) x

namespace Scales
variable (s : Scales a Y)

abbrev Trial := ReturnSequence a Y s.vars s.graph s.elimination s.scale s.α s.C

def Arithmetic (c : ℝ) : Prop :=
  ∀ L : ℕ, 2*c < L → ∀ᶠ d : ℕ in atTop, ∃ t : s.Trial,
    t.A1 s.γ ∧ t.A2 L d c ∧ t.A3

theorem mttransport [FiniteDimensional ℂ B] (car : Carlson) (external : s.Arithmetic c)
    (id : Φ x = 1) (diff : DifferentiableAt ℂ Φ x)
    (ω : MaurerCartanForm ℚ ℂ m)
    (eq : (fderiv ℂ Φ x).toLinearMap.range = ω.form.range)
    {H : Submodule ℂ (Sq m)} (minimal : generated (Y x) H) :
    H ≤ (fderiv ℂ Φ x).toLinearMap.range ∧
    finrank ℂ H ≤ finrank ℂ (fderiv ℂ Φ x).toLinearMap.range ∧
    finrank ℂ (fderiv ℂ Φ x).toLinearMap.range ≤ finrank ℂ B := by
  obtain ⟨L,hL⟩ := exists_nat_gt (2*c)
  have th := Original.mttransport a s.graph (degree m s.elimination) L car hL id
    diff.hasFDerivAt ω eq Y s.continuous H minimal
  obtain ⟨d,hd,t,h1,h2,h3⟩ := (th.and (external L hL)).exists
  have packet := t.packetproved car h1 h3 h2.small h2.rows s.grows s.ha s.hg s.hc id diff
  exact hd (t.original s.grows h1) h2.order packet _ t.rational (t.factors h3)

end Scales
end Periods.Transport
