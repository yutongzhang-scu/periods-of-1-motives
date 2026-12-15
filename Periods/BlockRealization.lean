import Periods.MapTests
import Periods.AnalyticRestriction

/-! # Assembling the arithmetic fiber from the two realized spaces of maps

The inputs to this construction concern only the functorial actions
and the comparison and local estimates for integral invariant maps.
There is no chosen invariant projector, no spanning assumption on
small maps, and no assumption of equality of the two comparisons.
-/
noncomputable section
open Module Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Packet
open Orbit Transport

variable {m ι Γ : Type} [Fintype m] [DecidableEq m]
    {K α C b c : ℝ} {p : Return K α} {e : Elimination.Uniform}
    {G : Γ → Matrix m m ℚ_[2]} {Y : ι → Sq m}
    {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
local notation "AutV" => (End ℂ (m → ℂ))ˣ

structure BlockRealization (G : Γ → Matrix m m ℚ_[2]) (Y : ι → Sq m)
    (p : Return K α) (C b : ℝ) (e : Elimination.Uniform) (J : Subgroup AutV) (g : AutV) where
  w : Weights (m → ℂ)
  split : w.Split
  filtered : w.preserves g.val
  U : Type
  [addU : AddCommGroup U]
  [modU : Module ℂ U]
  ext : Extension J w U
  A : End ℂ U
  translation : U
  action : ∀ j : J, j.val⁻¹*g ∈ w.kernel → A = ext.A j ∧
    translation = ext.A j (Weights.adjacent ext.π (j.val⁻¹*g)) + ext.b j
  mixed : MapData G Y p C b (Weights.lie J) (intertwines ext.A ext.b)
  target : mixed.target.action = A
  source : mixed.source.action (0,1) = (translation,1)
  Y₀ : Bool → Sq m
  indices : ∀ i, Y₀ i * Y₀ i = -Y₀ i
  image : Set.range (fun j : J => gradedMatrix split j.val (ext.preserves _ j.property)) =
    (HodgeWords.group Y₀ : Set (Sq m)ˣ)
  red : (Graded.restricted Y₀ (degree m e)).IsSemisimpleRepresentation
  pure : MapData G Y p C b (Weights.lie J) (commutant (Graded.restricted Y₀ (degree m e)))
  left : pure.target.action = Graded.action _ (gradedMatrix split g filtered)
  right : pure.source.action = Graded.action _ (gradedMatrix split g filtered)

attribute [instance] BlockRealization.addU BlockRealization.modU

def BlockRealization.tests (t : BlockRealization G Y p C b e J g)
    (mt : Matching Y G) (h : 1 ≤ b) (f : LieFrame m (Weights.lie J) b c) :
    TestData K α C J g where
  elimination := e
  w := t.w
  split := t.split
  filtered := t.filtered
  U := t.U
  ext := t.ext
  mixed := {
    A := t.A
    b := t.translation
    action := t.action
    family := t.mixed.family
    spans := t.mixed.spans f h
    tests := fun X hX => Classical.choice
      (t.mixed.mixed mt t.A t.translation t.target t.source X hX) }
  ι := Bool
  Y₀ := t.Y₀
  indices := t.indices
  image := t.image
  red := t.red
  family := t.pure.family
  spans := t.pure.spans f h
  pure := fun X hX => Classical.choice (t.pure.pure mt _ t.left t.right X hX)

end Periods.Packet

namespace Periods.Transport
open Packet Orbit LogChart

variable {m ι B : Type} [Fintype m] [DecidableEq m]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {Y : B → ι → Sq m}
    {n : ℕ} {graph : Jets.Equations} {K α C b : ℝ}
    {p : Component B Y} {e : Elimination.Uniform} {r : Return K α}
    {a : Image Φ x}

structure RealizedFiber {Φ : B → Sq m} {x : B} (a : Image Φ x) {Y : B → ι → Sq m}
    (p : Component B Y) (r : Return K α) (n : ℕ) (graph : Jets.Equations)
    (e : Elimination.Uniform) (C b : ℝ) where
  y : B
  coordinate : Fin n → ℂ
  g : (End ℂ (m → ℂ))ˣ
  val : Φ y = LogChart.value g
  continuous : ∀ i, ContinuousAt (fun z => Y z i) y
  dense : ∃ᶠ z in 𝓝 y, z ∈ p.generic
  data : BlockRealization p.G (Y p.fiber) r C (lieCost m (degree m e) b) e p.J g
  first : ι
  step : HodgeStep data.w
  deligne : LinearMap.toMatrix' step.Y = Y y first
  adapted : Adapted data.w
  filtration : FiltrationFrame coordinate b g step
  graphData : AnalyticData a p.J g graph

namespace RealizedFiber
variable (t : RealizedFiber a p r n graph e C b)

def fiber (car : Carlson) (mt : p.A3) (hb : 1 ≤ b)
    (rows : OrbitRows p.G (degree m e) b)
    (small : a.Short (degree m e) (Φ t.y)) :
    Fiber (Sq m) Φ x p n graph K α C b := by
  let f := Classical.choice (lie_frame p.marked (generates e _ le_rfl) (mt _ p.origin)
    rows.M rows.span hb rows.small)
  have gen : Elimination.byDegree (groupRelations p.J) (degree m e) := by
    rw [p.marked.relations]
    exact generates e _ le_rfl
  exact {
    y := t.y
    coordinate := t.coordinate
    g := t.g
    value := t.val
    continuous := t.continuous
    generic := t.dense
    tests := t.data.tests (mt _ p.origin) (cost_ge _ (diff_ge hb)) f
    first := t.first
    step := t.step
    deligne := t.deligne
    adapted := t.adapted
    filtration := t.filtration
    model := t.graphData.localModel car p.marked gen (t.val ▸ small) t.val }

end RealizedFiber
end Periods.Transport
