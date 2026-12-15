import Periods.DyadicComponent
import Periods.Synthesis
import Periods.AuxiliaryFlag

/-! # Unselected fibers and the ambient mean-order filtration

The comparison data are indexed by the points of the original packet.
A point is chosen only after applying the mean-order theorem to the
ambient filtration. The construction of the central linear system uses
the same component, including its generic fiber, at all of these points.
-/
noncomputable section
open Filter Module Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport
open PolynomialSpace Orbit

variable {m ι : Type} [Fintype m] [DecidableEq m]
  {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {Φ : B → Sq m} {x : B} {Y : B → ι → Sq m}
  {n d L : ℕ} {graph : Jets.Equations} {K α C b : ℝ}
  {p : Component B Y} {e : Elimination.Uniform}

local notation "AutV" => (End ℂ (m → ℂ))ˣ

structure LocalModel (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x y : B) (J : Subgroup AutV) (g : AutV) (graph : Jets.Equations) where
  sourceDim : ℕ
  expansion : MatrixLocus.Pol m →ₐ[ℂ] Jets.Series sourceDim
  centered : ∀ f, MvPowerSeries.constantCoeff (expansion f) = MatrixLocus.atMatrix 1 f
  completed : Jets.Completion (groupRelations J) expansion
  equations : Jets.GraphData graph completed
  chart : g ∈ J → Chart E B (Sq m) Φ x
  tangent : ∀ h, MatrixLocus.tangent (groupRelations J) = (chart h).J.toLinearMap.range
  z : E
  inside : ∀ h, z ∈ (chart h).U
  marked : ∀ h, (chart h).ψ z = Φ y
  graphCriterion : ∀ h, (∀ i, graph.specialized (dimension (groupRelations J)) equations.ev i = 0) →
    Φ ∘ (chart h).lift =ᶠ[𝓝 z] (chart h).ψ

structure Fiber (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x : B) {Y : B → ι → Sq m}
    (p : Component B Y) (n : ℕ) (graph : Jets.Equations) (K α C b : ℝ) where
  y : B
  coordinate : Fin n → ℂ
  g : AutV
  value : Φ y = LinearMap.toMatrix' g.val
  continuous : ∀ a, ContinuousAt (fun z => Y z a) y
  generic : ∃ᶠ z in 𝓝 y, z ∈ p.generic
  tests : Packet.TestData K α C p.J g
  first : ι
  step : Packet.HodgeStep tests.w
  deligne : LinearMap.toMatrix' step.Y = Y y first
  adapted : Packet.Adapted tests.w
  filtration : Packet.FiltrationFrame coordinate b g step
  model : LocalModel E Φ x y p.J g graph

namespace Fiber
variable (f : Fiber E Φ x p n graph K α C b)

def ambientStep (d N j : ℕ) : Submodule ℂ (quotient (groupRelations p.J) d) :=
  (P₁ (groupRelations p.J) d f.model.sourceDim N ⊓
    ambientFlag f.model.expansion d N j).map
    (projection (groupRelations p.J) d f.model.sourceDim N)

theorem evaluation (d N : ℕ) (hN : 1 ≤ N) (a : Graded.Space m d)
    (ha : restrict (groupRelations p.J) d a ∈ f.ambientStep d N 1) :
    MatrixLocus.atMatrix 1 a.val = 0 := by
  unfold ambientStep at ha
  rw [induced _ _ hN] at ha
  exact evaluation_zero _ _ f.model.centered
    (by rw [p.marked.relations]; exact HodgeWords.one_satisfies _) a ha

def make (e : Elimination.Uniform) (mt : p.A3) (one : 1 ≤ b)
    (r : Packet.OrbitRows p.G (Packet.degree m e) b) (L d : ℕ) :
    Point E Φ x ι (Fintype.card m ^ 2 + 1) L d n graph K α C
      (Packet.budget m (Packet.degree m e) b) where
  y := f.y
  coordinate := f.coordinate
  g := f.g
  value := f.value
  J := p.J
  actions := Y
  regular := f.continuous
  dense := p.frequently mt f.y f.generic
  blocks := f.tests
  first := f.first
  step := f.step
  deligne := f.deligne
  central := Classical.choice (f.filtration.construct f.adapted one p.marked (mt _ p.origin) e r)
  ambient := Nat.le_succ _
  sourceDim := f.model.sourceDim
  expansion := f.model.expansion
  centered := f.model.centered
  completed := f.model.completed
  equations := f.model.equations
  chart := f.model.chart
  tangent := f.model.tangent
  z := f.model.z
  inside := f.model.inside
  marked := f.model.marked
  graphCriterion := f.model.graphCriterion

theorem flag_eq (mt : p.A3) (one : 1 ≤ b)
    (r : Packet.OrbitRows p.G (Packet.degree m e) b) {j : ℕ} (hj : j ≤ L*d) :
    (f.make e mt one r L d).f j = finrank ℂ (f.ambientStep d (L*d) j) := by
  unfold ambientStep
  rw [induced _ _ hj]
  rfl

end Fiber
end Periods.Transport
