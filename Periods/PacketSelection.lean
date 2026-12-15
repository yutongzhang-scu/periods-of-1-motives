import Periods.ComponentFiber
import Periods.Tannakian

/-! # Selection after fixing the auxiliary degree (§2)

A run consists of the sheets and original packets for one fixed auxiliary
degree. The exponents and scale sequence are common to all runs. We use
the mean estimate in the ambient frame, and prove the equality of the
resulting mean with the mean for the formal order flag. -/
noncomputable section
open Filter Module Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport
open PolynomialSpace Orbit

variable {m ι : Type} [Fintype m] [DecidableEq m]
  {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {Φ : B → Sq m} {x : B} {Y : B → ι → Sq m}
  {n d L : ℕ} {graph : Jets.Equations} {K : ℕ → ℝ} {α C γ c : ℝ}

structure Run (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x : B) (Y : B → ι → Sq m)
    (n : ℕ) (graph : Jets.Equations) (K : ℕ → ℝ) (α C : ℝ) where
  component : ℕ → Component B Y
  sheet : ℕ → Set (Fin n → ℂ)
  bits : ℕ → ℝ
  lower : ∀ i, 1 ≤ bits i
  original : ℕ → Type
  [finite : ∀ i, Fintype (original i)]
  fiber : ∀ i, original i → Fiber E Φ x (component i) n graph (K i) α C (bits i)
  inside : ∀ i a, (fiber i a).coordinate ∈ sheet i

namespace Run
variable (p : Run E Φ x Y n graph K α C)

abbrev Choice := ∀ i, p.original i

/-- Only the restrictions of the sheet conclusions of A1 to this run. -/
structure A1 (γ : ℝ) : Prop where
  rapid : ∀ a : p.Choice, Sheet.Rapid K (fun i => (p.fiber i (a i)).y) x
  gap : ∀ (t : ℕ → Sheet.Test n) (b : ℕ → ℝ), Sheet.Subpower K b →
    (∀ i, (t i).small (b i)) →
    ∀ᶠ i in atTop, ∀ z ∈ p.sheet i, (t i).separated z (K i) γ

def q (d i : ℕ) := finrank ℂ (quotient (groupRelations (p.component i).J) d)

def f (a : p.Choice) (L d i j : ℕ) :=
  finrank ℂ ((p.fiber i (a i)).ambientStep d (L*d) j)

/-- Monodromy 7.1, in the ambient frame before replacing the induced
steps by the formal order flag. The analytic and arithmetic applicability
hypotheses are distinct from this numerical output. -/
def MeanEstimate (L d : ℕ) (c : ℝ) : Prop :=
  ∃ a : p.Choice, limsup (mean L d (p.q d) (p.f a L d)) atTop ≤ c*d

def SmallOrbit (e : Elimination.Uniform) : Prop :=
  ∀ i, Nonempty (Packet.OrbitRows (p.component i).G (Packet.degree m e) (p.bits i))

def A3 : Prop := ∀ i, (p.component i).A3

variable {e : Elimination.Uniform}
def point (mt : p.A3) (r : p.SmallOrbit e) (a : p.Choice) (L d i : ℕ) :=
  (p.fiber i (a i)).make e (mt i) (p.lower i) (Classical.choice (r i)) L d

theorem means (mt : p.A3) (r : p.SmallOrbit e) (a : p.Choice) (L d : ℕ) :
    mean L d (fun i => (p.point mt r a L d i).q) (fun i => (p.point mt r a L d i).f) =
      mean L d (p.q d) (p.f a L d) := by
  funext i
  have he : ∑ j ∈ Finset.range (L*d), (p.point mt r a L d i).f (j+1) =
      ∑ j ∈ Finset.range (L*d), p.f a L d i (j+1) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact (p.fiber i (a i)).flag_eq (mt i) (p.lower i) (Classical.choice (r i))
      (Nat.succ_le_of_lt (Finset.mem_range.mp hj))
  unfold mean
  rw [he]
  rfl

end Run

/-- The scale and estimates are fixed before the degrees. A fixed
degree may require dropping finitely many terms. -/
structure Experiments (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x : B) (Y : B → ι → Sq m) where
  K : ℕ → ℝ
  grows : Tendsto K atTop atTop
  α : ℝ
  γ : ℝ
  C : ℝ
  ha : α < 1
  hg : γ < 1
  hc : 0 < C
  elimination : Elimination.Uniform
  c : ℝ
  L : ℕ
  hL : 2*c < L
  graph : Jets.Equations
  vars : ℕ
  start : ℕ
  offset : ℕ → ℕ
  run : ∀ d, start ≤ d → Run E Φ x Y vars graph (fun i => K (i + offset d)) α C
  continuous : ∀ a, ContinuousAt (fun z => Y z a) x

namespace Experiments
variable (p : Experiments E Φ x Y)

structure Inputs : Prop where
  a1 : ∀ d h, (p.run d h).A1 p.γ
  low : ∀ d h, Sheet.Subpower (fun i => p.K (i + p.offset d)) (p.run d h).bits
  orbit : ∀ d h, (p.run d h).SmallOrbit p.elimination
  order : ∀ d h, (p.run d h).MeanEstimate p.L d p.c
  a3 : ∀ d h, (p.run d h).A3

theorem family (a : p.Inputs) : Nonempty (Family E Φ x (Y x)) := by
  choose sel low using (show ∀ d h, ∃ t : (p.run d h).Choice, limsup
      (mean p.L d ((p.run d h).q d) ((p.run d h).f t p.L d)) atTop ≤ p.c*d from a.order)
  let pts := fun d h => (p.run d h).point (a.a3 d h) (a.orbit d h) (sel d h) p.L d
  refine ⟨{
    scale := p.K
    grows := p.grows
    α := p.α
    γ := p.γ
    C := p.C
    ha := p.ha
    hg := p.hg
    hc := p.hc
    N := Fintype.card m ^ 2 + 1
    hn := Nat.succ_pos _
    graph := p.graph
    c := p.c
    L := p.L
    hL := p.hL
    start := p.start
    offset := p.offset
    vars := p.vars
    bits := fun d h i => Packet.budget m (Packet.degree m p.elimination) ((p.run d h).bits i)
    one := fun d h i => ((p.run d h).lower i).trans Packet.budget_le
    subpower := fun d h => Packet.budget_subpower (p.grows.comp (tendsto_add_atTop_nat (p.offset d)))
      (p.run d h).lower (a.low d h)
    points := pts
    gap := ?_
    rapid := ?_
    hodge := Y
    atBase := rfl
    continuous := p.continuous
    marking := fun _ _ _ => rfl
    meanOrder := ?_ }⟩
  · intro d h
    exact Sheet.select (fun i => (p.run d h).inside i (sel d h i)) (a.a1 d h).gap
  · intro d h
    exact (a.a1 d h).rapid (sel d h)
  · intro d h
    unfold pts
    rw [(p.run d h).means]
    exact low d h

end Experiments
end Periods.Transport
