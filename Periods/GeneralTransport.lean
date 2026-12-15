import Periods.GroupGerm

/-! # Separate germ and tangent assertions of the transport theorem

J is arbitrary. Its irreducibility and the local degree bound are used,
but no Mumford–Tate comparison is used to obtain the receiving germ.
The only arithmetic estimate in this file is the limsup on the
induced ambient filtration, before any small-error tests. -/
noncomputable section
open Module Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport
open LogChart PolynomialSpace MatrixLocus

variable {m : Type} [Fintype m] [DecidableEq m]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {D : B →L[ℂ] Sq m}
    {a : Image Φ x} {graph : Jets.Equations} {e d L : ℕ} {c : ℝ}

local notation "AutV" => (End ℂ (m → ℂ))ˣ

structure Original {Φ : B → Sq m} {x : B}
    (a : Image Φ x) (graph : Jets.Equations) (e : ℕ) where
  points : ℕ → Type
  J : ℕ → Subgroup (End ℂ (m → ℂ))ˣ
  connected : ∀ i, (groupRelations (J i)).IsPrime
  equations : ∀ i, LocalDegree (groupRelations (J i)) e
  y : ∀ i, points i → B
  g : ∀ i, points i → (End ℂ (m → ℂ))ˣ
  valueAt : ∀ i z, Φ (y i z) = value (g i z)
  analytic : ∀ i z, AnalyticData a (J i) (g i z) graph
  approaches : ∀ z : ∀ i, points i, Tendsto (fun i => y i (z i)) atTop (𝓝 x)

namespace Original
variable (p : Original a graph e)

abbrev Choice := ∀ i, p.points i
def packet (i : ℕ) := ∀ z, p.g i z ∈ p.J i

def q (d i : ℕ) := finrank ℂ (quotient (groupRelations (p.J i)) d)

def row (z : p.Choice) (L d i j : ℕ) :=
  let I := groupRelations (p.J i)
  let t := p.analytic i (z i)
  finrank ℂ ((P₁ I d t.l (L*d) ⊓ ambientFlag t.expansion d (L*d) j).map
    (projection I d t.l (L*d)))

def flagRank (z : p.Choice) (d i j : ℕ) :=
  finrank ℂ (flag (groupRelations (p.J i)) (p.analytic i (z i)).expansion d j)

def Estimate (L d : ℕ) (c : ℝ) : Prop :=
  ∃ z : p.Choice, limsup (mean L d (p.q d) (p.row z L d)) atTop ≤ c*d

theorem flag_mean (z : p.Choice) (L d : ℕ) :
    mean L d (p.q d) (p.row z L d) = mean L d (p.q d) (p.flagRank z d) := by
  funext i
  unfold mean
  apply congrArg (fun n : ℕ => (n:ℝ) / (p.q d i : ℝ))
  apply Finset.sum_congr rfl
  intro j hj
  unfold row flagRank
  dsimp only
  rw [induced _ _ (Nat.succ_le_of_lt (Finset.mem_range.mp hj))]

theorem lower (d i : ℕ) :
    (d + dimension (groupRelations (p.J i))).choose (dimension (groupRelations (p.J i))) ≤
      p.q d i := by
  have := p.connected i
  exact class_bound _ _

theorem positive (d i : ℕ) : 0 < p.q d i :=
  lt_of_lt_of_le (Nat.choose_pos (Nat.le_add_left _ _)) (p.lower d i)

def result (D : B →L[ℂ] Sq m) (i : ℕ) : Prop :=
  (∃ z, Receives a (p.J i) (p.g i z)) ∧
    (p.packet i → AtIdentity a (p.J i) ∧ tangent (groupRelations (p.J i)) ≤ D.toLinearMap.range)

/-- The degree threshold is uniform also in the group, the chart
specialization, the scale sequence and the points of the packet. -/
theorem transport (a : Image Φ x) (graph : Jets.Equations) (e L : ℕ)
    (car : Carlson) (hL : 2*c < L) (id : Φ x = 1) (diff : HasFDerivAt Φ D x) :
    ∀ᶠ d in atTop, ∀ p : Original a graph e, p.Estimate L d c →
      ∀ᶠ i in atTop, p.result D i := by
  let N := Fintype.card m ^ 2 + 1
  filter_upwards [mean_forces_germ N L (graph.bound N) (Nat.succ_pos _),
    eventually_ge_atTop e,eventually_gt_atTop 0] with d hd he hdpos
  intro p order
  obtain ⟨z,hz⟩ := order
  rw [p.flag_mean] at hz
  have low := mean_eventually (p.positive d)
    (fun i j => show p.flagRank z d i j ≤ p.q d i from Submodule.finrank_le _)
    hdpos hL hz
  have conv := diff.continuousAt.tendsto.comp (p.approaches z)
  rw [id] at conv
  filter_upwards [low,conv.eventually (a.near e)] with i lo short
  have := p.connected i
  let I := groupRelations (p.J i)
  let t := p.analytic i (z i)
  have bound : dimension I ≤ N := (size I).2.trans (Nat.le_succ _)
  have van : ∀ j, graph.specialized (dimension I) t.equations.ev j = 0 := by
    apply hd _ _ bound (p.lower d i) (p.flagRank z d i) _ _ lo
    intro bad
    let ch := ((p.equations i).mono he).chart t.completed (L*d) t.equations (not_forall.mp bad)
    obtain ⟨positive,jets⟩ := ch.restricted.truncations bound
    refine ⟨positive,?_⟩
    intro j hj hj'
    obtain ⟨v⟩ := jets j hj hj'
    exact v.bound
  have germ := t.receives van
  refine ⟨⟨z i,germ⟩,fun packet => back germ car (packet _) (p.equations i) ?_ diff⟩
  rw [← p.valueAt]
  exact short

theorem mttransport [FiniteDimensional ℂ B] {ι : Type}
    (a : Image Φ x) (graph : Jets.Equations) (e L : ℕ)
    (car : Carlson) (hL : 2*c < L) (id : Φ x = 1) (diff : HasFDerivAt Φ D x)
    (ω : MaurerCartanForm ℚ ℂ m) (eq : D.toLinearMap.range = ω.form.range)
    (Y : B → ι → Sq m) (continuous : ∀ j, ContinuousAt (fun b => Y b j) x)
    (H : Submodule ℂ (Sq m)) (minimal : generated (Y x) H) :
    ∀ᶠ d in atTop, ∀ p : Original a graph e, p.Estimate L d c →
    (∀ᶠ i in atTop, p.packet i) →
    ∀ R : ℕ → Submodule ℚ (Matrix m m ℚ),
      (∀ i, complexify (R i) = tangent (groupRelations (p.J i))) →
      (∀ i z j, Y (p.y i z) j ∈ tangent (groupRelations (p.J i))) →
      H ≤ D.toLinearMap.range ∧ finrank ℂ H ≤ finrank ℂ D.toLinearMap.range ∧
      finrank ℂ D.toLinearMap.range ≤ finrank ℂ B := by
  filter_upwards [transport a graph e L car hL id diff] with d hd
  intro p order packet R rat act
  have h := hd p order
  obtain ⟨z,_⟩ := order
  have inc : H ≤ D.toLinearMap.range := by
    rw [eq]
    apply limit_inclusion ω minimal (fun i => Y (p.y i (z i)))
      (fun j => (continuous j).tendsto.comp (p.approaches z)) R
    · filter_upwards [h,packet] with i hi hP
      rw [rat,← eq]
      exact (hi.2 hP).2
    · exact Eventually.of_forall fun i j => by rw [rat]; exact act i _ j
  exact ⟨inc, Submodule.finrank_mono inc, LinearMap.finrank_range_le _⟩

end Original
end Periods.Transport
