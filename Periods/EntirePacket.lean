import Periods.ReturnSequence

/-! # Proposition 5.3, in the original marking

The packet condition is simultaneous over all embeddings of each
packet. It is independent of the choice made by the order estimate,
and the proof does not use the mean estimate. -/
noncomputable section
open Filter Module Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport.ReturnSequence
open Packet LogChart

variable {m ι B : Type} [Fintype m] [DecidableEq m]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {Y : B → ι → Sq m}
    {n : ℕ} {graph : Jets.Equations} {K : ℕ → ℝ} {α γ C : ℝ}
    {e : Elimination.Uniform} {a : Image Φ x}
    (s : ReturnSequence a Y n graph e K α C)

theorem uniform {P : ∀ i, (s.packet i).P → Prop}
    (h : ∀ u : s.Choice, ∀ᶠ i in atTop, P i (u i)) :
    ∀ᶠ i in atTop, ∀ u, P i u := by
  classical
  have counterexample (i : ℕ) : ∃ u, P i u → ∀ z, P i z := by
    by_cases v : ∀ z, P i z
    · exact ⟨Classical.choice (s.nonempty i),fun _ => v⟩
    obtain ⟨z,hz⟩ := not_forall.mp v
    exact ⟨z,fun hz' => (hz hz').elim⟩
  choose u hu using counterexample
  exact (h u).mono hu

theorem packetproved (car : Carlson) (a1 : s.A1 γ) (a3 : s.A3)
    (small : Sheet.Subpower K s.bits)
    (rows : ∀ i, Nonempty (OrbitRows (s.component i).G (degree m e) (s.bits i)))
    (grow : Tendsto K atTop atTop) (ha : α < 1) (hg : γ < 1) (hc : 0 < C)
    (id : Φ x = 1) (diff : DifferentiableAt ℂ Φ x) :
    ∀ᶠ i in atTop, ∀ z, (s.fiber i z).g ∈ (s.component i).J := by
  have short := s.uniform_short a1 grow diff.continuousAt id
  have low := budget_subpower (m := m) (d := degree m e) grow s.one small
  have lower (i) : 1 ≤ budget m (degree m e) (s.bits i) := (s.one i).trans budget_le
  have big := eventually_adequate (m := m) low lower grow
  have costs := low.costAt lower grow (sums m)
  have one (i) := Sheet.cost_step (lower i) (sums m)
  have gap := a1.gap _ (costs.costAt one grow
    (Sheet.operations (Fintype.card (Frame.Rows m)))) (fun i => Sheet.cost_step (one i) _)
  apply s.uniform
  intro u
  have close := ((a1.rapid u).compare grow diff).rate 4 (by norm_num)
  rw [id] at close
  filter_upwards [short, big, gap, close, grow.eventually (eventually_exact ha hc),
    grow.eventually (eventually_gt_atTop 1)] with i hs hb hgap he hex hk
  let r := Classical.choice (rows i)
  let t := (s.fiber i (u i)).fiber car (a3 i) (s.one i) r (hs _)
  exact (t.make e (a3 i) (s.one i) r 0 0).member (lower i) hb
    (hgap _ (s.inside _ _)) hex hk hg he

theorem original_marking (car : Carlson) (a1 : s.A1 γ) (a3 : s.A3)
    (small : Sheet.Subpower K s.bits)
    (rows : ∀ i, Nonempty (OrbitRows (s.component i).G (degree m e) (s.bits i)))
    (grow : Tendsto K atTop atTop) (ha : α < 1) (hg : γ < 1) (hc : 0 < C)
    (id : Φ x = 1) (diff : DifferentiableAt ℂ Φ x) :
    ∀ᶠ i in atTop, ∀ z, Φ (s.fiber i z).y ∈ value '' (↑(s.component i).J) := by
  filter_upwards [s.packetproved car a1 a3 small rows grow ha hg hc id diff] with i h z
  exact ⟨_,h z,(s.fiber i z).val.symm⟩

end Periods.Transport.ReturnSequence
