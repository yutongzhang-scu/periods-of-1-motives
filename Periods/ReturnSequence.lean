import Periods.BlockRealization
import Periods.PacketSelection

/-! # The original packet, before making any choices

The runs are indexed by the embeddings in the original packets. The
arithmetic and geometric data are given before the mean-order selection.
We derive the short logarithm condition uniformly and delete an initial
segment. The induced means and the fine sheet bounds survive this step.
-/
noncomputable section
open Filter Module Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport
open Orbit Packet PolynomialSpace LogChart

variable {m ι B : Type} [Fintype m] [DecidableEq m]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {Y : B → ι → Sq m}
    {n L d : ℕ} {graph : Jets.Equations} {K : ℕ → ℝ} {α γ C c : ℝ}
    {e : Elimination.Uniform} {a : Image Φ x}

/-- Enlarge the bound on a finite initial segment by one. -/
theorem tail_subpower {b : ℕ → ℝ} (small : Sheet.Subpower K b) (k : ℕ) :
    Sheet.Subpower (fun i => K (i+k)) (fun i => b (i+k)) :=
  fun ε he => (tendsto_add_atTop_nat k).eventually (small ε he)

theorem tail_gap {S : ℕ → Set (Fin n → ℂ)} (k : ℕ)
    (gap : ∀ (b : ℕ → ℝ), Sheet.Subpower K b → (∀ i, 1 ≤ b i) →
      ∀ᶠ i in atTop, ∀ z ∈ S i, Sheet.Gap (K i) γ (b i) z)
    (grow : Tendsto K atTop atTop) (t : ℕ → Sheet.Test n)
    (b : ℕ → ℝ) (h : Sheet.Subpower (fun i => K (i+k)) b) (ht : ∀ i, (t i).small (b i)) :
    ∀ᶠ i in atTop, ∀ z ∈ S (i+k), (t i).separated z (K (i+k)) γ := by
  let v := fun i => max 1 (b (i-k))
  have hv : Sheet.Subpower K v := by
    intro ε he
    rw [← map_add_atTop_eq_nat k,Filter.eventually_map]
    filter_upwards [h ε he, ((tendsto_rpow_atTop he).comp (grow.comp (tendsto_add_atTop_nat k))).eventually
      (eventually_ge_atTop 1)] with i hi h1
    simp only [v,Nat.add_sub_cancel]
    exact max_le h1 hi
  filter_upwards [(tendsto_add_atTop_nat k).eventually (gap v hv (fun _ => le_max_left _ _))]
    with i hi z hz
  apply hi z hz (t i)
  have hb : b i ≤ v (i+k) := by simp [v]
  exact Sheet.Bits.mono (ht i) hb

structure ReturnSequence {Φ : B → Sq m} {x : B}
    (a : Image Φ x) (Y : B → ι → Sq m) (n : ℕ) (graph : Jets.Equations)
    (e : Elimination.Uniform) (K : ℕ → ℝ) (α C : ℝ) where
  component : ℕ → Component B Y
  packet : ∀ i, Return (K i) α
  bits : ℕ → ℝ
  one : ∀ i, 1 ≤ bits i
  sheet : ℕ → Set (Fin n → ℂ)
  fiber : ∀ i, (packet i).P → RealizedFiber a (component i) (packet i) n graph e C (bits i)
  inside : ∀ i u, (fiber i u).coordinate ∈ sheet i

namespace ReturnSequence
variable (s : ReturnSequence a Y n graph e K α C)

abbrev Choice := ∀ i, (s.packet i).P

def q (d i : ℕ) := finrank ℂ (quotient (groupRelations (s.component i).J) d)

def step (u : s.Choice) (L d i j : ℕ) :=
  let f := (s.fiber i (u i)).graphData
  finrank ℂ ((P₁ (groupRelations (s.component i).J) d f.l (L*d) ⊓
    ambientFlag f.expansion d (L*d) j).map
    (projection (groupRelations (s.component i).J) d f.l (L*d)))

structure A1 (γ : ℝ) : Prop where
  rapid : ∀ u : s.Choice, Sheet.Rapid K (fun i => (s.fiber i (u i)).y) x
  gap : ∀ b, Sheet.Subpower K b → (∀ i, 1 ≤ b i) →
    ∀ᶠ i in atTop, ∀ z ∈ s.sheet i, Sheet.Gap (K i) γ (b i) z

structure A2 (L d : ℕ) (c : ℝ) : Prop where
  small : Sheet.Subpower K s.bits
  rows : ∀ i, Nonempty (OrbitRows (s.component i).G (degree m e) (s.bits i))
  order : ∃ u : s.Choice, limsup (mean L d (s.q d) (s.step u L d)) atTop ≤ c*d

def A3 : Prop := ∀ i, (s.component i).A3

theorem nonempty (i : ℕ) : Nonempty ↥(s.packet i).P := by
  have h := (s.packet i).pos.trans_le (s.packet i).massBound
  by_contra he
  have eq : (s.packet i).P = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun u hu => he ⟨⟨u,hu⟩⟩)
  simp [eq,Arithmetic.mass] at h

theorem uniform_short (a1 : s.A1 γ) (grow : Tendsto K atTop atTop)
    (hc : ContinuousAt Φ x) (id : Φ x = 1) :
    ∀ᶠ i in atTop, ∀ z, a.Short (degree m e) (Φ (s.fiber i z).y) := by
  classical
  let P := fun i u => a.Short (degree m e) (Φ (s.fiber i u).y)
  have witness (i : ℕ) : ∃ z, P i z → ∀ t, P i t := by
    by_cases h : ∀ t, P i t
    · exact ⟨Classical.choice (s.nonempty i),fun _ => h⟩
    obtain ⟨t,ht⟩ := not_forall.mp h
    exact ⟨t,fun e => (ht e).elim⟩
  choose u hu using witness
  have h := hc.tendsto.comp ((a1.rapid u).converges grow)
  rw [id] at h
  exact (h.eventually (a.near (degree m e))).mono (fun i hi => hu i hi)

theorem tail (car : Carlson) (a1 : s.A1 γ) (a2 : s.A2 L d c) (a3 : s.A3)
    (grow : Tendsto K atTop atTop) (hc : ContinuousAt Φ x) (id : Φ x = 1) :
    ∃ (k : ℕ) (r : Run (Sq m) Φ x Y n graph (fun i => K (i+k)) α C),
      r.A1 γ ∧ Sheet.Subpower (fun i => K (i+k)) r.bits ∧ r.SmallOrbit e ∧
        r.MeanEstimate L d c ∧ r.A3 := by
  classical
  obtain ⟨k,hk⟩ := eventually_atTop.mp (s.uniform_short a1 grow hc id)
  let r : Run (Sq m) Φ x Y n graph (fun i => K (i+k)) α C := {
    component := fun i => s.component (i+k)
    sheet := fun i => s.sheet (i+k)
    bits := fun i => s.bits (i+k)
    lower := fun i => s.one _
    original := fun i => ↥(s.packet (i+k)).P
    fiber := fun i z => (s.fiber (i+k) z).fiber car (a3 _) (s.one _)
      (Classical.choice (a2.rows _)) (hk _ (Nat.le_add_left k i) z)
    inside := fun i z => s.inside (i+k) z }
  refine ⟨k,r,⟨?_,tail_gap k a1.gap grow⟩,tail_subpower a2.small k,
    fun i => a2.rows (i+k),?_,fun i => a3 (i+k)⟩
  · intro u b hb
    let w : s.Choice := fun i => if h : k ≤ i then
      cast (congrArg (fun j => ↥(s.packet j).P) (Nat.sub_add_cancel h)) (u (i-k))
      else Classical.choice (s.nonempty i)
    have he (i : ℕ) : w (i+k) = u i := by
      simp only [w,dite_eq_left (Nat.le_add_left k i)]
      exact eq_of_heq ((cast_heq _ _).trans (by rw [Nat.add_sub_cancel]))
    have hs := (a1.rapid w b hb).comp_tendsto (tendsto_add_atTop_nat k)
    simp only [Function.comp_def,he] at hs
    exact hs
  · obtain ⟨u,hu⟩ := a2.order
    refine ⟨fun i => u (i+k),?_⟩
    change limsup (mean L d (s.q d) (s.step u L d) ∘ (fun i => i+k)) atTop ≤ _
    rwa [limsup_comp,map_add_atTop_eq_nat]

end ReturnSequence
end Periods.Transport
