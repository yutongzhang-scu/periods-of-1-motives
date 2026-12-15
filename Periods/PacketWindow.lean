import Periods.MapTests

/-! # Uniform frame bounds before choosing a packet embedding

Only finitely many local analytic frame entries occur in a fixed tensor
construction. Integer input coefficients may vary with the scale. The
A1 approximation is imposed on the base points, then propagated to
all these entries at every embedding, uniformly in the small vector.
-/
noncomputable section
open Real Filter Topology
namespace Periods.Packet
open Sheet Orbit

variable {m W S T : Type} [Fintype m] [DecidableEq m]
    [AddCommGroup W] [Module ℂ W] [Fintype S] [Fintype T]
    {K b : ℕ → ℝ}

theorem LinearSystem.small_size (u : LinearSystem m S T W)
    (grow : Tendsto K atTop atTop) (lo : ∀ i, 1 ≤ b i) (small : Subpower K b) :
    ∀ᶠ i in atTop, u.size (b i) ≤ K i := by
  have h : Subpower K (fun i => u.weight * b i) := by
    intro ε he
    have a : 0 < ε/2 := by positivity
    have t := (tendsto_rpow_atTop a).comp grow
    filter_upwards [small _ a,t.eventually (eventually_ge_atTop u.weight),
      grow.eventually (eventually_gt_atTop 0)] with i hi hu hk
    change _ ≤ (K i)^(ε/2) at hu
    have h0 := zero_le_one.trans (lo i)
    apply (mul_le_mul hu hi h0 (by positivity)).trans_eq
    rw [← Real.rpow_add hk,add_halves]
  have w := Orbit.subpower grow (Fintype.card S)
    (fun i => one_le_mul_of_one_le_of_one_le u.weight_ge (lo i)) h
  simpa only [LinearSystem.size,Real.rpow_one] using w 1 one_pos

theorem power_window (grow : Tendsto K atTop atTop) (N : ℕ) :
    ∀ᶠ i in atTop, 2 ≤ K i ∧ (K i)^N ≤ exp (K i) := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp grow
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),
    grow.eventually (eventually_ge_atTop 2)] with i hi hk
  change K i ^ N * exp (-K i) < 1 at hi
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul] at hi
  exact ⟨hk,hi.le⟩

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {x : B} {r : ℕ}

/-- The entries include the inverse frames used in dual words. -/
structure FrameChart (x : B) (r : ℕ) where
  reg : Fin r → B → ℂ
  hor : Fin r → B → ℂ
  analytic : ∀ j, DifferentiableAt ℂ (reg j) x
  comparison : ∀ j, DifferentiableAt ℂ (hor j) x
  agree : ∀ j, reg j x = hor j x

def Controlled (s : ℝ) (a b : ℂ) : Prop :=
  ‖a‖ ≤ s ∧ ‖b‖ ≤ s ∧ ‖a-b‖ ≤ exp (-2*s)

theorem Controlled.integer {k : ℝ} (z : ℤ) (h : ‖z‖ ≤ k) :
    Controlled k (z:ℂ) (z:ℂ) := by
  have he : ‖(z:ℂ)‖ ≤ k := by simpa [Int.norm_eq_abs] using h
  exact ⟨he,he,by rw [sub_self,norm_zero]; exact (exp_pos _).le⟩

namespace FrameChart
variable (q : FrameChart x r)

def At (s : ℝ) (y : B) : Prop := ∀ j, Controlled s (q.reg j y) (q.hor j y)

theorem along {y : ℕ → B} (grow : Tendsto K atTop atTop) (near : Rapid K y x) :
    ∀ᶠ i in atTop, q.At (K i) (y i) := by
  apply eventually_all.mpr
  intro j
  have f := (q.analytic j).continuousAt.tendsto.comp (near.converges grow)
  have g := (q.comparison j).continuousAt.tendsto.comp (near.converges grow)
  have a := (near.compare grow ((q.analytic j).sub (q.comparison j))).rate 2 (by norm_num)
  simp only [Function.comp_apply,Pi.sub_apply,q.agree,sub_self,sub_zero] at a
  filter_upwards [a,f.norm.eventually (gt_mem_nhds (lt_add_one _)),
    g.norm.eventually (gt_mem_nhds (lt_add_one _)),
    grow.eventually (eventually_ge_atTop (‖q.reg j x‖+1)),
    grow.eventually (eventually_ge_atTop (‖q.hor j x‖+1))] with i h ha hb hc hd
  exact ⟨ha.le.trans hc,hb.le.trans hd,h⟩

theorem uniform {E : ℕ → Type} [∀ i, Nonempty (E i)] (y : ∀ i, E i → B)
    (grow : Tendsto K atTop atTop) (near : ∀ u : ∀ i, E i, Rapid K (fun i => y i (u i)) x)
    (N : ℕ) :
    ∀ᶠ i in atTop, 2 ≤ K i ∧ (K i)^N ≤ exp (K i) ∧ ∀ e, q.At (K i) (y i e) := by
  classical
  have worst (i : ℕ) : ∃ u : E i, q.At (K i) (y i u) → ∀ e, q.At (K i) (y i e) := by
    by_cases h : ∀ e, q.At (K i) (y i e)
    · exact ⟨Classical.arbitrary _,fun _ => h⟩
    obtain ⟨z,hz⟩ := not_forall.mp h
    exact ⟨z,fun he => (hz he).elim⟩
  choose u hu using worst
  filter_upwards [q.along grow (near u),power_window grow N] with i hi hw
  exact ⟨hw.1,hw.2,hu i hi⟩

end FrameChart
end Periods.Packet
