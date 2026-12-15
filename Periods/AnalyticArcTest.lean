import Periods.SmoothOpen

/-! # An analytic germ detected by its restrictions to arcs

A zero arc with every prescribed velocity suffices. One only needs the
first derivative of the arcs. We evaluate the first potentially nonzero
homogeneous term on the difference quotients and estimate the remainder.
-/
noncomputable section
open Filter Topology Asymptotics
namespace Periods.Realization.ArcLift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem on_slopes {n : ℕ} (p : E [×n]→L[ℂ] ℂ)
    {v : E} {a : ℂ → E} (ha : a 0 = 0) (da : HasDerivAt a v 0)
    (c : ℝ) (bound : ∀ᶠ z in 𝓝 (0:ℂ), ‖p (fun _ => a z)‖ ≤ c * ‖a z‖ ^ (n+1)) :
    p (fun _ => v) = 0 := by
  let s := fun z : ℂ => z⁻¹ • a z
  have h : Tendsto s (𝓝[≠] 0) (𝓝 v) := by
    simpa only [ha,zero_add,sub_zero] using (hasDerivAt_iff_tendsto_slope_zero.mp da)
  have ps : Tendsto (fun z => ‖p (fun _ => s z)‖) (𝓝[≠] 0) (𝓝 ‖p (fun _ => v)‖) :=
    (p.cont.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr fun _ => h)).norm
  have hz : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero,id_eq] using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0} : Set ℂ)ᶜ) (tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0))).norm
  have top : Tendsto (fun z => ‖z‖ * (c * ‖s z‖ ^ (n+1))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hz.mul (tendsto_const_nhds (x := c) |>.mul (h.norm.pow (n+1)))
  apply norm_le_zero_iff.mp
  apply le_of_tendsto_of_tendsto ps top
  filter_upwards [self_mem_nhdsWithin,bound.filter_mono nhdsWithin_le_nhds] with z hne b
  have nz : z ≠ 0 := hne
  have e : p (fun _ => s z) = (z⁻¹)^n • p (fun _ => a z) := by
    simpa [s] using p.map_smul_univ (fun _ => z⁻¹) (fun _ => a z)
  rw [e,norm_smul]
  refine (mul_le_mul_of_nonneg_left b (norm_nonneg _)).trans_eq ?_
  simp only [s,norm_smul,norm_pow,norm_inv,mul_pow,pow_succ]
  have nz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr nz
  field_simp

/-- Vanishing along arcs in all tangent directions implies vanishing
as an ambient analytic germ. -/
theorem arc_test {f : E → ℂ} (hf : AnalyticAt ℂ f 0)
    (cover : ∀ v : E, ∃ a : ℂ → E, a 0 = 0 ∧ HasDerivAt a v 0 ∧
      ∀ᶠ z in 𝓝 0, f (a z) = 0) : ∀ᶠ y in 𝓝 0, f y = 0 := by
  obtain ⟨p,hp⟩ := hf
  have van (n : ℕ) (v : E) : p n (fun _ => v) = 0 := by
    induction n using Nat.strong_induction_on generalizing v with
    | h n ih =>
      have trunc (y : E) : p.partialSum (n+1) y = p n (fun _ => y) := by
        rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
          Finset.sum_eq_zero (fun i hi => ih i (Finset.mem_range.mp hi) y),zero_add]
      obtain ⟨a,ha,da,zero⟩ := cover v
      obtain ⟨c,_,hc⟩ := (hp.isBigO_sub_partialSum_pow (n+1)).exists_pos
      have ht : Tendsto a (𝓝 0) (𝓝 0) := ha ▸ da.continuousAt.tendsto
      apply on_slopes (p n) ha da c
      filter_upwards [ht.eventually hc.bound,zero] with z h hz
      simpa only [zero_add,trunc,hz,zero_sub,norm_neg,norm_pow,norm_norm] using h
  filter_upwards [hp.eventually_hasSum_sub] with y hy
  simp only [van] at hy
  exact hy.unique hasSum_zero

end Periods.Realization.ArcLift
