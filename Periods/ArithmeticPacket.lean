import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Product formula on a packet (§5)

The multiplicity of an infinite place is the number of its embeddings.
Complex conjugates have the same absolute value, so saturating a packet by
complex conjugation can only increase the available mass. -/

noncomputable section
open NumberField Height Real Filter Topology
namespace Periods.Arithmetic

variable {F : Type} [Field F] [NumberField F]

def weight (S : Finset (InfinitePlace F)) : ℝ := ∑ v ∈ S, (v.mult : ℝ)

/-- Unnormalized height estimate. Dividing both sides by [F : ℚ] gives
the estimate with absolute logarithmic height and packet mass. -/
theorem packet_lower (S : Finset (InfinitePlace F)) {z : F} (hz : z ≠ 0) (K : ℝ)
    (small : ∀ v ∈ S, v z ≤ exp (-K)) :
    weight S * K ≤ logHeight₁ z := by
  classical
  rw [← Height.logHeight₁_inv, NumberField.logHeight₁_eq, weight, Finset.sum_mul]
  have hn (v : InfinitePlace F) : 0 ≤ (v.mult : ℝ) * log⁺ (v z⁻¹) :=
    mul_nonneg (by positivity) posLog_nonneg
  calc
    _ ≤ ∑ v ∈ S, (v.mult : ℝ) * log⁺ (v z⁻¹) := by
      refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hp : 0 < v z := InfinitePlace.pos_iff.mpr hz
      have h := Real.log_le_log hp (small v hv)
      rw [Real.log_exp] at h
      rw [map_inv₀, Real.posLog_def]
      apply le_max_of_le_right
      change K ≤ log (v z)⁻¹
      rw [Real.log_inv]
      linarith
    _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z⁻¹) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hn v)
    _ ≤ _ := le_add_of_nonneg_right (finsum_nonneg fun _ => posLog_nonneg)

/-- Uniform threshold for every number field, coordinate and packet.
The positive constant C absorbs the heights of all fixed constructions. -/
theorem exact_at_scale {α C : ℝ} (ha : α < 1) (hc : 0 < C) :
    ∀ᶠ K : ℝ in atTop, ∀ (L : Type) [Field L] [NumberField L]
      (S : Finset (InfinitePlace L)) (z : L) (H δ : ℝ),
      0 < δ → δ * (Module.finrank ℚ L : ℝ) ≤ weight S →
      H ≤ δ * K ^ α →
      logHeight₁ z ≤ C * H * (Module.finrank ℚ L : ℝ) →
      (∀ v ∈ S, v z ≤ exp (-K)) → z = 0 := by
  have ht := tendsto_rpow_neg_atTop (show 0 < 1-α by linarith)
  filter_upwards [ht.eventually (gt_mem_nhds (one_div_pos.mpr hc)), eventually_gt_atTop 0]
    with K hK hpos
  have h : K ^ α / K < 1/C := by
    simpa [Real.rpow_one, show -(1-α) = α-1 by ring, Real.rpow_sub hpos] using hK
  have strict : C * K ^ α < K := by
    have t := (div_lt_div_iff₀ hpos hc).mp h
    linarith
  intro L _ _ S z H δ hδ hm hh hheight hs
  by_contra hz
  have hd : 0 < (Module.finrank ℚ L : ℝ) := by exact_mod_cast Module.finrank_pos
  have b := (packet_lower S hz K hs).trans hheight
  have c := (mul_le_mul_of_nonneg_right hm hpos.le).trans b
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hc.le) hd.le
  nlinarith [mul_lt_mul_of_pos_right strict (mul_pos hδ hd), c.trans d]

end Periods.Arithmetic

