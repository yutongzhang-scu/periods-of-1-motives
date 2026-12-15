import Periods.OrderEstimate
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Complex.Basic

/-! # Transport inside a connected analytic parameter chart

Write ψ for a parametrization of the subgroup, and r for the local
inverse of the image chart, extended by coordinate projection. The
residual Φ ∘ r ∘ ψ − ψ detects membership in the image. -/
noncomputable section
open Filter Topology
namespace Periods.Transport

variable {E B V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Return to the identity in the chart and differentiate the recovered
factorization. The two parameters need not be equal. -/
theorem return_to_identity (Φ : B → V) (ψ : E → V) (lift : E → B)
    (U : Set E) (connected : IsPreconnected U) (neighborhood : U ∈ 𝓝 0)
    {z : E} (hz : z ∈ U)
    (analytic : AnalyticOnNhd ℂ (Φ ∘ lift - ψ) U)
    (germ : Φ ∘ lift =ᶠ[𝓝 z] ψ)
    {D : B →L[ℂ] V} {R : E →L[ℂ] B} {J : E →L[ℂ] V}
    (dΦ : HasFDerivAt Φ D (lift 0)) (dr : HasFDerivAt lift R 0)
    (dψ : HasFDerivAt ψ J 0) :
    (Φ ∘ lift =ᶠ[𝓝 0] ψ) ∧ LinearMap.range J.toLinearMap ≤
      LinearMap.range D.toLinearMap := by
  have eq : Φ ∘ lift - ψ =ᶠ[𝓝 z] 0 := by
    filter_upwards [germ] with t ht
    exact sub_eq_zero.mpr ht
  have h := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero connected hz eq
  have e : Φ ∘ lift =ᶠ[𝓝 0] ψ := by
    filter_upwards [neighborhood] with t ht
    exact sub_eq_zero.mp (h ht)
  have dd := (dΦ.comp 0 dr).unique (dψ.congr_of_eventuallyEq e)
  refine ⟨e, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact ⟨R v, DFunLike.congr_fun dd v⟩

/-- A family with scale-dependent charts. No common rank-detecting minor
on different quotients is required. -/
structure Chart (E B V : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Φ : B → V) (x : B) where
  ψ : E → V
  lift : E → B
  base : lift 0 = x
  U : Set E
  connected : IsPreconnected U
  neighborhood : U ∈ 𝓝 0
  residual : AnalyticOnNhd ℂ (Φ ∘ lift - ψ) U
  R : E →L[ℂ] B
  J : E →L[ℂ] V
  dr : HasFDerivAt lift R 0
  dψ : HasFDerivAt ψ J 0

variable {Φ : B → V} {x : B} {D : B →L[ℂ] V}

/-- Combined jet and analytic argument. The jet estimate is needed only
on failure at the receiving point. This is conditional on that estimate,
the mean inequality, and availability of a chart at the packet point. -/
theorem jet_transport (N L u : ℕ) (hN : 0 < N) (dΦ : HasFDerivAt Φ D x) :
    ∀ᶠ d : ℕ in atTop, ∀ (c : Chart E B V Φ x) (z : E), z ∈ c.U →
    ∀ m q : ℕ, m ≤ N → (d+m).choose m ≤ q →
    ∀ (flag : ℕ → ℕ),
    (¬ (Φ ∘ c.lift =ᶠ[𝓝 z] c.ψ) → 1 ≤ m ∧ ∀ j, 1 ≤ j → j ≤ L*d →
      q + (m+(j-u)-1).choose m ≤ flag j + (m+j-1).choose m) →
    2 * (∑ i ∈ Finset.range (L*d), flag (i+1)) < L*d*q →
    (Φ ∘ c.lift =ᶠ[𝓝 0] c.ψ) ∧ LinearMap.range c.J.toLinearMap ≤
      LinearMap.range D.toLinearMap := by
  filter_upwards [mean_forces_germ N L u hN] with d hd
  intro c z hz m q hm hq flag hfail low
  exact return_to_identity Φ c.ψ c.lift c.U c.connected c.neighborhood hz c.residual
    (hd m q hm hq flag _ hfail low) (by rw [c.base]; exact dΦ) c.dr c.dψ

end Periods.Transport

