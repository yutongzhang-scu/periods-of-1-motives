import Periods.SmoothExistence

/-! # Smooth parameter coordinates at the inclusion

The smooth chart on the rational locus contains the chosen tuple,
admits an analytic inverse, and contains every sufficiently close
specialization by a field embedding. Every point outside a countable
family of proper analytic subsets is such a specialization.
-/
noncomputable section
open Filter Topology MvPolynomial
namespace Periods.Realization.Affine
open Branch
variable {F : Ground}

namespace Parameters
variable (p : Parameters F)

def atField (e : F →+* ℂ) := e ∘ p.b

theorem embedding_locus (e : F →+* ℂ) :
    ArcLift.Locus (⊥ : Ground) (asComplex p.b) (p.atField e) := by
  let k : Ground := ⊥
  let f : k →+* F := (IntermediateField.inclusion (show k ≤ F from bot_le)).toRingHom
  have fix (a : k) : e (f a) = algebraMap k ℂ a := by
    obtain ⟨r,hr⟩ := IntermediateField.mem_bot.mp a.property
    have h : f a = algebraMap ℚ F r := Subtype.ext hr.symm
    rw [h]
    exact (e.map_rat_algebraMap r).trans hr
  let eval : MvPolynomial p.index k →+* F := eval₂Hom f p.b
  have comm (g : MvPolynomial p.index k) :
      e (eval g) = aeval (p.atField e) g ∧ (eval g : ℂ) = aeval (asComplex p.b) g := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      unfold eval
      rw [eval₂Hom_C,aeval_C,aeval_C]
      exact ⟨fix a,rfl⟩
    | add u v hu hv =>
      simp only [map_add,IntermediateField.coe_add,hu.1,hv.1,hu.2,hv.2,and_self]
    | mul_X u i h =>
      simp only [map_mul,IntermediateField.coe_mul,h.1,h.2,aeval_X]
      rw [show eval (X i) = p.b i from eval₂Hom_X' _ _ _]
      exact ⟨rfl,rfl⟩
  intro q hq
  have he : eval q = 0 := Subtype.ext ((comm q).2.trans hq)
  rw [← (comm q).1,he,map_zero]

theorem rational {y : p.index → ℂ}
    (h : ArcLift.Locus (⊥ : Ground) (asComplex p.b) y) : p.InLocus y := by
  let k : Ground := ⊥
  have eval (u : p.index → ℂ) (g : MvPolynomial p.index ℚ) :
      aeval u (MvPolynomial.map (algebraMap ℚ k) g) = aeval u g := by
    induction g using MvPolynomial.induction_on with
    | C a =>
      rw [map_C,aeval_C,aeval_C,← IsScalarTower.algebraMap_apply]
    | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]
    | mul_X u i h => rw [map_mul,map_mul,map_mul,map_X,aeval_X,aeval_X,h]
  intro g hg
  rw [← eval]
  exact h _ ((eval _ _).trans hg)

theorem coordinates :
    ∃ (E : Submodule ℂ (p.index → ℂ)) (t : E → p.index → ℂ)
      (r : (p.index → ℂ) → E),
      t 0 = asComplex p.b ∧ AnalyticAt ℂ t 0 ∧ r (asComplex p.b) = 0 ∧
      ContinuousAt r (asComplex p.b) ∧
      (∀ᶠ z in 𝓝 0, p.InLocus (t z)) ∧
      (∀ᶠ y in 𝓝 (asComplex p.b), ∀ e, p.atField e = y → t (r y) = y) := by
  let : Algebra.IsAlgebraic ℚ (⊥ : Ground) := by infer_instance
  obtain ⟨E,q,a,_⟩ := ArcLift.smooth (⊥ : Ground) (asComplex p.b)
  refine ⟨E,q.t,q.read,q.base,a,q.center,q.coord.continuousAt,
    q.locus.mono (fun _ => p.rational),?_⟩
  filter_upwards [q.right] with y hy e he
  exact hy (he ▸ p.embedding_locus e)

/-- Countable analytic exceptional sets in local parameter coordinates. -/
theorem neighborhood {W : (p.index → ℂ) → Prop} (h : ∀ᶠ y in 𝓝 (asComplex p.b), W y) :
    ∃ (E : Submodule ℂ (p.index → ℂ)) (t : E → p.index → ℂ)
      (U : Set E) (bad : Arc.Bad p → E → ℂ),
      IsOpen U ∧ IsPreconnected U ∧ (0:E) ∈ U ∧ t 0 = asComplex p.b ∧
      (∀ z ∈ U, W (t z)) ∧ (∀ z ∈ U, AnalyticAt ℂ t z) ∧
      (∀ i, AnalyticOnNhd ℂ (bad i) U) ∧ (∀ i, bad i 0 ≠ 0) ∧
      (∀ z, Outside U bad z → ∃ e, p.atField e = t z) ∧
      ∀ᶠ y in 𝓝 (asComplex p.b), ∀ e, p.atField e = y → ∃ z ∈ U, t z = y := by
  obtain ⟨E,t,r,base,an,center,cont,loc,right⟩ := p.coordinates
  have ht := an.continuousAt.tendsto
  rw [base] at ht
  obtain ⟨d,hd,sub⟩ := Metric.mem_nhds_iff.mp
    (((ht.eventually h).and an.eventually_analyticAt).and loc)
  let U := Metric.ball (0:E) d
  let bad := fun (g : Arc.Bad p) (z : E) => aeval (t z) g.val
  refine ⟨E,t,U,bad,Metric.isOpen_ball,(convex_ball _ _).isPreconnected,
    Metric.mem_ball_self hd,base,fun _ hz => (sub hz).1.1,fun _ hz => (sub hz).1.2,
    ?_,?_,?_,?_⟩
  · intro g z hz
    suffices ∀ q : MvPolynomial p.index ℚ, AnalyticAt ℂ (fun y => aeval (t y) q) z from
      this g.val
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp only [aeval_C]; exact analyticAt_const
    | add u v hu hv => simp only [map_add]; exact hu.add hv
    | mul_X u i h =>
      simp only [map_mul,aeval_X]
      exact h.mul (((ContinuousLinearMap.proj i : (p.index → ℂ) →L[ℂ] ℂ).analyticAt _).comp
        (sub hz).1.2)
  · intro i
    rw [show bad i 0 = aeval (t 0) i.val from rfl,base]
    exact i.property
  · intro z hz
    obtain ⟨e,he⟩ := p.extends_to_embedding _ (sub hz.1).2 (fun g hg => hz.2 ⟨g,hg⟩)
    exact ⟨e,funext he⟩
  · have hr := cont.tendsto
    rw [center] at hr
    filter_upwards [right,hr.eventually (Metric.ball_mem_nhds _ hd)] with y h hy e he
    exact ⟨r y,hy,h e he⟩

end Parameters
end Periods.Realization.Affine
