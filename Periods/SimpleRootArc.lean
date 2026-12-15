import Periods.AnalyticGerms

/-! # Analytic continuation of a simple root with its prescribed derivative

The triangular map (z,w) ↦ (z,F(z,w)) is inverted at the center.
Invertibility is read from the restriction to the second coordinate.
A first-order solution gives the derivative of the analytic solution.
-/
noncomputable section
open Filter Topology
namespace Periods.Realization.ArcLift

abbrev Pair := ℂ × ℂ

theorem local_inverse {f : Pair → Pair} {a : Pair} (hf : AnalyticAt ℂ f a)
    (h : Function.Injective (fderiv ℂ f a)) :
    ∃ g : Pair → Pair, AnalyticAt ℂ g (f a) ∧ g (f a) = a ∧
      (∀ᶠ y in 𝓝 (f a), f (g y) = y) ∧ ∀ᶠ x in 𝓝 a, g (f x) = x := by
  let l := (fderiv ℂ f a).toLinearMap
  let i : Pair ≃L[ℂ] Pair := (LinearEquiv.ofBijective l
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv
  have d : HasStrictFDerivAt f (i : Pair →L[ℂ] Pair) a := hf.hasStrictFDerivAt
  let U := d.toOpenPartialHomeomorph f
  refine ⟨U.symm,?_,d.localInverse_apply_image,d.eventually_right_inverse,d.eventually_left_inverse⟩
  obtain ⟨p,hp⟩ := hf
  have h₁ := hp.hasFDerivAt.unique d.hasFDerivAt
  have h₂ : p 1 = (continuousMultilinearCurryFin1 ℂ Pair Pair).symm i :=
    (continuousMultilinearCurryFin1 ℂ Pair Pair).eq_symm_apply.mpr h₁
  exact (U.hasFPowerSeriesAt_symm d.mem_toOpenPartialHomeomorph_source hp (i := i) h₂).analyticAt

theorem implicit_root {f : Pair → ℂ} {x v z : ℂ}
    (hf : AnalyticAt ℂ f (0,x)) (hz : f (0,x) = 0)
    (vertical : HasDerivAt (fun w => f (0,w)) z x) (hn : z ≠ 0)
    (first : HasDerivAt (fun t => f (t,x+t*v)) 0 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ g 0 = x ∧ HasDerivAt g v 0 ∧
      ∀ᶠ t in 𝓝 0, f (t,g t) = 0 := by
  let F : Pair → Pair := fun y => (y.1,f y)
  let a : Pair := (0,x)
  have an : AnalyticAt ℂ F a := ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).prod hf
  have at0 : F a = (0,0) := Prod.ext rfl hz
  have fst (y : Pair) : (fderiv ℂ F a y).1 = y.1 := by
    have e := an.differentiableAt.hasFDerivAt.fst.unique (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
    exact DFunLike.congr_fun e y
  have col : fderiv ℂ F a (0,1) = (0,z) := by
    have da : HasDerivAt (fun w : ℂ => ((0:ℂ),w)) (0,1) x :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (an.differentiableAt.hasFDerivAt.comp_hasDerivAt x da).unique
      ((hasDerivAt_const _ _).prodMk vertical)
  have inj : Function.Injective (fderiv ℂ F a) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    have k : y.1 = 0 := by rw [← fst,hy]; rfl
    have eq : y = y.2 • ((0,1) : Pair) := Prod.ext (by simp [k]) (by simp)
    have yy := congrArg (fderiv ℂ F a) eq
    rw [hy,map_smul,col] at yy
    have e : y.2 * z = 0 := congrArg Prod.snd yy.symm
    exact Prod.ext k ((mul_eq_zero.mp e).resolve_right hn)
  obtain ⟨g,hg,ga,rg,_⟩ := local_inverse an inj
  rw [at0] at hg ga rg
  let i : ℂ → Pair := fun t => (t,0)
  let w : ℂ → ℂ := fun t => (g (i t)).2
  have ia : AnalyticAt ℂ i 0 := analyticAt_id.prod analyticAt_const
  have ag : AnalyticAt ℂ (g ∘ i) 0 := hg.comp (f := i) ia
  have event : ∀ᶠ t in 𝓝 (0:ℂ), F (g (i t)) = i t :=
    ia.continuousAt.tendsto.eventually rg
  have ig : fderiv ℂ F a (1,v) = (1,0) := by
    let b : ℂ → Pair := fun t => (t,x+t*v)
    have ba : b 0 = a := by simp [a,b]
    have db : HasDerivAt b (1,v) 0 := by
      refine (hasDerivAt_id' _).prodMk ?_
      simpa using (((hasDerivAt_id' (0:ℂ)).mul_const v).const_add x)
    have h : HasFDerivAt F (fderiv ℂ F a) (b 0) := ba.symm ▸ an.differentiableAt.hasFDerivAt
    exact (h.comp_hasDerivAt 0 db).unique ((hasDerivAt_id' _).prodMk first)
  have dw : deriv (g ∘ i) 0 = (1,v) := by
    apply inj
    have eq : (g ∘ i) 0 = a := ga
    have df : HasFDerivAt F (fderiv ℂ F a) ((g ∘ i) 0) := by
      rw [eq]
      exact an.differentiableAt.hasFDerivAt
    rw [ig]
    have h : HasDerivAt (F ∘ g ∘ i) (1,0) 0 :=
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)).congr_of_eventuallyEq event
    exact (df.comp_hasDerivAt _ ag.differentiableAt.hasDerivAt).unique h
  refine ⟨w,((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp ag,congrArg Prod.snd ga,?_,?_⟩
  · have d := ag.differentiableAt.hasDerivAt
    rw [dw] at d
    exact (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt _ d
  · filter_upwards [event] with t ht
    have l : (g (i t)).1 = t := congrArg Prod.fst ht
    have r : f (g (i t)) = 0 := congrArg Prod.snd ht
    exact (congrArg f (show (t,w t) = g (i t) from Prod.ext l.symm rfl)).trans r

end Periods.Realization.ArcLift
