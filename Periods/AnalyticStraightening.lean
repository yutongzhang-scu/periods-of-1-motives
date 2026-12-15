import Periods.AnalyticArcTest

/-! # A chart for the zero set of a finite analytic system

We use the inverse function theorem on the map obtained by retaining
the linear coordinates along the kernel and replacing the remaining
ones by independent equations. The arc test proves that all other
equations vanish on the resulting manifold germ.
-/
noncomputable section
open Filter Topology
namespace Periods.Realization.ArcLift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {ι : Type} [Fintype ι]

theorem split {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] (d : E →L[ℂ] H) :
    ∃ (r : E →L[ℂ] d.ker) (j : H →L[ℂ] E),
      (∀ v : d.ker, r v = v) ∧ ∀ u, (r u).val + j (d u) = u := by
  let D := d.toLinearMap
  obtain ⟨Q,hQ⟩ := D.range.exists_isCompl
  obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    D.range_rangeRestrict
  let J := l.comp (D.range.projectionOnto Q hQ)
  have dj (u : E) : d (J (d u)) = d u := by
    have e : J (d u) = l (D.rangeRestrict u) :=
      congrArg l (Submodule.projectionOnto_apply_left hQ (D.rangeRestrict u))
    rw [e]
    exact congrArg Subtype.val (DFunLike.congr_fun hl (D.rangeRestrict u))
  let R := (LinearMap.id - J.comp D).codRestrict d.ker
    (fun u => by
      change d (u - J (d u)) = 0
      rw [map_sub,dj,sub_self])
  refine ⟨R.toContinuousLinearMap,J.toContinuousLinearMap,fun v => ?_,fun u => ?_⟩
  · apply Subtype.ext
    change (v : E) - J (d v) = v
    rw [show d v = 0 from v.property,map_zero,sub_zero]
  · exact sub_add_cancel u (J (d u))

theorem analytic_inverse {f : E → E} {x : E} (h : AnalyticAt ℂ f x)
    (d : HasFDerivAt f (ContinuousLinearMap.id ℂ E) x) (b : f x = 0) :
    ∃ g : E → E, AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (∀ᶠ y in 𝓝 0, f (g y) = y) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) := by
  let i := ContinuousLinearEquiv.refl ℂ E
  have s : HasStrictFDerivAt f (i : E →L[ℂ] E) x := by
    have t := h.hasStrictFDerivAt
    rw [d.fderiv] at t
    exact t
  let U := s.toOpenPartialHomeomorph f
  rw [← b]
  refine ⟨U.symm,?_,s.localInverse_apply_image,s.eventually_right_inverse,s.eventually_left_inverse⟩
  obtain ⟨p,hp⟩ := h
  have e : p 1 = (continuousMultilinearCurryFin1 ℂ E E).symm i :=
    (continuousMultilinearCurryFin1 ℂ E E).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique s.hasFDerivAt)
  exact (U.hasFPowerSeriesAt_symm s.mem_toOpenPartialHomeomorph_source hp (i := i) e).analyticAt

theorem straighten {f : E → ι → ℂ} {x : E} (hf : AnalyticAt ℂ f x) (hx : f x = 0)
    (arcs : ∀ v, fderiv ℂ f x v = 0 → ∃ a : ℂ → E, a 0 = x ∧ HasDerivAt a v 0 ∧
      ∀ᶠ z in 𝓝 0, f (a z) = 0) :
    ∃ (t : (fderiv ℂ f x).ker → E) (read : E → (fderiv ℂ f x).ker),
      t 0 = x ∧ AnalyticAt ℂ t 0 ∧ AnalyticAt ℂ read x ∧
      (read ∘ t =ᶠ[𝓝 0] id) ∧ (∀ᶠ v in 𝓝 0, f (t v) = 0) ∧
      (∀ᶠ y in 𝓝 x, f y = 0 → t (read y) = y) := by
  let d := fderiv ℂ f x
  obtain ⟨r,j,ri,rj⟩ := split d
  let i := d.ker.subtypeL
  let read : E → d.ker := fun y => r (y-x)
  let F : E → E := fun y => i (read y) + j (f y)
  have ar : AnalyticAt ℂ read x :=
    (r.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have dr : HasFDerivAt read r x :=
    r.hasFDerivAt.comp _ ((hasFDerivAt_id (𝕜 := ℂ) x).sub_const x)
  have af : AnalyticAt ℂ F x := ((i.analyticAt _).comp ar).add ((j.analyticAt _).comp hf)
  have df : HasFDerivAt F (ContinuousLinearMap.id ℂ E) x := by
    have e : i.comp r + j.comp d = ContinuousLinearMap.id ℂ E :=
      ContinuousLinearMap.ext rj
    rw [← e]
    exact (i.hasFDerivAt.comp x dr).add (j.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt)
  have center : read x = 0 := by simp [read]
  have zero (y : E) (h : f y = 0) : F y = i (read y) := by simp [F,h]
  obtain ⟨g,ag,gx,fg,gf⟩ := analytic_inverse af df (by rw [zero x hx,center,map_zero])
  let t := g ∘ i
  have at0 : t 0 = x := by simp [t,gx]
  have atg : AnalyticAt ℂ t 0 := by
    have a : AnalyticAt ℂ g (i 0) := by rw [map_zero]; exact ag
    exact a.comp (i.analyticAt _)
  have right : ∀ᶠ y in 𝓝 x, f y = 0 → t (read y) = y := by
    filter_upwards [gf] with y hy h
    rw [zero y h] at hy
    exact hy
  have locus : ∀ᶠ v in 𝓝 (0 : d.ker), f (t v) = 0 := by
    have a : AnalyticAt ℂ f (t 0) := by rw [at0]; exact hf
    have b := a.comp atg
    have each (k : ι) : ∀ᶠ v in 𝓝 (0 : d.ker), f (t v) k = 0 := by
      apply arc_test (((ContinuousLinearMap.proj k : (ι → ℂ) →L[ℂ] ℂ).analyticAt _).comp b)
      intro v
      obtain ⟨a,base,da,ha⟩ := arcs v v.property
      have h : HasFDerivAt read r (a 0) := by rw [base]; exact dr
      have u := h.comp_hasDerivAt 0 da
      rw [ri] at u
      refine ⟨read ∘ a,by rw [Function.comp_apply,base,center],u,?_⟩
      have tend : Tendsto a (𝓝 0) (𝓝 x) := by rw [← base]; exact da.continuousAt.tendsto
      filter_upwards [tend.eventually right,ha] with z h hz
      change f (t (read (a z))) k = 0
      rw [h hz,hz]
      rfl
    filter_upwards [eventually_all.mpr each] with v hv using funext hv
  refine ⟨t,read,at0,atg,ar,?_,locus,right⟩
  have tend : Tendsto i (𝓝 0) (𝓝 0) := by
    simpa using (i.continuous.tendsto 0)
  filter_upwards [locus,tend.eventually fg] with v hv he
  apply Subtype.ext
  exact (zero (t v) hv).symm.trans he

end Periods.Realization.ArcLift
