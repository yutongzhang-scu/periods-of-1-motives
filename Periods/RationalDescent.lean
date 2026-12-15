import Periods.FixedScalars

/-! # Descent by induction on finite supports

Any invariant linear system with coordinates over ℂ is spanned by its
rational elements. The proof applies to polynomial ideal pieces of any
fixed degree as well as to the matrix tangent space.
-/
noncomputable section
namespace Periods.HodgeWords
open MvPolynomial
variable {V J : Type} [AddCommGroup V] [Module ℂ V]

theorem descend (W T : Submodule ℂ V) (c : J → V →ₗ[ℂ] ℂ)
    (conj : ∀ v ∈ W, ∀ e : Aut, ∃ w ∈ W, ∀ j, c j w = e (c j v))
    (rational : ∀ v ∈ W, (∀ j, ∃ a : ℚ, algebraMap ℚ ℂ a = c j v) → v ∈ T)
    (s : Finset J) (v : V) (hv : v ∈ W) (finite : ∀ j, j ∉ s → c j v = 0) : v ∈ T := by
  classical
  induction s using Finset.strongInductionOn generalizing v with
  | _ s ih =>
    by_cases zero : ∀ j, c j v = 0
    · exact rational v hv (fun j => ⟨0,by rw [zero,map_zero]⟩)
    push Not at zero
    obtain ⟨i,hi⟩ := zero
    have his : i ∈ s := by by_contra h; exact hi (finite _ h)
    let u := (c i v)⁻¹ • v
    have hu : u ∈ W := W.smul_mem _ hv
    have one : c i u = 1 := by simp [u,hi]
    have supp (j) (hj : j ∉ s) : c j u = 0 := by simp [u,finite j hj]
    suffices t : u ∈ T by simpa [u,smul_smul,hi] using T.smul_mem (c i v) t
    by_cases hh : ∀ j, ∀ e : Aut, e (c j u) = c j u
    · exact rational u hu (fun j => fixed_rational _ (hh j))
    push Not at hh
    obtain ⟨j,e,hj⟩ := hh
    obtain ⟨w,hw,eq⟩ := conj u hu e
    let z := w - u
    have hz : z ∈ W := W.sub_mem hw hu
    have off (l) (hl : l ∉ s) : c l z = 0 := by simp [z,eq,supp l hl]
    have hzi : c i z = 0 := by simp [z,eq,one]
    have hzj : c j z ≠ 0 := by simpa [z,eq,sub_eq_zero] using hj
    have hjs : j ∈ s := by by_contra h; exact hzj (off _ h)
    have tz : z ∈ T := by
      apply ih _ (Finset.erase_ssubset his) _ hz
      intro l hl
      by_cases h : l = i
      · exact h.symm ▸ hzi
      exact off l (fun hs => hl (Finset.mem_erase.mpr ⟨h,hs⟩))
    let b := c j u / c j z
    have tu : u - b • z ∈ T := by
      apply ih _ (Finset.erase_ssubset hjs) _ (W.sub_mem hu (W.smul_mem b hz))
      intro l hl
      by_cases h : l = j
      · subst l
        rw [map_sub,map_smul (c j) b z,smul_eq_mul,show b = c j u / c j z from rfl,div_mul_cancel₀ _ hzj,sub_self]
      have no : l ∉ s := fun hs => hl (Finset.mem_erase.mpr ⟨h,hs⟩)
      simp [off l no,supp l no]
    simpa only [sub_add_cancel] using T.add_mem tu (T.smul_mem b tz)

variable {m : Type} [Fintype m] [DecidableEq m]

def rationalPart (W : Submodule ℂ (Sq m)) : Submodule ℚ (Matrix m m ℚ) where
  carrier := {a | betti a ∈ W}
  zero_mem' := by simp [betti]
  add_mem' := by
    intro a b ha hb
    change betti (a+b) ∈ W
    have e : betti (a+b) = betti a + betti b := map_add (algebraMap ℚ ℂ).mapMatrix a b
    rw [e]
    exact W.add_mem ha hb
  smul_mem' := by
    intro c a ha
    change betti (c • a) ∈ W
    have e : betti (c • a) = (algebraMap ℚ ℂ c) • betti a :=
      Matrix.ext fun _ _ => map_mul (algebraMap ℚ ℂ) _ _
    rw [e]
    exact W.smul_mem _ ha

theorem matrix_descent (W : Submodule ℂ (Sq m)) (h : ∀ v ∈ W, ∀ e : Aut,
    e.toRingEquiv.toRingHom.mapMatrix v ∈ W) :
    Transport.complexify (rationalPart W) = W := by
  let c (p : m × m) : Sq m →ₗ[ℂ] ℂ := {
    toFun v := v p.1 p.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  intro v hv
  apply descend W _ c (fun u hu e => ⟨_,h u hu e,fun _ => rfl⟩) _ Finset.univ v hv (by simp)
  intro u hu hc
  choose a ha using hc
  let M : Matrix m m ℚ := Matrix.of fun i j => a (i,j)
  have t : betti M = u := Matrix.ext fun i j => ha (i,j)
  exact Submodule.subset_span ⟨M,show betti M ∈ W from t.symm ▸ hu,t⟩

end Periods.HodgeWords
