import Periods.WeightKernel
import Mathlib.LinearAlgebra.Projection

/-! # Diagonal blocks of automorphisms preserving two nested subspaces -/

noncomputable section
open Module
namespace Periods.Packet.Weights
variable {V : Type} [AddCommGroup V] [Module ℂ V] (w : Weights V)
local notation "E" => End ℂ V

def preserves (a : E) : Prop :=
  (∀ v ∈ w.W₁, a v ∈ w.W₁) ∧ (∀ v ∈ w.W₂, a v ∈ w.W₂)

theorem lower_left {x y : E} (hx : w.preserves x) (hy : y ∈ w.lower) : x*y ∈ w.lower :=
  ⟨fun v => hx.1 _ (hy.1 v),fun v hv => hx.2 _ (hy.2.1 v hv),
    fun v hv => by rw [Module.End.mul_apply,hy.2.2 v hv,map_zero]⟩

theorem lower_right {x y : E} (hx : x ∈ w.lower) (hy : w.preserves y) : x*y ∈ w.lower :=
  ⟨fun _ => hx.1 _,fun v hv => hx.2.1 _ (hy.1 v hv),fun v hv => hx.2.2 _ (hy.2 v hv)⟩

theorem inverse_preserves [FiniteDimensional ℂ V] (a : Eˣ) (ha : w.preserves a.val) :
    w.preserves (↑a⁻¹ : E) := by
  have back (W : Submodule ℂ V) (h : ∀ v ∈ W, a.val v ∈ W) :
      ∀ v ∈ W, (↑a⁻¹ : E) v ∈ W := by
    have left : ∀ u, (↑a⁻¹ : E) (a.val u) = u := fun u =>
      DFunLike.congr_fun a.inv_val u
    let f : W →ₗ[ℂ] W := a.val.restrict (fun {v} hv => h v hv)
    have inj : Function.Injective f := by
      intro u v hu
      have e : a.val u.val = a.val v.val := congrArg Subtype.val hu
      exact Subtype.ext ((left u.val).symm.trans ((congrArg (↑a⁻¹ : E) e).trans (left v.val)))
    intro v hv
    obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj ⟨v,hv⟩
    have e : a.val u.val = v := congrArg Subtype.val hu
    rw [← e,left]
    exact u.property
  exact ⟨back _ ha.1,back _ ha.2⟩

theorem normal [FiniteDimensional ℂ V] {a k : Eˣ} (ha : w.preserves a.val) (hk : k ∈ w.kernel) :
    a*k*a⁻¹ ∈ w.kernel := by
  change a.val*k.val*(↑a⁻¹ : E) - 1 ∈ w.lower
  rw [show a.val*k.val*(↑a⁻¹ : E) - 1 = a.val*(k.val-1)*(↑a⁻¹ : E) by
    rw [mul_sub,mul_one,sub_mul,Units.mul_inv]]
  exact w.lower_right (w.lower_left ha hk) (w.inverse_preserves a ha)

theorem same [FiniteDimensional ℂ V] (a b : Eˣ) (ha : w.preserves a.val)
    (h : b.val-a.val ∈ w.lower) : a⁻¹*b ∈ w.kernel := by
  change (↑a⁻¹ : E)*b.val - 1 ∈ w.lower
  have q := w.lower_left (w.inverse_preserves a ha) h
  rwa [mul_sub,Units.inv_mul] at q

/-- Retraction onto W₋₁ and a retraction of W₋₁ onto W₋₂, extended to V. -/
structure Split (w : Weights V) where
  p : E
  q : E
  to₁ : ∀ v, p v ∈ w.W₁
  id₁ : ∀ v ∈ w.W₁, p v = v
  to₂ : ∀ v, q v ∈ w.W₂
  id₂ : ∀ v ∈ w.W₂, q v = v

theorem split : Nonempty (Split w) := by
  obtain ⟨B,hB⟩ := exists_isCompl w.W₁
  obtain ⟨C,hC⟩ := exists_isCompl w.W₂
  exact ⟨⟨w.W₁.projection B hB,w.W₂.projection C hC,
    Submodule.projection_apply_mem hB,fun _ h => Submodule.projection_apply_of_mem_left hB h,
    Submodule.projection_apply_mem hC,fun _ h => Submodule.projection_apply_of_mem_left hC h⟩⟩

namespace Split
variable {w : Weights V} (s : Split w)

/-- The horizontal lift of the three successive quotient actions. -/
def diag (a : E) : E :=
  (1-s.p)*a*(1-s.p) + (1-s.q)*a*((1-s.q)*s.p) + s.q*a*(s.q*s.p)

theorem formula (a : E) (v : V) :
    s.diag a v = a (v-s.p v) - s.p (a (v-s.p v)) +
      (a (s.p v-s.q (s.p v)) - s.q (a (s.p v-s.q (s.p v)))) + s.q (a (s.q (s.p v))) := by
  simp only [diag,Module.End.mul_apply,LinearMap.add_apply,LinearMap.sub_apply,Module.End.one_apply]

theorem off (a : E) (h : w.preserves a) : a - s.diag a ∈ w.lower := by
  have e (v : V) : (a - s.diag a) v = s.p (a (v - s.p v)) + s.q (a (s.p v - s.q (s.p v))) := by
    rw [LinearMap.sub_apply,s.formula,s.id₂ _ (h.2 _ (s.to₂ _)),map_sub,map_sub]
    simp only [map_sub]
    abel
  refine ⟨fun v => ?_,fun v hv => ?_,fun v hv => ?_⟩
  · rw [e]
    exact w.W₁.add_mem (s.to₁ _) (w.nested (s.to₂ _))
  · rw [e,s.id₁ v hv,sub_self,map_zero,map_zero,zero_add]
    exact s.to₂ _
  · rw [e,s.id₁ v (w.nested hv),s.id₂ v hv]
    simp

theorem unit_diag [FiniteDimensional ℂ V] (a : Eˣ) (h : w.preserves a.val) :
    IsUnit (s.diag a.val) := by
  let x := (↑a⁻¹ : E) * (s.diag a.val - a.val)
  have hx : x ∈ w.lower := w.lower_left (w.inverse_preserves a h)
    (by rw [← neg_sub]; exact w.lower.neg_mem (s.off a.val h))
  have hc := w.cube hx
  have hv : IsUnit (1+x) :=
    ⟨⟨1+x,1-x+x*x,by rw [mul_add,mul_sub,mul_one,add_mul,add_mul,one_mul,one_mul,
      (NilpotentArc.cubic hc).1]; abel,by rw [mul_add,mul_one,add_mul,sub_mul,one_mul,hc]; abel⟩,rfl⟩
  have he : a.val*(1+x) = s.diag a.val := by
    unfold x
    rw [mul_add,mul_one,← mul_assoc,Units.mul_inv,one_mul,add_sub_cancel]
  exact he ▸ a.isUnit.mul hv

theorem compare [FiniteDimensional ℂ V] (j g : Eˣ) (hj : w.preserves j.val)
    (hg : w.preserves g.val) (eq : s.diag j.val = s.diag g.val) : j⁻¹*g ∈ w.kernel := by
  apply w.same _ _ hj
  have h := w.lower.sub_mem (s.off _ hg) (s.off _ hj)
  rwa [eq,sub_sub_sub_cancel_right] at h

end Split
end Periods.Packet.Weights
