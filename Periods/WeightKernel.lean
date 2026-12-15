import Periods.NilpotentArc

/-! # The weight kernel and its adjacent linear image

The extreme block is the subspace of maps V/W₋₁ → W₋₂. Products of two
strictly lowering maps land there. The computations work for zero steps. -/

noncomputable section
open Module
namespace Periods.Packet
variable {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]

structure Weights (V : Type) [AddCommGroup V] [Module ℂ V] where
  W₁ : Submodule ℂ V
  W₂ : Submodule ℂ V
  nested : W₂ ≤ W₁

namespace Weights
local notation "E" => End ℂ V
variable (w : Weights V)

def lower : Submodule ℂ E where
  carrier := {x | (∀ v, x v ∈ w.W₁) ∧ (∀ v ∈ w.W₁, x v ∈ w.W₂) ∧ (∀ v ∈ w.W₂, x v = 0)}
  zero_mem' := ⟨fun _ => w.W₁.zero_mem,fun _ _ => w.W₂.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨fun v => w.W₁.add_mem (ha.1 _) (hb.1 _),
      fun v hv => w.W₂.add_mem (ha.2.1 v hv) (hb.2.1 v hv),
      fun v hv => by simp [ha.2.2 v hv,hb.2.2 v hv]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨fun v => w.W₁.smul_mem c (ha.1 v),
      fun v hv => w.W₂.smul_mem c (ha.2.1 v hv),fun v hv => by simp [ha.2.2 v hv]⟩

abbrev central : Submodule ℂ E := LastBlock.central w.W₁ w.W₂

theorem sub : w.central ≤ w.lower := by
  intro a h
  exact ⟨fun v => w.nested (h.1 v),fun v hv => by rw [h.2 v hv]; exact w.W₂.zero_mem,
    fun v hv => h.2 v (w.nested hv)⟩

theorem product {x y : E} (hx : x ∈ w.lower) (hy : y ∈ w.lower) : x*y ∈ w.central :=
  ⟨fun v => hx.2.1 _ (hy.1 v),fun v hv => hx.2.2 _ (hy.2.1 v hv)⟩

theorem cube {x : E} (hx : x ∈ w.lower) : x*x*x = 0 :=
  LinearMap.ext fun v => (w.product hx hx).2 _ (hx.1 v)

theorem delta (a b : Eˣ) : (↑(a*b) : E) - 1 =
    (a.val - 1) + (b.val - 1) + (a.val - 1) * (b.val - 1) := by
  rw [Units.val_mul,sub_mul,mul_sub,one_mul,mul_one]
  abel

theorem inv_delta (a : Eˣ) (h : a.val - 1 ∈ w.lower) :
    (↑a⁻¹ : E) - 1 = -(a.val-1) + (a.val-1)*(a.val-1) := by
  let x := a.val - 1
  have hz := w.cube h
  have e : (1 + (-x + x*x))*a.val = 1 := by
    have ha : a.val = 1+x := by unfold x; abel
    rw [ha,mul_add,mul_one,add_mul,add_mul,neg_mul,one_mul,show x*x*x = 0 from hz]
    abel
  have i : 1 + (-x+x*x) = (↑a⁻¹ : E) := by
    calc
      _ = (1 + (-x+x*x)) * a.val * (↑a⁻¹ : E) := by rw [mul_assoc,Units.mul_inv,mul_one]
      _ = _ := by rw [e,one_mul]
  rw [← i]
  unfold x
  abel

def kernel : Subgroup Eˣ where
  carrier := {a | a.val - 1 ∈ w.lower}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (↑(a*b) : E) - 1 ∈ w.lower
    rw [delta]
    exact w.lower.add_mem (w.lower.add_mem ha hb) (w.sub (w.product ha hb))
  inv_mem' := by
    intro a ha
    change (↑a⁻¹ : E) - 1 ∈ w.lower
    rw [w.inv_delta _ ha]
    exact w.lower.add_mem (w.lower.neg_mem ha) (w.sub (w.product ha ha))

def last : Subgroup Eˣ where
  carrier := {a | a.val - 1 ∈ w.central}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (↑(a*b) : E) - 1 ∈ w.central
    rw [delta]
    exact w.central.add_mem (w.central.add_mem ha hb) (w.product (w.sub ha) (w.sub hb))
  inv_mem' := by
    intro a ha
    change (↑a⁻¹ : E) - 1 ∈ w.central
    rw [w.inv_delta _ (w.sub ha)]
    exact w.central.add_mem (w.central.neg_mem ha) (w.product (w.sub ha) (w.sub ha))

def adjacent (π : E →ₗ[ℂ] U) (a : Eˣ) := π (a.val - 1)
theorem additive (π : E →ₗ[ℂ] U) (zero : w.central ≤ π.ker)
    (a : Eˣ) (ha : a ∈ w.kernel) (b : Eˣ) (hb : b ∈ w.kernel) :
    adjacent π (a*b) = adjacent π a + adjacent π b := by
  unfold adjacent
  rw [delta,map_add,map_add,LinearMap.mem_ker.mp (zero (w.product ha hb)),add_zero]

open NilpotentArc Transport
variable {m ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}
variable (p : Weights (m → ℂ)) (π : (End ℂ (m → ℂ)) →ₗ[ℂ] U) {J : Subgroup (End ℂ (m → ℂ))ˣ}

def lie (J : Subgroup ((End ℂ (m → ℂ)))ˣ) :=
  (MatrixLocus.tangent (groupRelations J)).comap LinearMap.toMatrix'.toLinearMap

def B₁ (p : Weights (m → ℂ)) (π : End ℂ (m → ℂ) →ₗ[ℂ] U) (J : Subgroup ((End ℂ (m → ℂ)))ˣ) := (p.lower ⊓ lie J).map π

theorem lifts (mark : IsMarked J Y) (zero : p.central ≤ π.ker) (b : U) (hb : b ∈ p.B₁ π J) :
    ∃ a ∈ J, a ∈ p.kernel ∧ adjacent π a = b := by
  obtain ⟨x,⟨hx,ht⟩,rfl⟩ := hb
  have h : LinearMap.toMatrix' x ∈ MatrixLocus.tangent (groupRelations J) := ht
  rw [mark.relations] at h
  have hc := p.cube hx
  have hc' := congrArg LinearMap.toMatrix' hc
  rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,map_zero] at hc'
  let a := unit x hc 1
  have e : a.val = 1+x+(2:ℂ)⁻¹ • (x*x) := by simp [a,unit,arc]
  have e' : a.val - 1 = x+(2:ℂ)⁻¹ • (x*x) := by rw [e]; abel
  have h2 := p.product hx hx
  refine ⟨a,?_,?_,?_⟩
  · rw [mark.1,marked_mem,e,map_add,map_add,map_smul,LinearMap.toMatrix'_mul,LinearMap.toMatrix'_one]
    simpa only [arc,one_mul,one_smul] using integrate hc' h 1
  · change a.val - 1 ∈ p.lower
    rw [e']
    exact p.lower.add_mem hx (p.lower.smul_mem _ (p.sub h2))
  · rw [adjacent,e',map_add,map_smul,LinearMap.mem_ker.mp (zero h2),smul_zero,add_zero]

theorem image (mark : IsMarked J Y) (zero : p.central ≤ π.ker)
    (a : ((End ℂ (m → ℂ)))ˣ) (ha : a ∈ J) (hk : a ∈ p.kernel) : adjacent π a ∈ p.B₁ π J := by
  let x := a.val - 1
  have hx : x ∈ p.lower := hk
  have h2 := p.product hx hx
  refine ⟨logTerm x,⟨p.lower.sub_mem hx (p.lower.smul_mem _ (p.sub h2)),?_⟩,?_⟩
  · change LinearMap.toMatrix' (logTerm x) ∈ MatrixLocus.tangent (groupRelations J)
    rw [mark.relations,logTerm,map_sub,map_smul,LinearMap.toMatrix'_mul]
    have h3 := congrArg LinearMap.toMatrix' (p.cube hx)
    rw [LinearMap.toMatrix'_mul,LinearMap.toMatrix'_mul,map_zero] at h3
    apply logarithm h3
    have e : 1+x = a.val := by unfold x; abel
    rw [← LinearMap.toMatrix'_one,← map_add,e]
    rwa [mark.1,marked_mem] at ha
  · rw [logTerm,map_sub,map_smul,LinearMap.mem_ker.mp (zero h2),smul_zero,sub_zero]
    rfl

end Weights
end Periods.Packet
