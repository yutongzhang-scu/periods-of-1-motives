import Periods.WeightSplitting
import Periods.AffineSplitting
import Periods.PacketAssembly

/-! # The auxiliary morphism in §5 from an affine action

It suffices to test a spanning family of invariant homomorphisms.
This allows the projector and the fixed lift to be chosen over ℂ. All
arithmetic tests are applied to the original generating maps only.
-/
noncomputable section
open Module
namespace Periods.Packet
variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]

def intertwines (A : Representation ℂ G U) (b : G → U) :
    Submodule ℂ (U × ℂ →ₗ[ℂ] U) where
  carrier := {T | ∀ g u t, T (A g u + t • b g,t) = A g (T (u,t))}
  zero_mem' := by intro g u t; simp
  add_mem' := by
    intro T S ht hs g u t
    rw [LinearMap.add_apply,LinearMap.add_apply,map_add,ht g,hs g]
  smul_mem' := by
    intro c T ht g u t
    rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,ht g]

theorem equivariant_span (A : End ℂ U) (b : U) (T : U × ℂ →ₗ[ℂ] U)
    (S : Set (U × ℂ →ₗ[ℂ] U)) (span : T ∈ Submodule.span ℂ S)
    (tests : ∀ f ∈ S, f (b,1) = A (f (0,1))) : T (b,1) = A (T (0,1)) := by
  induction span using Submodule.span_induction with
  | mem f hf => exact tests f hf
  | zero => simp
  | add f g _ _ hf hg => rw [LinearMap.add_apply,LinearMap.add_apply,map_add,hf,hg]
  | smul c f _ hf => rw [LinearMap.smul_apply,LinearMap.smul_apply,map_smul,hf]

theorem cocycle_conjugate (A : Representation ℂ G U) (b : G → U)
    (cocycle : ∀ g h, b (g*h) = A g (b h) + b g)
    (j k : G) (hk : A k = 1) : b (j*k*j⁻¹) = A j (b k) := by
  have t := cocycle (j*k*j⁻¹) j
  have e : j*k*j⁻¹*j = j*k := by group
  rw [e,cocycle j k,map_mul,map_mul,hk,mul_one,← map_mul,mul_inv_cancel,map_one,
    Module.End.one_apply,add_comm (b j)] at t
  exact (add_right_cancel t).symm

variable {m ι : Type} [Fintype m] [DecidableEq m]
local notation "EndV" => End ℂ (m → ℂ)
local notation "AutV" => (End ℂ (m → ℂ))ˣ

/-- The affine action induced on the auxiliary extension in a split
marking. The two semisimplicity inputs are the restrictions of
graded complete reducibility to the indicated representations. -/
structure Extension (J : Subgroup AutV) (w : Weights (m → ℂ)) (U : Type)
    [AddCommGroup U] [Module ℂ U] where
  π : EndV →ₗ[ℂ] U
  central : ∀ x ∈ w.lower, π x = 0 ↔ x ∈ w.central
  preserves : ∀ j ∈ J, w.preserves j.val
  A : Representation ℂ J U
  b : J → U
  cocycle : ∀ j k, b (j*k) = A j (b k) + b j
  kernel_linear : ∀ j : J, j.val ∈ w.kernel → A j = 1
  kernel_offset : ∀ j : J, j.val ∈ w.kernel → b j = Weights.adjacent π j.val
  red : A.IsSemisimpleRepresentation
  redExtension : ∀ R ∈ commutant A, (∀ k : J, k.val ∈ w.kernel → R (b k) = 0) →
    ∀ hc, (affine A (R ∘ b) hc).IsSemisimpleRepresentation

namespace Extension
open Transport
variable {J : Subgroup (End ℂ (m → ℂ))ˣ} {w : Weights (m → ℂ)}
  {Y : ι → Sq m} (e : Extension J w U)

omit [Fintype m] [DecidableEq m] in
theorem zero : w.central ≤ e.π.ker :=
  fun x h => (e.central x (w.sub h)).mpr h

theorem stable (mark : IsMarked J Y) (j : J) (u : U) (hu : u ∈ w.B₁ e.π J) :
    e.A j u ∈ w.B₁ e.π J := by
  obtain ⟨k,hk,hk',rfl⟩ := w.lifts e.π mark e.zero u hu
  let l : J := ⟨k,hk⟩
  have h := w.normal (e.preserves j.val j.property) hk'
  have t := cocycle_conjugate e.A e.b e.cocycle j l (e.kernel_linear _ hk')
  rw [e.kernel_offset l hk',e.kernel_offset _ h] at t
  rw [← t]
  exact w.image e.π mark e.zero _ (j*l*j⁻¹).property h

theorem equivariant (mark : IsMarked J Y) :
    ∃ R : End ℂ U, ∃ c : U, R.ker = w.B₁ e.π J ∧
      auxMap R c ∈ intertwines e.A e.b := by
  obtain ⟨R,hR,hz,hs⟩ := split_subspace _ e.red _ (e.stable mark)
  have ker := (projection R _ hz hs).2
  have kill : ∀ k : J, k.val ∈ w.kernel → R (e.b k) = 0 := by
    intro k hk
    rw [e.kernel_offset k hk]
    exact hz _ (w.image e.π mark e.zero _ k.property hk)
  have hc : ∀ i j, R (e.b (i*j)) = e.A i (R (e.b j)) + R (e.b i) := by
    intro i j
    rw [e.cocycle,map_add]
    exact congrArg (· + R (e.b i)) (DFunLike.congr_fun (hR i).symm (e.b j))
  obtain ⟨c,hc'⟩ := split_translation _ _ _ R hs hc (e.redExtension R hR kill hc)
  exact ⟨R,c,ker,fun j => aux_equivariant R (e.A j) c (e.b j) _ ker (hR j).symm (hc' j)⟩

variable {K α C : ℝ} {g : (End ℂ (m → ℂ))ˣ}

/-- Coordinate tests for the induced comparison at the original lift
of 1 in the auxiliary extension. -/
structure Comparison (e : Extension J w U) (g : AutV) (K α C : ℝ) where
  A : End ℂ U
  b : U
  action : ∀ j : J, j.val⁻¹*g ∈ w.kernel → A = e.A j ∧
    b = e.A j (Weights.adjacent e.π (j.val⁻¹*g)) + e.b j
  family : Set (U × ℂ →ₗ[ℂ] U)
  spans : Submodule.span ℂ family = intertwines e.A e.b
  tests : ∀ f ∈ family, Tests K α C (f (b,1)) (A (f (0,1)))

theorem remove (mark : IsMarked J Y) (q : Comparison e g K α C) (h : Exact K α C)
    (j : J) (hj : j.val⁻¹*g ∈ w.kernel) :
    ∃ a ∈ J, ∃ d ∈ w.last, g = a*d := by
  obtain ⟨R,c,ker,eq⟩ := e.equivariant mark
  have test := equivariant_span q.A q.b (auxMap R c) q.family (q.spans.symm ▸ eq)
    (fun f hf => (q.tests f hf).equal h)
  obtain ⟨a,b⟩ := q.action j hj
  rw [a,b] at test
  have d := eq j (Weights.adjacent e.π (j.val⁻¹*g)) 1
  rw [one_smul,test] at d
  have inj : Function.Injective (e.A j) := by
    intro x y hxy
    have h' := congrArg (e.A j⁻¹) hxy
    change (e.A j⁻¹ * e.A j) x = (e.A j⁻¹ * e.A j) y at h'
    rwa [← map_mul,inv_mul_cancel,map_one] at h'
  apply mod_central J w.kernel w.last (Weights.adjacent e.π)
    (w.additive e.π e.zero) (fun a ha => e.central _ ha) g j.val j.property hj R c
  · rw [ker]
    exact w.lifts e.π mark e.zero
  · exact inj d.symm

end Extension
end Periods.Packet
