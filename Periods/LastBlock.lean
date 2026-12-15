import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Lemma 5.2. Recovering the lattice-to-torus block

W₂ ⊆ W₁ represents W₋₂ ⊆ W₋₁. The space 𝔡 is defined by factorization
through V/W₁ with image in W₂. No splitting, choice of basis, or positive
dimension is required. The solution is unique only modulo 𝔧.
-/

noncomputable section
open Module
namespace Periods.LastBlock

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "𝔤" => End ℂ V

/-- Endomorphisms factoring through the lattice with image in the torus. -/
def central (W₁ W₂ : Submodule ℂ V) : Submodule ℂ 𝔤 where
  carrier := {a | (∀ v, a v ∈ W₂) ∧ (∀ v ∈ W₁, a v = 0)}
  zero_mem' := ⟨fun _ => W₂.zero_mem, fun _ _ => rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨fun v => W₂.add_mem (ha v) (hb v), ?_⟩
    intro v hv
    simp [ha' v hv, hb' v hv]
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨fun v => W₂.smul_mem c (ha v), ?_⟩
    intro v hv
    simp [ha' v hv]

/-- Lie algebra data and the conjugate Z of the infinitesimal cocharacter.
The last three fields are the two Hodge indices and the two extreme weights. -/
structure Setup (V : Type) [AddCommGroup V] [Module ℂ V] where
  W₁ : Submodule ℂ V
  W₂ : Submodule ℂ V
  nested : W₂ ≤ W₁
  J : Submodule ℂ (End ℂ V)
  bracket : ∀ A ∈ J, ∀ B ∈ J, A * B - B * A ∈ J
  stable₁ : ∀ A ∈ J, ∀ v ∈ W₁, A v ∈ W₁
  stable₂ : ∀ A ∈ J, ∀ v ∈ W₂, A v ∈ W₂
  Z : End ℂ V
  mem : Z ∈ J
  indices : ∀ v, Z (Z v) = -(Z v)
  lattice : ∀ v, Z v ∈ W₁
  torus : ∀ v ∈ W₂, Z v = -v

namespace Setup
variable (s : Setup V)

abbrev d : Submodule ℂ 𝔤 := central s.W₁ s.W₂

/-- The annihilator detects membership in the Lie subspace. This is the
linear-algebra step used after the packet exactness argument shows that all
small functionals vanishing on `J` also vanish on the recovered block. -/
theorem mem_of_annihilator_vanishes {a : 𝔤}
    (h : ∀ φ : Module.Dual ℂ 𝔤, φ ∈ s.J.dualAnnihilator → φ a = 0) :
    a ∈ s.J :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff s.J a).mp h

theorem square_zero {a b : 𝔤} (ha : a ∈ s.d) (hb : b ∈ s.d) : a * b = 0 :=
  LinearMap.ext fun v => ha.2 _ (s.nested (hb.1 v))

theorem central_Z {a : 𝔤} (ha : a ∈ s.d) : a * s.Z = 0 :=
  LinearMap.ext fun v => ha.2 _ (s.lattice v)

theorem Z_central {a : 𝔤} (ha : a ∈ s.d) : s.Z * a = -a :=
  LinearMap.ext fun v => s.torus _ (ha.1 v)

/-- Expanding the conjugation gives the sign of the recovered class. -/
theorem conjugate {a : 𝔤} (ha : a ∈ s.d) :
    (1 - a) * s.Z * (1 + a) = s.Z - a := by
  rw [sub_mul, s.central_Z ha, one_mul, sub_zero, mul_add, s.Z_central ha, mul_one,
    sub_eq_add_neg]

/-- The unipotent element is a unit even if one of the two blocks is empty. -/
def unipotent (a : 𝔤) (ha : a ∈ s.d) : 𝔤ˣ where
  val := 1 + a
  inv := 1 - a
  val_inv := by rw [add_mul, one_mul, mul_sub, s.square_zero ha ha, mul_one]; abel
  inv_val := by rw [sub_mul, one_mul, mul_add, s.square_zero ha ha, mul_one]; abel

/-- The linear system labelled linsys in the source. -/
def Solves (F : Submodule ℂ V) (X : 𝔤) : Prop :=
  X ∈ s.J ⊔ s.d ∧ (∀ v ∈ F, X v = 0) ∧ ∀ v, X v + v ∈ F

theorem canonical {a : 𝔤} (ha : a ∈ s.d) :
    s.Solves (LinearMap.ker (s.Z - a)) (s.Z - a) := by
  refine ⟨Submodule.sub_mem _ ((show s.J ≤ s.J ⊔ s.d from le_sup_left) s.mem)
    ((show s.d ≤ s.J ⊔ s.d from le_sup_right) ha), fun _ h => h, ?_⟩
  intro v
  rw [LinearMap.mem_ker, map_add, LinearMap.sub_apply, LinearMap.sub_apply,
    map_sub, map_sub, s.indices, s.torus _ (ha.1 v),
    ha.2 _ (s.lattice v), ha.2 _ (s.nested (ha.1 v))]
  abel

/-- The Hodge step `ker(Z-a)` meets the toric weight `-2` part trivially.
This is one of the two filtration facts used in the proof of Lemma 5.2. -/
theorem kernel_inf_W₂_eq_bot {a : 𝔤} (ha : a ∈ s.d) :
    LinearMap.ker (s.Z - a) ⊓ s.W₂ = ⊥ := by
  apply le_antisymm
  · intro v hv
    change v = 0
    have hker : (s.Z - a) v = 0 := hv.1
    change s.Z v - a v = 0 at hker
    have ha0 : a v = 0 := ha.2 v (s.nested hv.2)
    rw [ha0, sub_zero, s.torus v hv.2] at hker
    exact (neg_eq_zero.mp hker)
  · exact bot_le

/-- The Hodge step `ker(Z-a)` surjects onto the weight-zero quotient,
expressed as the complementary-sum identity with `W₁`. -/
theorem sup_W₁_kernel_eq_top {a : 𝔤} (ha : a ∈ s.d) :
    s.W₁ ⊔ LinearMap.ker (s.Z - a) = ⊤ := by
  apply top_unique
  intro v hv
  let z : V := v + s.Z v
  have hz : s.Z z = 0 := by
    dsimp [z]
    rw [map_add, s.indices]
    abel
  let f : V := (1 - a) z
  have hf : f ∈ LinearMap.ker (s.Z - a) := by
    change (s.Z - a) ((1 - a) z) = 0
    rw [← s.conjugate ha]
    change ((1 - a) * s.Z * (1 + a) * (1 - a)) z = 0
    have hunit : (1 + a) * (1 - a) = 1 := by
      change ((s.unipotent a ha).val * (s.unipotent a ha).inv) = 1
      exact (s.unipotent a ha).val_inv
    calc
      ((1 - a) * s.Z * (1 + a) * (1 - a)) z =
          ((1 - a) * s.Z * ((1 + a) * (1 - a))) z := by rw [← mul_assoc]
      _ = ((1 - a) * s.Z) z := by rw [hunit, mul_one]
      _ = (1 - a) (s.Z z) := by rw [Module.End.mul_apply]
      _ = 0 := by rw [hz, map_zero]
  have hdiff : v - f = -s.Z v + a z := by
    dsimp [f, z]
    simp only [map_add]
    abel
  have hmem : v - f ∈ s.W₁ := by
    rw [hdiff]
    exact s.W₁.add_mem (s.W₁.neg_mem (s.lattice v)) (s.nested (ha.1 z))
  apply Submodule.mem_sup.mpr
  exact ⟨v - f, hmem, f, hf, by dsimp [f]; abel⟩

/-- ad Z acts by −1 on (𝔧 + 𝔡) / 𝔧. -/
theorem ad_mod {B : 𝔤} (hB : B ∈ s.J ⊔ s.d) :
    s.Z * B - B * s.Z + B ∈ s.J := by
  obtain ⟨A, hA, b, hb, rfl⟩ := Submodule.mem_sup.mp hB
  rw [mul_add, add_mul, s.Z_central hb, s.central_Z hb]
  convert s.J.add_mem (s.bracket _ s.mem _ hA) hA using 1
  abel

theorem stable {B : 𝔤} (hB : B ∈ s.J ⊔ s.d) :
    (∀ v ∈ s.W₁, B v ∈ s.W₁) ∧ (∀ v ∈ s.W₂, B v ∈ s.W₂) := by
  obtain ⟨A, hA, b, hb, rfl⟩ := Submodule.mem_sup.mp hB
  exact ⟨fun v hv => s.W₁.add_mem (s.stable₁ A hA v hv) (s.nested (hb.1 v)),
    fun v hv => s.W₂.add_mem (s.stable₂ A hA v hv) (hb.1 v)⟩

/-- For B = X − X₀ we have X₀B = 0 and BX₀ = −B. The two outer
weights eliminate aB and Ba. Hence ad Z acts by +1 on B. -/
theorem difference_mem {a X : 𝔤} (ha : a ∈ s.d)
    (hX : s.Solves (LinearMap.ker (s.Z - a)) X) :
    X - (s.Z - a) ∈ s.J := by
  let X₀ := s.Z - a
  let B := X - X₀
  have h₀ := s.canonical ha
  have hB : B ∈ s.J ⊔ s.d := Submodule.sub_mem _ hX.1 h₀.1
  have im (v : V) : X₀ (B v) = 0 := by
    have hv := (LinearMap.ker (s.Z - a)).sub_mem (hX.2.2 v) (h₀.2.2 v)
    rw [add_sub_add_right_eq_sub] at hv
    exact hv
  have on (v : V) : B (X₀ v) = -B v := by
    have hz : B (X₀ v + v) = 0 := sub_eq_zero.mpr
      ((hX.2.1 _ (h₀.2.2 v)).trans (h₀.2.1 _ (h₀.2.2 v)).symm)
    rw [map_add] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have aB : a * B = 0 := by
    ext v
    have hv : X₀ v ∈ s.W₁ := s.W₁.sub_mem (s.lattice v) (s.nested (ha.1 v))
    have hneg := (s.stable hB).1 _ hv
    rw [on] at hneg
    exact ha.2 _ (s.W₁.neg_mem_iff.mp hneg)
  have Ba : B * a = 0 := by
    ext v
    have hv := (s.stable hB).2 _ (ha.1 v)
    have hz := im (a v)
    change s.Z (B (a v)) - a (B (a v)) = 0 at hz
    rw [s.torus _ hv, ha.2 _ (s.nested hv), sub_zero, neg_eq_zero] at hz
    exact hz
  have hleft : X₀ * B = 0 := LinearMap.ext im
  have hright : B * X₀ = -B := LinearMap.ext on
  have hZ : s.Z = X₀ + a := (sub_add_cancel s.Z a).symm
  have h := s.ad_mod hB
  rw [hZ, add_mul, mul_add, aB, Ba, hleft, hright, add_zero, add_zero,
    zero_sub, neg_neg, ← two_smul ℂ] at h
  exact (s.J.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp h

/-- Lemma 5.2, in the coordinates of Z. -/
theorem last_block {a : 𝔤} (ha : a ∈ s.d) {F : Submodule ℂ V}
    (hF : F = LinearMap.ker (s.Z - a)) :
    (∃ X, s.Solves F X) ∧ ∀ X, s.Solves F X → X + a ∈ s.J := by
  subst F
  refine ⟨⟨_, s.canonical ha⟩, fun X hX => ?_⟩
  convert s.J.add_mem (s.difference_mem ha hX) s.mem using 1
  abel

/-- Return to the original marking. The Hodge step is pulled back
by g = j(1+a), and Z = j⁻¹Yj. -/
theorem pullback {a : 𝔤} (ha : a ∈ s.d) (j : 𝔤ˣ) (Y : 𝔤)
    (hZ : (↑j⁻¹ : 𝔤) * Y * ↑j = s.Z) :
    (LinearMap.ker Y).comap (↑(j * s.unipotent a ha) : 𝔤) =
      LinearMap.ker (s.Z - a) := by
  let g := j * s.unipotent a ha
  have he : (↑g⁻¹ : 𝔤) * Y * ↑g = s.Z - a := by
    change ((1 - a) * (↑j⁻¹ : 𝔤)) * Y * (↑j * (1 + a)) = _
    rw [mul_assoc (1-a), ← mul_assoc, ← mul_assoc, mul_assoc (1-a),
      mul_assoc (1-a), hZ, s.conjugate ha]
  rw [← he]
  ext v
  change Y ((↑g : 𝔤) v) = 0 ↔ (↑g⁻¹ : 𝔤) (Y ((↑g : 𝔤) v)) = 0
  constructor
  · intro h
    rw [h, map_zero]
  · intro h
    have e := congrArg (↑g : 𝔤) h
    rwa [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply, map_zero] at e

theorem lemma_5_2 {a : 𝔤} (ha : a ∈ s.d) (j : 𝔤ˣ) (Y : 𝔤)
    (hZ : (↑j⁻¹ : 𝔤) * Y * ↑j = s.Z) :
    let F := (LinearMap.ker Y).comap (↑(j * s.unipotent a ha) : 𝔤)
    (∃ X, s.Solves F X) ∧ ∀ X, s.Solves F X → X + a ∈ s.J :=
  s.last_block ha (s.pullback ha j Y hZ)

end Setup
end Periods.LastBlock

