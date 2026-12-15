import Periods.OrderFlag

/-! # The ambient row, the saturated chain over ℂ and its quotient in §2

The ambient row does not use any equation of the moving group.
Only the intermediate subspace and the quotient use this group.
One tuple of polynomial multipliers, indexed by the monomials of
degree less than n, works at each step j ≤ n.
-/
noncomputable section
open Module MvPowerSeries
namespace Periods.Transport.PolynomialSpace
open MatrixLocus Graded Jets

variable {m : Type} {l j n d : ℕ} (I : Ideal (Pol m)) (w : Pol m →ₐ[ℂ] Series l)

abbrev Aux (m : Type) (d l n : ℕ) := Space m d × (indices l n → Space m d)

def row (d n : ℕ) : Aux m d l n →ₗ[ℂ] Series l where
  toFun p := w p.1.val + ∑ t, monomial t.val 1 * w (p.2 t).val
  map_add' := by
    intro p q
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Submodule.coe_add,map_add,mul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,Submodule.coe_smul,map_smul,
      mul_smul_comm,Finset.smul_sum,smul_add,RingHom.id_apply]

def P₁ (d l n : ℕ) : Submodule ℂ (Aux m d l n) where
  carrier := {p | ∀ t, p.2 t ∈ equations I d}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun {_ _} h k t => Submodule.add_mem _ (h t) (k t)
  smul_mem' := fun c _ h t => Submodule.smul_mem _ c (h t)

def projection (d l n : ℕ) : Aux m d l n →ₗ[ℂ] quotient I d :=
  (restrict I d).comp (LinearMap.fst _ _ _)

def P₀ (d l n : ℕ) := P₁ I d l n ⊓ (projection I d l n).ker

theorem chain : P₀ I d l n ≤ P₁ I d l n := inf_le_left

theorem chain_onto (d l n : ℕ) : (P₁ I d l n).map (projection I d l n) = ⊤ := by
  apply top_unique
  intro a _
  exact ⟨(lift I d a,0),fun _ => Submodule.zero_mem _,rep I a⟩

def ambientFlag (d n j : ℕ) : Submodule ℂ (Aux m d l n) :=
  ((read l j).comp (row w d n)).ker

theorem term_allowed (t : indices l n) (a : Space m d) (ha : a ∈ equations I d) :
    read l j (monomial t.val 1 * w a.val) ∈ allowed j w (gen I d) := by
  apply Submodule.subset_span
  exact ⟨⟨a,ha⟩,read l j (monomial t.val 1),read_mul (read_extend _) _⟩

def corrections (d n j : ℕ) : (indices l n → equations I d) →ₗ[ℂ] Jet l j where
  toFun p := read l j (∑ t, monomial t.val 1 * w (gen I d (p t)))
  map_add' := by
    intro a b
    simp only [Pi.add_apply,gen,Submodule.coe_add,map_add,mul_add,Finset.sum_add_distrib,map_sum]
  map_smul' := by
    intro c a
    simp only [Pi.smul_apply,gen,Submodule.coe_smul,map_smul,mul_smul_comm,Finset.smul_sum,map_sum,
      RingHom.id_apply]

theorem complete_multipliers (h : j ≤ n) :
    (corrections I w d n j).range = allowed j w (gen I d) := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩
    change read l j (∑ t, monomial t.val 1 * w (gen I d (p t))) ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ (fun t _ => term_allowed I w t _ (p t).property)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,v,rfl⟩
    let z : Series l := extend l j v
    let c := fun t : indices l n => coeff t.val z
    have expand : read l j (∑ t : indices l n, monomial t.val (c t)) = read l j z := by
      funext i
      let b : indices l n := ⟨i.val,Jets.mem.mpr ((Jets.mem.mp i.property).trans_le h)⟩
      change coeff i.val (∑ t : indices l n, monomial t.val (c t)) = coeff i.val z
      rw [map_sum,Finset.sum_eq_single b]
      · exact coeff_monomial_same _ _
      · intro t _ htb
        exact coeff_monomial_ne (fun e => htb (Subtype.ext e.symm)) _
      · simp
    refine ⟨fun t => c t • a,?_⟩
    change read l j (∑ t : indices l n, monomial t.val 1 * w (gen I d (c t • a))) =
      read l j (z * w (gen I d a))
    rw [← read_mul expand,Finset.sum_mul]
    apply congrArg
    apply Finset.sum_congr rfl
    intro t _
    have e : gen I d (c t • a) = c t • gen I d a := rfl
    rw [e,map_smul,mul_smul_comm,← smul_mul_assoc,← map_smul,smul_eq_mul,mul_one]

theorem induced (h : j ≤ n) (d : ℕ) :
    (P₁ I d l n ⊓ ambientFlag w d n j).map (projection I d l n) = flag I w d j := by
  apply le_antisymm
  · rintro _ ⟨⟨a,p⟩,⟨hp,hh⟩,rfl⟩
    apply (vanishes I w a).mpr
    have e : read l j (w a.val + ∑ t, monomial t.val 1 * w (p t).val) = 0 := hh
    rw [map_add,map_sum] at e
    exact ⟨_,Submodule.sum_mem _ (fun t _ => term_allowed I w t (p t) (hp t)),e⟩
  · intro a ha
    have h' := (vanishes I w (lift I d a) (j := j)).mp (by rw [rep]; exact ha)
    obtain ⟨v,hv,e⟩ := h'
    rw [← complete_multipliers I w h] at hv
    obtain ⟨p,rfl⟩ := hv
    refine ⟨(lift I d a,fun t => (p t).val),⟨fun t => (p t).property,?_⟩,rep I a⟩
    change read l j (w (lift I d a).val + ∑ t, monomial t.val 1 * w (gen I d (p t))) = 0
    rw [map_add]
    exact e

theorem evaluation_zero [DecidableEq m]
    (centered : ∀ a, constantCoeff (w a) = atMatrix (1 : Sq m) a)
    (idmem : ∀ a ∈ I, atMatrix 1 a = 0)
    (a : Space m d) (ha : restrict I d a ∈ flag I w d 1) :
    atMatrix 1 a.val = 0 := by
  rw [representative] at ha
  let zero : indices l 1 := ⟨0,by simp⟩
  have kill : ∀ v ∈ allowed 1 w (gen I d), v zero = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨b,p,rfl⟩ := hv
      change constantCoeff (extend l 1 p * w (gen I d b)) = 0
      rw [map_mul,centered,idmem (gen I d b) ((mem_eq I _).mp b.property),mul_zero]
    | zero => rfl
    | add a b _ _ h k => rw [Pi.add_apply,h,k,add_zero]
    | smul c a _ h => rw [Pi.smul_apply,h,smul_zero]
  rw [← centered]
  exact kill _ ha

end Periods.Transport.PolynomialSpace
