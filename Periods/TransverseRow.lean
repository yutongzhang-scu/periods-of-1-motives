import Periods.AuxiliaryFlag

/-! # The ambient jet filtration in the active frame (§2)

Centered monomials with constant polynomial entries split the row on
every truncation. Differentiated rows define a transverse flag by the
Leibniz rule. The latter argument is expressed over the differential
field of the base and works for any horizontal frame. -/

noncomputable section
open Module MvPowerSeries
namespace Periods.Transport.PolynomialSpace
open MatrixLocus Graded Jets
variable {m : Type} {l j n d : ℕ} (w : Pol m →ₐ[ℂ] Series l)

def constantEntry (d : ℕ) (z : ℂ) : Space m d :=
  ⟨MvPolynomial.C z,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp)⟩

theorem realizes (d : ℕ) (t : indices l n) (z : ℂ) :
    monomial t.val 1 * w (constantEntry (m := m) d z).val = monomial t.val z := by
  have h : w (constantEntry d z).val = z • (1 : Series l) := by
    change w (algebraMap ℂ (Pol m) z) = _
    rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one]
  rw [h,mul_smul_comm,mul_one,← map_smul,smul_eq_mul,mul_one]

theorem full_row (d : ℕ) (hj : j ≤ n) :
    Function.Surjective ((read l j).comp (row w d n)) := by
  intro v
  let a := extend l j v
  refine ⟨(0,fun t => constantEntry d (coeff t.val a)),?_⟩
  change read l j (w 0 + ∑ t : indices l n,
    monomial t.val 1 * w (constantEntry d (coeff t.val a)).val) = v
  simp only [map_zero,zero_add,realizes]
  have e : read l j (∑ t : indices l n, monomial t.val (coeff t.val a)) = read l j a := by
    funext i
    let b : indices l n := ⟨i.val,Jets.mem.mpr ((Jets.mem.mp i.property).trans_le hj)⟩
    change coeff i.val (∑ t : indices l n, monomial t.val (coeff t.val a)) = coeff i.val a
    rw [map_sum,Finset.sum_eq_single b]
    · exact coeff_monomial_same _ _
    · intro t _ h
      exact coeff_monomial_ne (fun e => h (Subtype.ext e.symm)) _
    · simp
  exact e.trans (read_extend _)

theorem constant_rank [Fintype m] (d : ℕ) (hj : j ≤ n) :
    finrank ℂ (Jet l j) + finrank ℂ (ambientFlag w d n j) = finrank ℂ (Aux m d l n) := by
  have e := ((read l j).comp (row w d n)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (full_row w d hj),finrank_top] at e
  exact e

theorem ambient_decreasing (d : ℕ) (h : j ≤ n) (N : ℕ) : ambientFlag w d N n ≤ ambientFlag w d N j := by
  intro a ha
  have hv := order_ge (row w d N a) ha
  exact read_zero ((show (j : ℕ∞) ≤ n by exact_mod_cast h).trans hv)

end Periods.Transport.PolynomialSpace

namespace Periods.Transport
variable {F V D : Type} [Field F] [AddCommGroup V] [Module F V]

/-- Covariant differentiation of the dual connection on a single row. -/
structure Covariant (F V D : Type) [Field F] [AddCommGroup V] [Module F V] where
  derive : D → F →+ F
  nabla : D → V → V
  dual : D → Dual F V → Dual F V
  leibniz : ∀ i l v, derive i (l v) = dual i l v + l (nabla i v)
  start : Dual F V

namespace Covariant
variable (p : Covariant F V D)

def row : List D → Dual F V
  | [] => p.start
  | i :: w => p.dual i (row w)

def flag (n : ℕ) : Submodule F V where
  carrier := {v | ∀ w, w.length < n → p.row w v = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {_ _} a b w h => by rw [map_add,a w h,b w h,add_zero]
  smul_mem' := fun c _ a w h => by rw [map_smul,a w h,smul_zero]

theorem transverse (i : D) (v : V) (j : ℕ) (h : v ∈ p.flag (j+1)) :
    p.nabla i v ∈ p.flag j := by
  intro w hw
  have e := p.leibniz i (p.row w) v
  have a : p.dual i (p.row w) v = 0 := h (i::w) (Nat.succ_lt_succ hw)
  rw [h w (Nat.lt_succ_of_lt hw),map_zero,a,zero_add] at e
  exact e.symm

end Covariant
end Periods.Transport
