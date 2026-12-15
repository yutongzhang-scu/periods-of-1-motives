import Periods.JetQuotient
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum

/-! # Scalar jets of smooth germs
The jet space consists of actual coefficients of formal power series.
We count homogeneous layers and prove injectivity of multiplication by
an equation of bounded order, followed by truncation.
-/
noncomputable section
open Module Finset
namespace Periods.Transport.Jets

abbrev Multi (m : ℕ) := Fin m →₀ ℕ
abbrev Series (m : ℕ) := MvPowerSeries (Fin m) ℂ

def indices (m j : ℕ) : Finset (Multi m) :=
  (range j).biUnion fun i => (univ : Finset (Fin m)).finsuppAntidiag i

variable {m j u : ℕ}

@[simp] theorem mem {a : Multi m} : a ∈ indices m j ↔ a.degree < j := by
  simp [indices, Finsupp.degree_eq_sum]

theorem count (hm : 1 ≤ m) :
    (indices m j).card = (m+j-1).choose m := by
  cases j with
  | zero =>
    simp [indices, Nat.choose_eq_zero_of_lt (show m - 1 < m by omega)]
  | succ j =>
    unfold indices
    rw [Finset.card_biUnion]
    · simp only [Finset.card_finsuppAntidiag_nat_eq_multichoose, card_univ, Fintype.card_fin,
        Nat.sum_range_multichoose]
      rw [show m+j.succ-1 = j+m by omega]
    intro i _ k _ h
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact h ((mem_finsuppAntidiag.mp ha).1.symm.trans (mem_finsuppAntidiag.mp hb).1)

abbrev Jet (m j : ℕ) := (indices m j) → ℂ

theorem dimension (hm : 1 ≤ m) :
    finrank ℂ (Jet m j) = (m+j-1).choose m := by
  rw [finrank_pi, Fintype.card_coe, count hm]

def read (m j : ℕ) : Series m →ₗ[ℂ] Jet m j :=
  LinearMap.pi fun i => MvPowerSeries.coeff i.val

def extend (m j : ℕ) : Jet m j →ₗ[ℂ] Series m where
  toFun v a := if h : a ∈ indices m j then v ⟨a,h⟩ else 0
  map_add' v w := by
    funext a
    change (if h : a ∈ indices m j then v ⟨a,h⟩ + w ⟨a,h⟩ else 0) =
      (if h : a ∈ indices m j then v ⟨a,h⟩ else 0) + (if h : a ∈ indices m j then w ⟨a,h⟩ else 0)
    split <;> simp
  map_smul' c v := by
    funext a
    change (if h : a ∈ indices m j then c • v ⟨a,h⟩ else 0) =
      c • (if h : a ∈ indices m j then v ⟨a,h⟩ else 0)
    split <;> simp

@[simp] theorem read_extend (v : Jet m j) : read m j (extend m j v) = v := by
  funext i
  change (if h : i.val ∈ indices m j then v ⟨i.val,h⟩ else 0) = v i
  exact dite_eq_left i.property

theorem order_lt (v : Jet m j) (hv : v ≠ 0) :
    (extend m j v).order < (j : ℕ∞) := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hv
  have h : MvPowerSeries.coeff a.val (extend m j v) ≠ 0 := by
    change read m j (extend m j v) a ≠ 0
    rw [read_extend]
    exact ha
  exact (MvPowerSeries.order_le h).trans_lt (by exact_mod_cast mem.mp a.property)

theorem order_ge (f : Series m) (h : read m j f = 0) : (j : ℕ∞) ≤ f.order := by
  apply MvPowerSeries.nat_le_order
  intro a ha
  exact congrFun h ⟨a,mem.mpr ha⟩

def multiply (j u : ℕ) (f : Series m) : Jet m (j-u) →ₗ[ℂ] Jet m j :=
  (read m j).comp ((LinearMap.mulLeft ℂ f).comp (extend m (j-u)))

theorem injective (f : Series m) (hf : f.order ≤ (u : ℕ∞)) :
    Function.Injective (multiply j u f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra h
  have a := order_lt v h
  have b := order_ge (j := j) (f * extend m (j-u) v) hv
  rw [MvPowerSeries.order_mul] at b
  by_cases hu : u ≤ j
  · have e : (j : ℕ∞) = (u : ℕ∞) + ((j-u : ℕ) : ℕ∞) := by
      exact_mod_cast (show j = u + (j-u) by omega)
    have c := b.trans (add_le_add_left hf _)
    rw [e] at c
    exact (not_le_of_gt ((ENat.add_lt_add_iff_left (ENat.natCast_ne_top u)).mpr a)) c
  · have nil : ((j-u : ℕ) : ℕ∞) = 0 := by simp [Nat.sub_eq_zero_of_le (by omega : j ≤ u)]
    exact (not_lt_of_ge zero_le) (a.trans_eq nil)

end Periods.Transport.Jets
