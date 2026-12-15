import Periods.ArrayHeight

/-! # Clearing a rational Betti matrix, with explicit uniform constants

A product of denominators suffices in place of a least common
denominator. Its logarithm grows by at most the number of entries
times the joint rational height. All statements also allow no entries. -/
noncomputable section
open Real NumberField
namespace Periods.Heights
variable {I J : Type} [Fintype I] [Fintype J] {F : Type} [Field F] [NumberField F]

def supEntry (A : Matrix I J ℤ) : ℕ :=
  Finset.univ.sup (fun i : I × J => (A i.1 i.2).natAbs)

theorem supEntry_le {A : Matrix I J ℤ} {b : ℝ} (hb : 0 ≤ b)
    (ha : ∀ i j, ((A i j).natAbs : ℝ) ≤ b) : (supEntry A : ℝ) ≤ b := by
  rw [← Nat.le_floor_iff hb]
  exact Finset.sup_le fun i _ => (Nat.le_floor_iff hb).mpr (ha i.1 i.2)

theorem entry_sup (A : Matrix I J ℤ) (i j) : (A i j).natAbs ≤ supEntry A :=
  Finset.le_sup (f := fun t : I × J => (A t.1 t.2).natAbs) (Finset.mem_univ (i,j))

theorem int_norm_eq (z : ℤ) : ‖z‖ = (z.natAbs : ℝ) := by
  rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem int_log_height (F : Type) [Field F] [NumberField F] (z : ℤ) {b : ℝ}
    (hb : 1 ≤ b) (hz : (z.natAbs : ℝ) ≤ b) : height (z : F) ≤ log b := by
  apply (Profile.infinity_fits F _ (log_nonneg hb)).height_le
  constructor
  · intro v
    change v (z:F) ≤ exp (log b)
    rw [InfinitePlace.map_intCast,int_norm_eq,exp_log (by linarith)]
    exact hz
  · intro v
    change v (z:F) ≤ exp 0
    rw [exp_zero]
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)

theorem nat_log_height (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : 0 < d) :
    height (d:F) ≤ log (d : ℝ) := by
  simpa using int_log_height F (d : ℤ) (by exact_mod_cast hd : (1:ℝ) ≤ d) (by simp)

def denominator (A : Matrix I J ℚ) : ℕ := ∏ i : I × J, (A i.1 i.2).den

def cleared (A : Matrix I J ℚ) : Matrix I J ℤ :=
  Matrix.of fun i j => (A i j).num * ↑(denominator A / (A i j).den)

theorem denominator_pos (A : Matrix I J ℚ) : 0 < denominator A :=
  Finset.prod_pos fun _ _ => Rat.den_pos _

theorem clears (A : Matrix I J ℚ) (i j) :
    (cleared A i j : ℚ) = (denominator A : ℚ) * A i j := by
  have div : (A i j).den ∣ denominator A :=
    Finset.dvd_prod_of_mem (fun t : I × J => (A t.1 t.2).den) (Finset.mem_univ (i,j))
  let u := denominator A / (A i j).den
  have eq : (denominator A : ℚ) = ((A i j).den : ℚ) * (u : ℚ) := by
    rw [← Nat.cast_mul,Nat.mul_div_cancel' div]
  change (((A i j).num * (u : ℤ) : ℤ) : ℚ) = _
  rw [Int.cast_mul,Int.cast_natCast,eq]
  have h : ((A i j).num : ℚ) = A i j * (A i j).den :=
    (div_eq_iff (by exact_mod_cast (A i j).den_ne_zero : ((A i j).den : ℚ) ≠ 0)).mp
      (Rat.num_div_den _)
  rw [h]
  ring

theorem rat_height (x : ℚ) : height x = log (max x.num.natAbs x.den : ℕ) := by
  simp [height,degree,Rat.logHeight₁_eq_log_max]

theorem log_denominator (A : Matrix I J ℚ) :
    log (denominator A : ℝ) ≤ (Fintype.card (I × J) : ℝ) * matHeight A := by
  unfold denominator
  rw [Nat.cast_prod, Real.log_prod (by
    intro i _
    exact_mod_cast (A i.1 i.2).den_ne_zero)]
  have bound (i : I × J) : log ((A i.1 i.2).den : ℝ) ≤ matHeight A := by
    apply le_trans _ (entry_le A i.1 i.2)
    rw [rat_height]
    exact log_le_log (by exact_mod_cast (A i.1 i.2).den_pos) (by exact_mod_cast le_max_right _ _)
  simpa using Finset.sum_le_card_nsmul Finset.univ
    (fun i : I × J => log ((A i.1 i.2).den : ℝ)) _ (fun i _ => bound i)

theorem sup_cleared (A : Matrix I J ℚ) :
    (supEntry (cleared A) : ℝ) ≤ exp (matHeight A) * (denominator A : ℝ) := by
  apply supEntry_le (by positivity)
  intro i j
  have h := entry_le A i j
  rw [rat_height] at h
  have hpos : 0 < (max (A i j).num.natAbs (A i j).den : ℕ) :=
    lt_of_lt_of_le (A i j).den_pos (le_max_right _ _)
  have hn : ((A i j).num.natAbs : ℝ) ≤ exp (matHeight A) := by
    rw [← exp_le_exp,exp_log (by exact_mod_cast hpos)] at h
    exact (Nat.cast_le.mpr (le_max_left _ _)).trans h
  simp only [cleared,Matrix.of_apply,Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul]
  exact mul_le_mul hn (Nat.cast_le.mpr (Nat.div_le_self _ _)) (by positivity) (by positivity)

theorem log_cleared (A : Matrix I J ℚ) :
    log (2 + (supEntry (cleared A) : ℝ)) ≤
      2 + (1 + (Fintype.card (I × J) : ℝ)) * matHeight A := by
  have h : 1 ≤ exp (matHeight A) * (denominator A : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_exp (mat_nonneg A)) (by exact_mod_cast denominator_pos A)
  have hd : (0:ℝ) < denominator A := by exact_mod_cast denominator_pos A
  have step : 2 + (supEntry (cleared A) : ℝ) ≤ 3 * (exp (matHeight A) * (denominator A : ℝ)) := by
    linarith [sup_cleared A]
  apply (log_le_log (by positivity) step).trans
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_exp]
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num),log_denominator A]

end Periods.Heights
