import Periods.ArithmeticPacket

/-!
# Local bounds and absolute heights over varying number fields (§§3–5)

A profile records local logarithmic bounds. Its cost is an upper bound for
every finite sum of contributions, normalized by the absolute field degree.
This avoids any choice of a global set of bad places. -/
noncomputable section
open NumberField Height Real
namespace Periods.Heights

variable {F : Type} [Field F] [NumberField F]

def degree (F : Type) [Field F] [NumberField F] : ℝ := Module.finrank ℚ F

theorem degree_pos (F : Type) [Field F] [NumberField F] : 0 < degree F := by
  unfold degree
  exact_mod_cast Module.finrank_pos

/-- The usual absolute logarithmic height of one coordinate over F. -/
def height (z : F) : ℝ := logHeight₁ z / degree F

theorem height_nonneg (z : F) : 0 ≤ height z :=
  div_nonneg (zero_le_logHeight₁ z) (degree_pos F).le

theorem height_mul (x y : F) : height (x * y) ≤ height x + height y := by
  unfold height
  rw [← add_div]
  exact div_le_div_of_nonneg_right (logHeight₁_mul_le x y) (degree_pos F).le

theorem height_sub (x y : F) : height (x - y) ≤ log 2 + height x + height y := by
  have e := logHeight₁_sub_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  unfold height
  have r := div_le_div_of_nonneg_right e (degree_pos F).le
  rw [add_div, add_div] at r
  have h : (Module.finrank ℚ F : ℝ) * log 2 / degree F = log 2 := by
    change degree F * log 2 / degree F = _
    rw [mul_comm, mul_div_cancel_right₀ _ (degree_pos F).ne']
  rwa [h] at r

theorem height_div (x y : F) : height (x/y) ≤ height x + height y := by
  rw [div_eq_mul_inv]
  apply (height_mul _ _).trans
  simp [height, logHeight₁_inv]

structure Profile (F : Type) [Field F] [NumberField F] where
  arch : InfinitePlace F → ℝ
  fin : FinitePlace F → ℝ
  arch_nn : ∀ v, 0 ≤ arch v
  fin_nn : ∀ v, 0 ≤ fin v

namespace Profile

def Fits (p : Profile F) (H : ℝ) : Prop :=
  ∀ S : Finset (FinitePlace F),
    (∑ v : InfinitePlace F, (v.mult : ℝ) * p.arch v) + (∑ v ∈ S, p.fin v) ≤ degree F * H

def Controls (p : Profile F) (z : F) : Prop :=
  (∀ v : InfinitePlace F, v z ≤ exp (p.arch v)) ∧
    ∀ v : FinitePlace F, v z ≤ exp (p.fin v)

instance : Add (Profile F) where
  add p q := ⟨fun v => p.arch v + q.arch v, fun v => p.fin v + q.fin v,
    fun v => add_nonneg (p.arch_nn v) (q.arch_nn v),
    fun v => add_nonneg (p.fin_nn v) (q.fin_nn v)⟩

def scale (r : ℝ) (hr : 0 ≤ r) (p : Profile F) : Profile F :=
  ⟨fun v => r*p.arch v, fun v => r*p.fin v, fun v => mul_nonneg hr (p.arch_nn v),
    fun v => mul_nonneg hr (p.fin_nn v)⟩

def infinity (F : Type) [Field F] [NumberField F] (t : ℝ) (ht : 0 ≤ t) : Profile F :=
  ⟨fun _ => t, fun _ => 0, fun _ => ht, fun _ => le_rfl⟩

def coordinate (z : F) : Profile F :=
  ⟨fun v => log⁺ (v z), fun v => log⁺ (v z), fun _ => posLog_nonneg, fun _ => posLog_nonneg⟩

variable {p q : Profile F} {H H' : ℝ}

theorem Fits.mono (h : p.Fits H) (le : H ≤ H') : p.Fits H' :=
  fun S => (h S).trans (mul_le_mul_of_nonneg_left le (degree_pos F).le)

theorem Fits.add (hp : p.Fits H) (hq : q.Fits H') : (p+q).Fits (H+H') := by
  intro S
  change (∑ v : InfinitePlace F, (v.mult : ℝ) * (p.arch v + q.arch v)) +
      (∑ v ∈ S, (p.fin v + q.fin v)) ≤ _
  simp only [mul_add, Finset.sum_add_distrib]
  linarith [hp S, hq S]

theorem Fits.scale {r : ℝ} (hp : p.Fits H) (hr : 0 ≤ r) : (p.scale r hr).Fits (r*H) := by
  intro S
  change (∑ v : InfinitePlace F, (v.mult : ℝ) * (r * p.arch v)) +
      (∑ v ∈ S, r * p.fin v) ≤ _
  simp only [mul_left_comm _ r, ← Finset.mul_sum, ← mul_add]
  exact mul_le_mul_of_nonneg_left (hp S) hr

theorem infinity_fits (F : Type) [Field F] [NumberField F] (t : ℝ) (ht : 0 ≤ t) :
    (infinity F t ht).Fits t := by
  intro S
  have sum : (∑ v : InfinitePlace F, (v.mult : ℝ)) = degree F := by
    unfold degree
    exact_mod_cast InfinitePlace.sum_mult_eq
  simp only [infinity, Finset.sum_const_zero, add_zero, ← Finset.sum_mul, sum, le_refl]

theorem coordinate_controls (z : F) : (coordinate z).Controls z := by
  have aux (x : ℝ) (hx : 0 ≤ x) : x ≤ exp (log⁺ x) := by
    rw [posLog_eq_log_max_one hx, exp_log (by positivity)]
    exact le_max_right _ _
  exact ⟨fun v => aux _ (v.val.nonneg z), fun v => aux _ (v.val.nonneg z)⟩

theorem finite_support (z : F) :
    (Function.support (fun v : FinitePlace F => log⁺ (v z))).Finite := by
  by_cases hz : z = 0
  · simp [hz]
  apply (FinitePlace.hasFiniteMulSupport hz).subset
  intro v hv
  change v z ≠ 1
  intro he
  apply hv
  simp [he]

theorem coordinate_fits (z : F) : (coordinate z).Fits (height z) := by
  classical
  intro S
  let T := (finite_support z).toFinset
  have h : Function.support (fun v : FinitePlace F => log⁺ (v z)) ⊆ ↑(T ∪ S) := by
    intro v hv
    exact Finset.mem_union_left _ ((finite_support z).mem_toFinset.mpr hv)
  rw [height, mul_div_cancel₀ _ (degree_pos F).ne', NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ h]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right)
    (fun _ _ _ => posLog_nonneg))

theorem Fits.height_le (hp : p.Fits H) {z : F} (hz : p.Controls z) : height z ≤ H := by
  classical
  have local_bound {x u : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) (he : x ≤ exp u) :
      log⁺ x ≤ u := by
    rw [posLog_eq_log_max_one hx, ← Real.exp_le_exp, exp_log (by positivity)]
    exact max_le (Real.one_le_exp_iff.mpr hu) he
  let T := (finite_support z).toFinset
  have h : Function.support (fun v : FinitePlace F => log⁺ (v z)) ⊆ ↑T :=
    fun _ hv => (finite_support z).mem_toFinset.mpr hv
  rw [height, div_le_iff₀ (degree_pos F), mul_comm H, NumberField.logHeight₁_eq,
    finsum_eq_sum_of_support_subset _ h]
  refine (add_le_add ?_ ?_).trans (hp T)
  · exact Finset.sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left
      (local_bound (p.arch_nn v) (v.val.nonneg z) (hz.1 v)) (by positivity))
  · exact Finset.sum_le_sum (fun v _ =>
      local_bound (p.fin_nn v) (v.val.nonneg z) (hz.2 v))

theorem Controls.mul {x y : F} (hx : p.Controls x) (hy : q.Controls y) :
    (p + q).Controls (x*y) := by
  constructor
  · intro v
    change v (x*y) ≤ exp (p.arch v + q.arch v)
    rw [map_mul, exp_add]
    exact mul_le_mul (hx.1 v) (hy.1 v) (v.val.nonneg y) (exp_pos _).le
  · intro v
    change v (x*y) ≤ exp (p.fin v + q.fin v)
    rw [map_mul, exp_add]
    exact mul_le_mul (hx.2 v) (hy.2 v) (v.val.nonneg y) (exp_pos _).le

end Profile
end Periods.Heights
