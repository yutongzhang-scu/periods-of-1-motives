import Periods.SheetEstimates

/-! # Error propagation for tensor coordinates in a bounded marking

A scalar expression is evaluated on the two frames by the same finite
arithmetic circuit. Inverse entries are among the inputs, so tensor duals
do not require divisions inside the circuit. -/
noncomputable section
namespace Periods.Sheet
open Real Filter

inductive Circuit (ι : Type)
  | input (i : ι)
  | add (p q : Circuit ι)
  | mul (p q : Circuit ι)
  | neg (p : Circuit ι)

namespace Circuit
variable {ι R S : Type} [CommRing R] [CommRing S]

def eval (v : ι → R) : Circuit ι → R
  | .input i => v i
  | .add f g => eval v f + eval v g
  | .mul f g => eval v f * eval v g
  | .neg f => -(eval v f)

theorem map (v : ι → R) (f : Circuit ι) (e : R →+* S) :
    e (f.eval v) = f.eval (e ∘ v) := by
  induction f <;> simp_all [eval]

def cost : Circuit ι → ℕ
  | .input _ => 1
  | .add f g | .mul f g => cost f + cost g + 1
  | .neg f => cost f

variable {M ε : ℝ} {v w : ι → ℂ}

theorem bound (hM : 2 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) (f : Circuit ι) :
    ‖f.eval v‖ ≤ M ^ f.cost := by
  have one : 1 ≤ M := by linarith
  induction f with
  | input i => simpa [eval,cost] using hv i
  | neg p hp => simpa [eval,cost] using hp
  | mul p q hp hq =>
    rw [eval,norm_mul,cost]
    exact (mul_le_mul hp hq (norm_nonneg _) (by positivity)).trans
      (by rw [← pow_add]; exact pow_le_pow_right₀ one (by omega))
  | add p q hp hq =>
    rw [eval,cost]
    apply (norm_add_le _ _).trans
    have a := hp.trans (pow_le_pow_right₀ one (Nat.le_add_right p.cost q.cost))
    have b := hq.trans (pow_le_pow_right₀ one (Nat.le_add_left q.cost p.cost))
    rw [pow_succ]
    nlinarith [show 0 ≤ M ^ (p.cost+q.cost) by positivity]

theorem difference (hM : 2 ≤ M) (hε : 0 ≤ ε) (hv : ∀ i, ‖v i‖ ≤ M) (hw : ∀ i, ‖w i‖ ≤ M)
    (h : ∀ i, ‖v i - w i‖ ≤ ε) (f : Circuit ι) :
    ‖f.eval v - f.eval w‖ ≤ M ^ f.cost * ε := by
  have one : 1 ≤ M := by linarith
  induction f with
  | input i =>
    rw [eval,eval,cost,pow_one]
    exact (h i).trans (le_mul_of_one_le_left hε one)
  | neg p hp =>
    rw [eval,eval,cost,neg_sub_neg,norm_sub_rev]
    exact hp
  | add p q hp hq =>
    rw [eval,eval,add_sub_add_comm,cost,pow_succ]
    refine (norm_add_le _ _).trans ?_
    have a := hp.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one (Nat.le_add_right p.cost q.cost)) hε)
    have b := hq.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one (Nat.le_add_left q.cost p.cost)) hε)
    nlinarith [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M ^ (p.cost+q.cost) * ε)]
  | mul p q hp hq =>
    rw [eval,eval,show p.eval v * q.eval v - p.eval w * q.eval w =
      (p.eval v - p.eval w) * q.eval v + p.eval w * (q.eval v - q.eval w) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,cost,pow_succ,pow_add]
    apply (add_le_add (mul_le_mul hp (q.bound hM hv) (norm_nonneg _) (by positivity))
      (mul_le_mul (p.bound hM hw) hq (norm_nonneg _) (by positivity))).trans
    nlinarith [mul_le_mul_of_nonneg_right hM (by positivity : 0 ≤ M^p.cost * M^q.cost * ε)]

theorem at_scale {K : ℝ} (hM : 2 ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) (hw : ∀ i, ‖w i‖ ≤ M)
    (h : ∀ i, ‖v i - w i‖ ≤ exp (-2*K)) (f : Circuit ι)
    (size : M ^ f.cost ≤ exp K) :
    ‖f.eval v - f.eval w‖ ≤ exp (-K) := by
  have a := (f.difference hM (exp_pos _).le hv hw h).trans
    (mul_le_mul_of_nonneg_right size (exp_pos _).le)
  rwa [← exp_add,show K + -2*K = -K by ring] at a

end Circuit
end Periods.Sheet
