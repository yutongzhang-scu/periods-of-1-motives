import Periods.HeightCircuit

/-! # Heights of finite arrays and matrix operations

Every height in this file is the ordinary absolute logarithmic Weil
height with a leading 1. The empty array is included. We deduce the
upper bound by a sum of scalar heights via the Segre product. -/
noncomputable section
open Real Height
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F] {I J K : Type}
  [Fintype I] [Fintype J] [Fintype K] {B B' H : ℝ}

def augment (x : I → F) : Option I → F := fun t => t.elim 1 x

def arrayHeight (x : I → F) := logHeight (augment x) / degree F

theorem array_nonneg (x : I → F) : 0 ≤ arrayHeight x :=
  div_nonneg (logHeight_nonneg _) (degree_pos F).le

theorem array_comp (x : I → F) (f : J → I) : arrayHeight (x ∘ f) ≤ arrayHeight x := by
  have e : augment (x ∘ f) = augment x ∘ Option.map f := by
    funext a
    cases a <;> rfl
  unfold arrayHeight
  rw [e]
  exact div_le_div_of_nonneg_right (logHeight_comp_le _ _) (degree_pos F).le

theorem scalar_le (x : I → F) (i : I) : height (x i) ≤ arrayHeight x := by
  have e : ![x i,1] = augment x ∘ ![some i,none] := by
    funext j
    fin_cases j <;> rfl
  unfold height arrayHeight
  rw [logHeight₁_eq_logHeight,e]
  exact div_le_div_of_nonneg_right (logHeight_comp_le _ _) (degree_pos F).le

theorem array_le (x : I → F) : arrayHeight x ≤ ∑ i, height (x i) := by
  classical
  let t : I → Fin 2 → F := fun i => ![x i,1]
  have nz : ∀ i, t i ≠ 0 := by
    intro i h
    have v := congrFun h 1
    exact one_ne_zero v
  let P : (I → Fin 2) → F := fun s => ∏ i, t i (s i)
  let f : Option I → I → Fin 2 := fun j i => if j = some i then 0 else 1
  have eq : augment x = P ∘ f := by
    funext j
    cases j with
    | none => simp [augment,P,f,t]
    | some j =>
      change x j = ∏ i, t i (f (some j) i)
      rw [Finset.prod_eq_single j]
      · simp [t,f]
      · intro i _ h
        simp [t,f,Ne.symm h]
      · simp
  unfold arrayHeight height
  rw [eq,← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (degree_pos F).le
  apply (logHeight_comp_le _ _).trans_eq
  have e : logHeight P = ∑ i, logHeight (t i) := logHeight_fun_prod_eq nz
  rw [e]
  exact Finset.sum_congr rfl (fun i _ => (logHeight₁_eq_logHeight _).symm)

theorem array_le_const (x : I → F) (h : ∀ i, height (x i) ≤ H) :
    arrayHeight x ≤ Fintype.card I * H :=
  by
    apply (array_le x).trans
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun i => height (x i)) H (fun i _ => h i)

theorem sum_le (x : I → F) :
    height (∑ i, x i) ≤ log (Fintype.card I) + ∑ i, height (x i) := by
  have e := logHeight₁_sum_le Finset.univ x
  rw [NumberField.totalWeight_eq_finrank,Finset.card_univ] at e
  have h := div_le_div_of_nonneg_right e (degree_pos F).le
  unfold height
  rw [add_div] at h
  have eq : (Module.finrank ℚ F : ℝ) * log (Fintype.card I) / degree F =
      log (Fintype.card I) := by
    change degree F * _ / degree F = _
    rw [mul_comm,mul_div_cancel_right₀ _ (degree_pos F).ne']
  rwa [eq,Finset.sum_div] at h

def matHeight (A : Matrix I J F) := arrayHeight (fun i : I × J => A i.1 i.2)

theorem mat_nonneg (A : Matrix I J F) : 0 ≤ matHeight A := array_nonneg _

theorem entry_le (A : Matrix I J F) (i j) : height (A i j) ≤ matHeight A :=
  scalar_le (fun a : I × J => A a.1 a.2) (i,j)

theorem submatrix_le (A : Matrix I J F) {L : Type} [Fintype L] (r : K → I) (c : L → J) :
    matHeight (A.submatrix r c) ≤ matHeight A :=
  array_comp (fun a : I × J => A a.1 a.2) (fun a : K × L => (r a.1,c a.2))

theorem transpose_le (A : Matrix I J F) : matHeight A.transpose ≤ matHeight A :=
  array_comp (fun a : I × J => A a.1 a.2) Prod.swap

def Entries (A : Matrix I J F) (H : ℝ) := ∀ i j, height (A i j) ≤ H

variable {A : Matrix I J F} {T : Matrix J K F}

theorem Entries.of_joint (h : matHeight A ≤ H) : Entries A H :=
  fun i j => (entry_le A i j).trans h

omit [Fintype I] [Fintype J] in
theorem Entries.mono (h : Entries A H) (e : H ≤ B) : Entries A B :=
  fun i j => (h i j).trans e

theorem Entries.joint (h : Entries A H) :
    matHeight A ≤ (Fintype.card I : ℝ) * Fintype.card J * H := by
  simpa only [matHeight,Fintype.card_prod,Nat.cast_mul] using
    array_le_const (fun a : I × J => A a.1 a.2) (fun a => h a.1 a.2)

omit [Fintype I] [Fintype J] in
theorem Entries.transpose (h : Entries A H) : Entries A.transpose H := fun i j => h j i

omit [Fintype I] [Fintype J] in
theorem Entries.add {T : Matrix I J F} (h : Entries A H) (t : Entries T B) :
    Entries (A+T) (log 2 + H + B) := by
  intro i j
  have e := height_sub (A i j) (-T i j)
  rw [sub_neg_eq_add,show height (-T i j) = height (T i j) by
    simp [height,logHeight₁_neg]] at e
  exact e.trans (add_le_add (add_le_add le_rfl (h i j)) (t i j))

def mulCost (n : ℕ) (u v : ℝ) := (n:ℝ) * (1+u+v)

omit [Fintype I] [Fintype K] in
theorem Entries.mul (h : Entries A (B * H)) (t : Entries T (B' * H)) (big : 1 ≤ H) :
    Entries (A*T) (mulCost (Fintype.card J) B B' * H) := by
  intro i j
  rw [Matrix.mul_apply]
  apply (sum_le _).trans
  have terms := Finset.sum_le_card_nsmul (Finset.univ : Finset J)
    (fun k => height (A i k * T k j)) (B*H+B'*H)
    (fun k _ => (height_mul _ _).trans (add_le_add (h i k) (t k j)))
  rw [Finset.card_univ,nsmul_eq_mul] at terms
  have log_le (n : ℕ) : log (n:ℝ) ≤ n := by
    by_cases he : n = 0
    · simp [he]
    exact (log_le_sub_one_of_pos (by positivity : (0:ℝ) < n)).trans (by linarith)
  unfold mulCost
  linarith [log_le (Fintype.card J),
    mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]

end Periods.Heights
