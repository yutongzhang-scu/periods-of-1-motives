import Periods.CoefficientBounds
import Periods.SystemPolynomials
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Subpower bounds for polynomial minors of varying ranks -/
noncomputable section
open Filter MvPolynomial Real
namespace Periods.Sheet
variable {R : Type} [Field R] [NumberField R] {d n : ℕ} {b : ℝ}

def costAt (b : ℝ) : ℕ → ℝ
  | 0 => b
  | n + 1 => step (costAt b n)

theorem cost_lo (hb : 1 ≤ b) (n : ℕ) : b ≤ costAt b n := by
  induction n with
  | zero => exact le_rfl
  | succ n h => exact h.trans (step_ge (hb.trans h))

theorem cost_mono (hb : 1 ≤ b) : Monotone (costAt b) :=
  monotone_nat_of_le_succ fun i => step_ge (hb.trans (cost_lo hb i))

theorem cost_step (hb : 1 ≤ b) (n : ℕ) : 1 ≤ costAt b n := hb.trans (cost_lo hb n)

theorem cost_add (b : ℝ) (n m : ℕ) : costAt (costAt b n) m = costAt b (n+m) := by
  induction m with
  | zero => rfl
  | succ m hm => simp [costAt,hm]

theorem Bits.sum {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin d) R)
    (hb : 1 ≤ b) (hd : Heights.degree R ≤ b) (h : ∀ i ∈ s, Bits b (f i)) :
    Bits (costAt b s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bits,costAt,hd,show 0 ≤ b by linarith]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,costAt]
    exact ((h i (Finset.mem_insert_self _ _)).mono (cost_lo hb _)).add
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) (cost_step hb _)

theorem Bits.prod {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (Fin d) R)
    (hb : 1 ≤ b) (hd : Heights.degree R ≤ b) (h : ∀ i ∈ s, Bits b (f i)) :
    Bits (costAt b s.card) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Bits,costAt,hd,Heights.height,hb,show 0 ≤ b by linarith]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,costAt]
    exact ((h i (Finset.mem_insert_self _ _)).mono (cost_lo hb _)).mul
      (ih fun k hk => h k (Finset.mem_insert_of_mem hk)) (cost_step hb _)

theorem Bits.det (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) R))
    (hb : 1 ≤ b) (hd : Heights.degree R ≤ b) (h : ∀ i j, Bits b (A i j)) :
    Bits (costAt b (n+n.factorial)) A.det := by
  rw [Matrix.det_apply',← cost_add]
  have e : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
    simp [Fintype.card_perm]
  rw [← e]
  apply Bits.sum _ _ (cost_step hb _) (hd.trans (cost_lo hb _))
  intro σ _
  have hh := Bits.prod Finset.univ (fun i => A (σ i) i) hb hd (fun i _ => h _ _)
  rw [Finset.card_univ,Fintype.card_fin] at hh
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with eq | eq
  · simpa [eq] using hh
  · simpa [eq] using hh.neg

def operations (n : ℕ) := n+n.factorial+1+n

theorem operations_mono : Monotone operations := by
  intro n m h
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h (Nat.factorial_le h)) _) h

theorem Bits.numerator (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) R))
    (v w : Fin n → MvPolynomial (Fin d) R) (hb : 1 ≤ b) (hd : Heights.degree R ≤ b)
    (h : ∀ i j, Bits b (A i j)) (hv : ∀ i, Bits b (v i)) (hw : ∀ i, Bits b (w i)) :
    Bits (costAt b (operations n)) (∑ i, (A.updateCol i v).det * w i) := by
  rw [operations,← cost_add]
  have e : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hh := Bits.sum Finset.univ (fun i => (A.updateCol i v).det * w i)
    (cost_step hb (n+n.factorial+1)) (hd.trans (cost_lo hb _)) (by
      intro i _
      rw [costAt]
      exact (Bits.det _ hb hd (by
        intro k l
        rw [Matrix.updateCol_apply]
        split <;> [exact hv k; exact h k l])).mul ((hw i).mono (cost_lo hb _)) (cost_step hb _))
  rwa [e] at hh

theorem Subpower.step {K b : ℕ → ℝ} (small : Subpower K b) (one : ∀ i, 1 ≤ b i)
    (hg : Tendsto K atTop atTop) : Subpower K (fun i => Sheet.step (b i)) := by
  intro ε he
  have ep : 0 < ε/4 := by positivity
  have hK := (Tendsto.comp (tendsto_rpow_atTop ep) hg).eventually (eventually_ge_atTop 4)
  filter_upwards [small _ ep, hK, hg.eventually (eventually_gt_atTop 0)] with i hi h4 pos
  change 4 ≤ K i ^ (ε/4) at h4
  calc
    Sheet.step (b i) = 4 * b i ^ 3 := rfl
    _ ≤ K i ^ (ε/4) * (K i ^ (ε/4)) ^ 3 := by
      have := one i
      gcongr
    _ = K i ^ ε := by
      rw [← pow_succ',← Real.rpow_mul_natCast pos.le]
      norm_num

theorem Subpower.costAt {K b : ℕ → ℝ} (small : Subpower K b) (one : ∀ i, 1 ≤ b i)
    (hg : Tendsto K atTop atTop) (n : ℕ) : Subpower K (fun i => Sheet.costAt (b i) n) := by
  induction n with
  | zero => exact small
  | succ n ih => exact ih.step (fun i => cost_step (one i) _) hg

end Periods.Sheet
