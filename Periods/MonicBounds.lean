import Periods.HeightProfile
/-!
# Integral changes of frame and root bounds

Only the nonarchimedean triangle inequality is used for the sums at
finite places. The same argument works after any local field extension.
-/

noncomputable section
open Real NumberField
namespace Periods.Heights

variable {L : Type*} [Field L]

theorem ultra_sum {ι : Type*} (v : AbsoluteValue L ℝ)
    (ultra : ∀ x y, v (x+y) ≤ max (v x) (v y))
    (S : Finset ι) (a : ι → L) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ S, v (a i) ≤ b) : v (∑ i ∈ S, a i) ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (ultra _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

/-- Signs are absorbed in the coefficients. The non-leading terms can be
listed in any order. -/
theorem monic_bound (v : AbsoluteValue L ℝ)
    (ultra : ∀ x y, v (x+y) ≤ max (v x) (v y))
    {z : L} {d : ℕ} (c : ℕ → L) (root : z^(d+1) = ∑ i ∈ Finset.range (d+1), c i * z^i)
    {B : ℝ} (hB : 1 ≤ B) (coeff : ∀ i ≤ d, v (c i) ≤ B) : v z ≤ B := by
  by_contra! h
  have h1 := hB.trans h.le
  have hp := zero_lt_one.trans_le h1
  have b : v (z^(d+1)) ≤ B * (v z)^d := by
    rw [root]
    refine ultra_sum v ultra _ _ (mul_nonneg (zero_le_one.trans hB) (pow_nonneg hp.le _)) ?_
    intro i hi
    have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [map_mul, map_pow]
    exact mul_le_mul (coeff i hid) (pow_le_pow_right₀ h1 hid)
      (pow_nonneg hp.le _) (zero_le_one.trans hB)
  rw [map_pow, pow_succ', mul_le_mul_iff_left₀ (pow_pos hp d)] at b
  exact not_le.mpr h b

/-- One local frame entry, integral over a ring with bounded coefficients. -/
def IntegralEntry (v : AbsoluteValue L ℝ) (B : ℝ) (z : L) : Prop :=
  ∃ (d : ℕ) (c : ℕ → L), (z^(d+1) = ∑ i ∈ Finset.range (d+1), c i * z^i) ∧
    ∀ i ≤ d, v (c i) ≤ B

/-- Each recovered coordinate is a sum of monomials in the frame
entries, with integral coefficients from the stable lattice.
Padding by units makes every monomial have the same length. -/
def FrameExpansion (v : AbsoluteValue L ℝ) (B : ℝ) (m : ℕ) (z : L) : Prop :=
  ∃ (n : ℕ) (u : Fin n → L) (a : Fin n → Fin m → L),
    z = ∑ i, u i * ∏ j, a i j ∧
    (∀ i, v (u i) ≤ 1) ∧ ∀ i j, IntegralEntry v B (a i j)

theorem FrameExpansion.bound {v : AbsoluteValue L ℝ} {B : ℝ} {m : ℕ} {z : L}
    (h : FrameExpansion v B m z) (hB : 1 ≤ B)
    (ultra : ∀ x y, v (x+y) ≤ max (v x) (v y)) : v z ≤ B^m := by
  obtain ⟨n,u,a,rfl,hu,ha⟩ := h
  have b : 0 ≤ B := zero_le_one.trans hB
  refine ultra_sum v ultra _ _ (pow_nonneg b m) ?_
  intro i _
  rw [map_mul, map_prod]
  have e : (∏ j, v (a i j)) ≤ ∏ _ : Fin m, B := by
    apply Finset.prod_le_prod₀ (fun j _ => v.nonneg _)
    intro j _
    obtain ⟨d,c,root,hc⟩ := ha i j
    exact monic_bound v ultra c root hB hc
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  exact (mul_le_mul (hu i) e (Finset.prod_nonneg fun _ _ => v.nonneg _) zero_le_one).trans
    (by rw [one_mul])

/-- A finite extension of a local field is enough. Equality of the
absolute values on the base transfers the bound back with no ramification
factor. -/
theorem frame_after_extension {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (f : F →+* L) (v : AbsoluteValue L ℝ)
    (extends_place : ∀ x, v (f x) = w x)
    (ultra : ∀ x y, v (x+y) ≤ max (v x) (v y))
    {z : F} {m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : FrameExpansion v (exp b) m (f z)) :
    w z ≤ exp (m * b) := by
  rw [← extends_place, Real.exp_nat_mul]
  exact h.bound (one_le_exp_iff.mpr hb) ultra

end Periods.Heights
