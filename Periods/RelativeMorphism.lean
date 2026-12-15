import Periods.AbelianBlocks

/-! # Proposition 4.2 for rational morphisms of lattice-to-abelian families

The structures use adapted integral Betti bases, a pair of frames for
the universal extensions, and the maps supplied by Deligne's realization.
No bound for the rational de Rham map is supplied. -/
noncomputable section
open Real
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F]
    {A D U W I J Y Z : Type}
    [Fintype A] [Fintype D] [Fintype U] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y] [Fintype Z]
    {r n : ℕ} {B H : ℝ}

/-- A fixed adapted inclusion of the vector kernel, by zero padding. -/
def padding (u : D → Option W) (Δ : Matrix W I F) : Matrix D I F :=
  Matrix.of fun j i => (u j).elim 0 (fun k => Δ k i)

omit [Fintype D] [Fintype I] [Fintype W] in
theorem Entries.padding {Δ : Matrix W I F} (h : Entries Δ H)
    (u : D → Option W) (hh : 0 ≤ H) : Entries (padding u Δ) H := by
  intro j i
  rw [Heights.padding,Matrix.of_apply]
  cases u j with
  | none => exact (zero_height F).le.trans hh
  | some k => exact h k i

omit [Fintype D] [Fintype A] [Fintype I] [Fintype J] in
theorem Entries.blocks {P : Matrix D A F} {Q : Matrix D I F} {R : Matrix J I F}
    (h : Entries P H) (k : Entries Q H) (l : Entries R H) (hh : 0 ≤ H) :
    Entries (Matrix.fromBlocks P Q (0 : Matrix J A F) R) H := by
  rintro (i | i) (j | j)
  · exact h i j
  · exact k i j
  · exact (zero_height F).le.trans hh
  · exact l i j

/-- The map on the lattice and the map on the universal vector
extension in the product description of the marked group. -/
structure IntegralMap (A D U W I J : Type) [Fintype A] [Fintype D]
    [Fintype U] [Fintype W] [Fintype I] [Fintype J]
    (T : Matrix Y Z ℤ) (S : Matrix Y Z F) (r n : ℕ) (B H : ℝ) where
  df : Matrix D A F
  u : J → Y
  v : I → Z
  k : W → D
  l : U → A
  coord : D → Option W
  split : ∀ j, coord (k j) = some j
  Δ : Matrix W I F
  pure : df = 0 ∨ Nonempty (EndTensor T df B H)
  relations : Relations (T.submatrix u v) (df.submatrix k l) Δ r n B H
  target : Matrix Y (D ⊕ J) F
  source : Matrix (A ⊕ I) Z F
  targetHeight : Entries target (B * (1+H))
  sourceHeight : Entries source (B * (1+H))
  realize : S = target * Matrix.fromBlocks df (padding coord Δ) (0 : Matrix J A F)
    ((T.submatrix u v).map (Int.cast : ℤ → F)) * source

def blockCost (r n u w s : ℕ) (B : ℝ) :=
  1 + abelianCost B + deltaCost r n u w s B

def integralCost (r n u w s a b : ℕ) (B : ℝ) :=
  mulCost a (mulCost b B (blockCost r n u w s B)) B

theorem mulCost_nn (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mulCost n a b := by unfold mulCost; positivity

theorem integralCost_nn (r n u w s a b : ℕ) (hB : 0 ≤ B) :
    0 ≤ integralCost r n u w s a b B :=
  mulCost_nn _ (mulCost_nn _ hB
    (add_nonneg (add_nonneg zero_le_one (abelianCost_nn hB)) (deltaCost_nn _ _ _ _ _ hB))) hB

variable {T : Matrix Y Z ℤ} {S : Matrix Y Z F}

theorem IntegralMap.bound (p : IntegralMap A D U W I J T S r n B H)
    (hB : 0 ≤ B) (hh : 0 ≤ H) :
    Entries S (integralCost r n (Fintype.card U) (Fintype.card W) (Fintype.card J)
      (Fintype.card (A ⊕ I)) (Fintype.card (D ⊕ J)) B * integralBudget T H) := by
  have hd := abelian_bound p.pure hB hh
  have he := delta_entries p.u p.v p.k p.l p.relations hB hh hd
  let a := abelianCost B
  let b := deltaCost r n (Fintype.card U) (Fintype.card W) (Fintype.card J) B
  have a0 : 0 ≤ a := abelianCost_nn hB
  have b0 : 0 ≤ b := deltaCost_nn _ _ _ _ _ hB
  have hi := budget_one T hh
  have h0 := zero_le_one.trans hi
  let t := 1+a+b
  have ht : 1 ≤ t := by unfold t; linarith
  have t0 : 0 ≤ t * integralBudget T H := mul_nonneg (zero_le_one.trans ht) h0
  have f : Entries p.df (t * integralBudget T H) :=
    (Entries.of_joint hd).mono (mul_le_mul_of_nonneg_right
      (show a ≤ t by unfold t; linarith) h0)
  have g : Entries (padding p.coord p.Δ) (t * integralBudget T H) :=
    (he.padding p.coord (mul_nonneg b0 h0)).mono (mul_le_mul_of_nonneg_right
      (show b ≤ t by unfold t; linarith) h0)
  have m : Entries ((T.submatrix p.u p.v).map (Int.cast : ℤ → F)) (t*integralBudget T H) :=
    (lattice_entries T p.u p.v hh).mono (le_mul_of_one_le_left h0 ht)
  have frame := mul_le_mul_of_nonneg_left (budget_base T H) hB
  rw [p.realize]
  exact ((p.targetHeight.mono frame).mul (f.blocks g m t0) hi).mul
    (p.sourceHeight.mono frame) hi

def ratioCost (c : ℝ) (k : ℕ) := c*(3+(k:ℝ)) + k

theorem ratioCost_nn (k : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ ratioCost c k := by
  unfold ratioCost
  positivity

theorem divide_map (M : Matrix Y Z ℚ) {c : ℝ} (hc : 0 ≤ c) (hh : 0 ≤ H)
    (h : Entries ((denominator M : F) • S) (c * integralBudget (cleared M) H)) :
    Entries S (ratioCost c (Fintype.card (Y × Z)) * (1+H+matHeight M)) := by
  let k : ℝ := Fintype.card (Y × Z)
  have hm := mat_nonneg M
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have step : integralBudget (cleared M) H ≤ (3+k)*(1+H+matHeight M) := by
    unfold integralBudget
    have lim := log_cleared M
    change _ ≤ 2+(1+k)*matHeight M at lim
    linarith [mul_nonneg hk hh]
  have hd := (nat_log_height F _ (denominator_pos M)).trans (log_denominator M)
  have hdx : height (denominator M : F) ≤ k*(1+H+matHeight M) :=
    hd.trans (mul_le_mul_of_nonneg_left (by linarith) hk)
  intro i j
  have hn : (denominator M : F) ≠ 0 := by exact_mod_cast (denominator_pos M).ne'
  have e : ((denominator M:F) • S) i j / (denominator M:F) = S i j := by
    rw [Matrix.smul_apply,smul_eq_mul,mul_comm,mul_div_cancel_right₀ _ hn]
  have z := height_div (((denominator M:F) • S) i j) (denominator M:F)
  rw [e] at z
  apply (z.trans (add_le_add ((h i j).trans (mul_le_mul_of_nonneg_left step hc)) hdx)).trans_eq
  unfold ratioCost k
  ring

def relativeCost (r n u w s a b y z : ℕ) (B : ℝ) :=
  (y:ℝ)*z*ratioCost (integralCost r n u w s a b B) (y*z)

theorem relativeCost_nn (r n u w s a b y z : ℕ) (hB : 0 ≤ B) :
    0 ≤ relativeCost r n u w s a b y z B :=
  mul_nonneg (by positivity) (ratioCost_nn _ (integralCost_nn _ _ _ _ _ _ _ hB))

/-- Only the geometric description for the integral multiple is
used. Its Betti entries are computed from the rational input by
`clears`, and its de Rham map is the same multiple by functoriality. -/
theorem relativeheight {M : Matrix Y Z ℚ}
    (p : IntegralMap A D U W I J (cleared M) ((denominator M:F) • S) r n B H)
    (hB : 0 ≤ B) (hh : 0 ≤ H) :
    matHeight S ≤ relativeCost r n (Fintype.card U) (Fintype.card W) (Fintype.card J)
      (Fintype.card (A ⊕ I)) (Fintype.card (D ⊕ J)) (Fintype.card Y) (Fintype.card Z) B *
      (1+H+matHeight M) := by
  have t := (divide_map M (integralCost_nn _ _ _ _ _ _ _ hB) hh (p.bound hB hh)).joint
  rw [Fintype.card_prod] at t
  rw [relativeCost,mul_assoc ((Fintype.card Y : ℝ) * Fintype.card Z)]
  exact t

end Periods.Heights
