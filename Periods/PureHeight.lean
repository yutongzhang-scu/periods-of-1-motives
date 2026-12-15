import Periods.IntegralComparison

/-!
# Height of a pure coordinate (§3)

At a finite place a comparison square, integral equations for the frame,
and the retraction formula give the estimate. At infinity the sector
variables are tᵢ = -log |zᵢ|. The estimate is uniform in the local fields,
the chosen charts, and the number of summands in the integral expansion.
-/

noncomputable section
open NumberField Real
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F]

/-- Local data on a chart of the stable curve. The weight b bounds the
logarithms of the coefficients in the frame equations at this place.
The coordinate z is in F. A local extension is permitted. -/
structure CurveChart (w : FinitePlace F) (z : F) (m : ℕ) (b : ℝ) where
  L : Type
  [field : Field L]
  f : F →+* L
  v : AbsoluteValue L ℝ
  extends_place : ∀ x, v (f x) = w x
  ultra : ∀ x y, v (x+y) ≤ max (v x) (v y)
  rank : ℕ
  pair : PairComparison (Fin rank) L v
  u : Matrix (Fin rank) (Fin rank) pair.T
  X : Matrix (Fin rank) (Fin rank) L
  compare : pair.tB.mapMatrix u * pair.P = pair.P * (pair.rB.comp pair.lR).mapMatrix X
  terms : ℕ
  row : Fin terms → Fin rank
  col : Fin terms → Fin rank
  frame : Fin terms → Fin m → L
  monic : ∀ r j, IntegralEntry v (exp b) (frame r j)
  recovery : f z = ∑ r, X (row r) (col r) * ∏ j, frame r j

attribute [instance] CurveChart.field

theorem CurveChart.estimate {w : FinitePlace F} {z : F} {m : ℕ} {b : ℝ}
    (c : CurveChart w z m b) (hb : 0 ≤ b) : w z ≤ exp (m*b) := by
  apply frame_after_extension w c.f c.v c.extends_place c.ultra hb
  rw [c.recovery]
  exact stable_expansion c.pair c.u c.X c.compare c.row c.col c.frame c.monic

/-- A sector at an archimedean embedding. The exponents of the regular
singular estimate and the metric estimate are enlarged to a common a.
B bounds the logarithm of the inverse boundary coordinate. -/
structure Sector (x B a N : ℝ) where
  s : ℕ
  t : Fin s → ℝ
  t_nn : ∀ i, 0 ≤ t i
  mult : Fin s → ℕ
  positive : ∀ i, 1 ≤ mult i
  boundary : (∑ i, (mult i : ℝ) * t i) ≤ B
  flat : ℝ
  flat_nn : 0 ≤ flat
  metric : flat ≤ exp (a * (1 + ∑ i, log (1 + t i))) * N
  regular : x ≤ exp (a * (1 + ∑ i, t i)) * flat

theorem Sector.estimate {x B a N : ℝ} (c : Sector x B a N) (ha : 0 ≤ a) (hn : 0 ≤ N) :
    x ≤ exp (2*a*B + (2*a + log (1+N))) := by
  have ht : (∑ i, c.t i) ≤ B := by
    refine le_trans (Finset.sum_le_sum ?_) c.boundary
    intro i _
    exact le_mul_of_one_le_left (c.t_nn i) (by exact_mod_cast c.positive i)
  have hl : (∑ i, log (1+c.t i)) ≤ B := by
    refine le_trans (Finset.sum_le_sum ?_) ht
    intro i _
    have e := Real.log_le_sub_one_of_pos (show 0 < 1+c.t i by linarith [c.t_nn i])
    linarith
  have hx := c.regular.trans (mul_le_mul_of_nonneg_left c.metric (exp_pos _).le)
  rw [← mul_assoc, ← exp_add] at hx
  calc
    _ ≤ _ := hx
    _ ≤ exp (2*a*B + 2*a) * (1+N) := by
      apply mul_le_mul _ (by linarith) hn (exp_pos _).le
      rw [exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left ht ha, mul_le_mul_of_nonneg_left hl ha]
    _ = _ := by rw [← add_assoc, exp_add _ (log _), exp_log (by positivity)]

/-- The two parts of a height estimate use independent charts and may
have different exponents. -/
theorem pure_integral {z : F} {p : Profile F} {H a N : ℝ} (m : ℕ)
    (ha : 0 ≤ a) (hn : 0 ≤ N) (hp : p.Fits H)
    (fin : ∀ w : FinitePlace F, CurveChart w z m (p.fin w))
    (inf : ∀ v : InfinitePlace F, Sector (v z) (p.arch v) a N) :
    height z ≤ ((m : ℝ) + 2*a)*H + (2*a + log (1+N)) := by
  have ha' : 0 ≤ (m : ℝ) + 2*a := by positivity
  have hlog := Real.log_nonneg (show 1 ≤ 1+N by linarith)
  have hcost : 0 ≤ 2*a + log (1+N) := by positivity
  apply ((hp.scale ha').add (Profile.infinity_fits F _ hcost)).height_le
  constructor
  · intro v
    apply ((inf v).estimate ha hn).trans
    change _ ≤ exp (((m : ℝ) + 2*a) * p.arch v + (2*a + log (1+N)))
    rw [exp_le_exp]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (p.arch_nn v)]
  · intro w
    apply ((fin w).estimate (p.fin_nn w)).trans
    change _ ≤ exp (((m : ℝ) + 2*a) * p.fin w + 0)
    rw [exp_le_exp]
    nlinarith [mul_nonneg ha (p.fin_nn w)]

/-- A denominator D changes the norm term by at most log D and
division by D changes the absolute height by at most h(D). -/
theorem pure_rational {z D : F} {p : Profile F} {H a N d : ℝ} (m : ℕ)
    (ha : 0 ≤ a) (hn : 0 ≤ N) (hp : p.Fits H)
    (hD : D ≠ 0) (hd : 1 ≤ d) (hdD : height D ≤ log d)
    (fin : ∀ w : FinitePlace F, CurveChart w (D*z) m (p.fin w))
    (inf : ∀ v : InfinitePlace F, Sector (v (D*z)) (p.arch v) a (d*N)) :
    height z ≤ ((m : ℝ) + 2*a)*H + 2*a + log (1+N) + 2*log d := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have h := pure_integral m ha (mul_nonneg hd'.le hn) hp fin inf
  have b := height_div (D*z) D
  rw [mul_div_cancel_left₀ _ hD] at b
  have hilog : log (1+d*N) ≤ log d + log (1+N) := by
    rw [← log_mul hd'.ne' (by positivity)]
    apply Real.log_le_log (by positivity)
    linarith
  linarith

end Periods.Heights
