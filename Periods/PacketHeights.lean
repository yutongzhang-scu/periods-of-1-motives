import Periods.AllMorphisms

/-! # The height inputs on the original packet

The infinitesimal fixed spaces have integral spanning families. We
use those families directly. Their entry bound K is sufficient once
the scale is large. The statements below take one common height
allowance H ≥ 1 + h(point) + log K. The comparison coordinates
must actually be coordinates of the specified geometrical objects.
-/
noncomputable section
open Real
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F] {I J W : Type}
    [Fintype I] [Fintype J] [Fintype W] {K B H C : ℝ}

def pureCost (B : ℝ) := B * (B+2)

theorem polarized_packet (p : PolarizedFiber I W F) (t : p.typeZero)
    (v : I → ℤ) (eq : ∀ i, t.val i = v i) (size : ∀ i, ‖v i‖ ≤ K)
    (hK : 1 ≤ K) (base : 1 + arrayHeight p.point + log K ≤ H)
    (hB : 0 ≤ B) (hP : normFactor p.polarization ≤ B) (g : p.Goel B) :
    arrayHeight (p.deRham t) ≤ pureCost B * H := by
  have k := zero_le_one.trans hK
  have nn := p.norm_nn t
  have b : p.norm t ≤ B * K := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hP k)
    apply polarized_norm _ _ nn k (p.norm_sq t)
    intro i
    rw [eq,Rat.cast_intCast,← Int.norm_eq_abs]
    exact size i
  have d : log (1+p.norm t) ≤ B+log K := by
    apply le_trans (log_le_log (by positivity) (show 1+p.norm t ≤ (1+B)*K by nlinarith))
    rw [log_mul (by positivity) (by positivity)]
    exact add_le_add ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)) le_rfl
  have hh : 1 ≤ H := by linarith [array_nonneg p.point,log_nonneg hK]
  apply (p.integral g t (fun i => ⟨v i,eq i⟩)).trans
  rw [pureCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  nlinarith

theorem integral_matrix_packet (v : Matrix I J ℤ) (hK : 1 ≤ K)
    (hv : ∀ i j, ‖v i j‖ ≤ K) :
    matHeight (v.map (Int.cast : ℤ → ℚ)) ≤
      (Fintype.card I : ℝ) * Fintype.card J * log K := by
  apply Entries.joint
  intro i j
  exact int_log_height ℚ _ hK (by rw [← int_norm_eq]; exact hv i j)

def morphismCost (s : Sizes) (y z : ℕ) (B : ℝ) :=
  s.cost y z B * (1 + (y:ℝ)*z)

theorem relative_packet {s : Sizes} (v : Matrix I J ℤ) (S : Matrix I J F)
    (hK : 1 ≤ K) (hv : ∀ i j, ‖v i j‖ ≤ K) {a : ℝ} (ha : 0 ≤ a)
    (base : 1 + a + log K ≤ H) (hB : 0 ≤ B)
    (u : s.Data (v.map (Int.cast : ℤ → ℚ)) S B a) :
    matHeight S ≤ morphismCost s (Fintype.card I) (Fintype.card J) B * H := by
  apply (s.bound u hB ha).trans
  rw [morphismCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.cost_nn _ _ hB)
  rw [add_mul,one_mul]
  have low : 1+a ≤ H := by linarith [log_nonneg hK]
  exact add_le_add low ((integral_matrix_packet v hK hv).trans
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))

/-- Each constructor identifies the output with a coordinate in the
actual de Rham presentation. Only the fixed-family constants,
the point budget and the Betti size are required. -/
inductive Transported (F : Type) [Field F] [NumberField F] (K B H : ℝ) : F → Prop
  | polarized {i w : ℕ} (p : PolarizedFiber (Fin i) (Fin w) F)
      (t : p.typeZero) (v : Fin i → ℤ) (eq : ∀ j, t.val j = v j) (size : ∀ j, ‖v j‖ ≤ K)
      (base : 1 + arrayHeight p.point + log K ≤ H)
      (C : ℝ) (nn : 0 ≤ C) (cost : pureCost C ≤ B)
      (pol : normFactor p.polarization ≤ C) (goel : p.Goel C)
      (j : Fin i) : Transported F K B H (p.deRham t j)
  | morphism {y z : ℕ} (s : Sizes) (v : Matrix (Fin y) (Fin z) ℤ)
      (S : Matrix (Fin y) (Fin z) F) (size : ∀ i j, ‖v i j‖ ≤ K)
      (a : ℝ) (ha : 0 ≤ a) (base : 1 + a + log K ≤ H)
      (C : ℝ) (nn : 0 ≤ C) (cost : morphismCost s y z C ≤ B)
      (data : s.Data (v.map (Int.cast : ℤ → ℚ)) S C a)
      (i : Fin y) (j : Fin z) : Transported F K B H (S i j)

theorem Transported.bound {x : F} (h : Transported F K B H x) (hk : 1 ≤ K) (hh : 0 ≤ H) :
    height x ≤ B*H := by
  cases h with
  | polarized p t v eq size base C nn cost pol goel j =>
    exact (scalar_le _ j).trans ((polarized_packet p t v eq size hk base nn pol goel).trans
      (mul_le_mul_of_nonneg_right cost hh))
  | morphism s v S size a ha base C nn cost data i j =>
    have h := relative_packet v S hk size ha base nn data
    simp only [Fintype.card_fin] at h
    exact (entry_le S i j).trans (h.trans (mul_le_mul_of_nonneg_right cost hh))

end Periods.Heights
