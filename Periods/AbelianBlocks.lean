import Periods.RelationMatrix
import Periods.PolarizedHeight

/-! # The diagonal and off-diagonal blocks of a relative morphism

The pure map is read from an integral Hodge tensor in End H₁(A × B).
The lattice block and the marked-point relation then give the
remaining bound, including a zero abelian part or empty lattice. -/
noncomputable section
open Real
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F]
    {A D U W I J Y Z : Type}
    [Fintype A] [Fintype D] [Fintype U] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y] [Fintype Z] {n r : ℕ}
    {T : Matrix Y Z ℤ} {df : Matrix D A F} {B H : ℝ}

def abelianCost (B : ℝ) := B*(1+B)

theorem abelianCost_nn (hB : 0 ≤ B) : 0 ≤ abelianCost B := by
  unfold abelianCost
  positivity

/-- Integral endomorphism tensor in the product polarization. An
entry in this block is either zero or an entry of the Betti map.
The zero map is also allowed without a positive-dimensional family. -/
structure EndTensor (T : Matrix Y Z ℤ) (df : Matrix D A F) (B H : ℝ) where
  baseDim : ℕ
  p : PolarizedFiber ((A ⊕ D) × (A ⊕ D)) (Fin baseDim) F
  cost : arrayHeight p.point ≤ H
  norm : normFactor p.polarization ≤ B
  fixed : p.Goel B
  t : p.typeZero
  coordinates : ∀ i, t.val i = 0 ∨ ∃ a b, t.val i = (T a b : ℚ)
  restriction : ∀ i j, df i j = p.deRham t (Sum.inr i,Sum.inl j)

theorem EndTensor.bound (p : EndTensor T df B H) (hB : 0 ≤ B) (hh : 0 ≤ H) :
    matHeight df ≤ abelianCost B * integralBudget T H := by
  have integral (i) : ∃ z : ℤ, p.t.val i = z := by
    rcases p.coordinates i with h|⟨a,b,h⟩
    · exact ⟨0,by simpa using h⟩
    · exact ⟨_,h⟩
  have bound (i) : |(p.t.val i : ℝ)| ≤ (supEntry T : ℝ) := by
    rcases p.coordinates i with h|⟨a,b,h⟩
    · simp [h]
    · rw [h,Rat.cast_intCast,← Int.norm_eq_abs,int_norm_eq]
      exact_mod_cast entry_sup T a b
  have hn := (polarized_norm _ _ (p.p.norm_nn p.t) (Nat.cast_nonneg _) (p.p.norm_sq p.t) bound).trans
    (mul_le_mul_of_nonneg_right p.norm (Nat.cast_nonneg _))
  have log := log_norm_budget (p.p.norm_nn p.t) hB (Nat.cast_nonneg _) hn
  have lim := array_comp (p.p.deRham p.t) (fun i : D × A => (Sum.inr i.1,Sum.inl i.2))
  have eq : (fun i : D × A => df i.1 i.2) =
      p.p.deRham p.t ∘ (fun i : D × A => (Sum.inr i.1,Sum.inl i.2)) :=
    funext (fun _ => p.restriction _ _)
  unfold matHeight
  rw [eq]
  apply (lim.trans (p.p.integral p.fixed p.t integral)).trans
  rw [abelianCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have h := mul_le_mul_of_nonneg_left (budget_one T hh) hB
  unfold integralBudget at *
  linarith [p.cost]

theorem zero_height (F : Type) [Field F] [NumberField F] : height (0:F) = 0 := by
  simp [height,Height.logHeight₁_zero]

theorem abelian_bound (p : df = 0 ∨ Nonempty (EndTensor T df B H))
    (hB : 0 ≤ B) (hh : 0 ≤ H) : matHeight df ≤ abelianCost B * integralBudget T H := by
  rcases p with rfl | hp
  · have h : Entries (0 : Matrix D A F) 0 := fun _ _ => (zero_height F).le
    have eq := h.joint
    rw [mul_zero] at eq
    exact eq.trans (mul_nonneg (abelianCost_nn hB) (zero_le_one.trans (budget_one T hh)))
  · exact (Classical.choice hp).bound hB hh

theorem sub_sup (T : Matrix Y Z ℤ) (u : J → Y) (v : I → Z) :
    supEntry (T.submatrix u v) ≤ supEntry T :=
  Finset.sup_le (fun _ _ => entry_sup T _ _)

omit [Fintype I] [Fintype J] in
theorem lattice_entries (T : Matrix Y Z ℤ) (u : J → Y) (v : I → Z) (hh : 0 ≤ H) :
    Entries ((T.submatrix u v).map (Int.cast : ℤ → F)) (integralBudget T H) := by
  intro i j
  have h := entry_sup T (u i) (v j)
  apply (int_log_height F (T (u i) (v j)) (show 1 ≤ 2+(supEntry T:ℝ) by
    linarith [Nat.cast_nonneg (α := ℝ) (supEntry T)]) ((Nat.cast_le.mpr h).trans (by linarith))).trans
  unfold integralBudget
  linarith

def deltaCost (r n u w s : ℕ) (B : ℝ) :=
  relationCost r n u w s B * (1+abelianCost B)

theorem deltaCost_nn (r n u w s : ℕ) (hB : 0 ≤ B) : 0 ≤ deltaCost r n u w s B :=
  mul_nonneg (relationCost_nn _ _ _ _ _ hB) (add_nonneg zero_le_one (abelianCost_nn hB))

theorem delta_entries (u : J → Y) (v : I → Z) (k : W → D) (l : U → A)
    {Δ : Matrix W I F} (p : Relations (T.submatrix u v) (df.submatrix k l) Δ r n B H)
    (hB : 0 ≤ B) (hh : 0 ≤ H)
    (hdf : matHeight df ≤ abelianCost B * integralBudget T H) :
    Entries Δ (deltaCost r n (Fintype.card U) (Fintype.card W) (Fintype.card J) B *
      integralBudget T H) := by
  apply (p.entries hB hh).mono
  rw [deltaCost,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (relationCost_nn _ _ _ _ _ hB)
  have h := (submatrix_le df k l).trans hdf
  have a := Real.log_le_log (by positivity : 0 < 2+(supEntry (T.submatrix u v) : ℝ))
    (add_le_add le_rfl (Nat.cast_le.mpr (sub_sup T u v)))
  unfold integralBudget at *
  linarith

end Periods.Heights
