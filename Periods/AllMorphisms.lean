import Periods.CartierRecovery

/-! # Height of a morphism of general 1-motives (Corollary 4.3)

The two smaller rational maps are taken directly from the input
Betti matrix. Each has its own relative presentation. The same
bound for the full array works on every algebraic point of the
fixed chart. No coefficient field occurs in the final constant. -/
noncomputable section
namespace Periods.Heights
open TwoSquares

variable {F : Type} [Field F] [NumberField F]
    {Y Z I J U V P Q : Type} [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
    [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
    {H H' B : ℝ}

/-- Ranks and constants fixed before specialization. -/
structure Sizes where
  a : ℕ
  b : ℕ
  u : ℕ
  w : ℕ
  i : ℕ
  j : ℕ
  r : ℕ
  n : ℕ

namespace Sizes
variable (s : Sizes)

def cost (y z : ℕ) (B : ℝ) :=
  relativeCost s.r s.n s.u s.w s.j (s.a+s.i) (s.b+s.j) y z B

theorem cost_nn (y z : ℕ) (h : 0 ≤ B) : 0 ≤ s.cost y z B :=
  relativeCost_nn _ _ _ _ _ _ _ _ _ h

abbrev Data (T : Matrix Y Z ℚ) (S : Matrix Y Z F) (B H : ℝ) :=
  IntegralMap (Fin s.a) (Fin s.b) (Fin s.u) (Fin s.w) (Fin s.i) (Fin s.j)
    (cleared T) ((denominator T:F) • S) s.r s.n B H

variable {s} {T : Matrix Y Z ℚ} {S : Matrix Y Z F}

theorem bound (p : s.Data T S B H) (hB : 0 ≤ B) (hh : 0 ≤ H) :
    matHeight S ≤ s.cost (Fintype.card Y) (Fintype.card Z) B * (1+H+matHeight T) := by
  simpa only [cost,Fintype.card_sum,Fintype.card_fin] using relativeheight p hB hh

theorem bounds (p : s.Data T S B H') (hB : 0 ≤ B) (hh : 0 ≤ H') (h : H' ≤ B*(1+H))
    (base : 0 ≤ H) {t : ℝ} (ht : matHeight T ≤ t) :
    Entries S (s.cost (Fintype.card Y) (Fintype.card Z) B * (1+B) * (1+H+t)) := by
  apply Entries.of_joint
  apply (bound p hB hh).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (s.cost_nn _ _ hB)
  have ht0 := (mat_nonneg T).trans ht
  linarith [mul_nonneg hB ht0]

end Sizes

variable [DecidableEq Y] [DecidableEq Q] [DecidableEq U]
    {T : Matrix Y Z ℚ} {S : Matrix Y Z F} {A : Matrix I J F} {D : Matrix V U F}
    {s t : Sizes}

def allCost (s t : Sizes) (y z i j u v p q : ℕ) (B : ℝ) :=
  (y:ℝ)*z * recoveryCost i j u v p q B (s.cost i j B * (1+B)) (t.cost v u B * (1+B))

/-- The coordinate lift along a fixed finite cover costs at most
B(1+H). The map to the abelian part is the weight quotient and the
dual map is the transpose of the restriction to the semi-abelian part. -/
theorem allmorphismheights (p : TwoSquares S A D P Q)
    (rows : I → Y) (cols : J → Z) (grows : U → Y) (gcols : V → Z)
    (abelian : s.Data (T.submatrix rows cols) A B H')
    (dual : t.Data (T.submatrix grows gcols).transpose D B H')
    (frame : p.Frames B (1+H)) (hB : 0 ≤ B) (hh : 0 ≤ H)
    (hp : 0 ≤ H') (cover : H' ≤ B*(1+H)) :
    matHeight S ≤ allCost s t (Fintype.card Y) (Fintype.card Z) (Fintype.card I)
      (Fintype.card J) (Fintype.card U) (Fintype.card V) (Fintype.card P) (Fintype.card Q) B *
      (1+H+matHeight T) := by
  have ha := Sizes.bounds abelian hB hp cover hh (submatrix_le T rows cols)
  have hd := Sizes.bounds dual hB hp cover hh
    ((transpose_le _).trans (submatrix_le T grows gcols))
  have hf := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := 1+H) (mat_nonneg T)) hB
  have f : p.Frames B (1+H+matHeight T) :=
    ⟨frame.a.mono hf,frame.b.mono hf,frame.g.mono hf,frame.h.mono hf,
      frame.q.mono hf,frame.s.mono hf,frame.left.mono hf,frame.right.mono hf⟩
  have h := (p.bound (by linarith [mat_nonneg T]) f ha hd).joint
  rw [allCost,mul_assoc ((Fintype.card Y:ℝ)*Fintype.card Z)]
  exact h

/-- The finitely many strata may have different frame constants. -/
theorem uniform_strata {ι X : Type} [Fintype ι] (c : ι → ℝ) (a b : X → ℝ)
    (hb : ∀ x, 0 ≤ b x) (h : ∀ x, ∃ i, a x ≤ c i * b x) :
    ∃ C > 0, ∀ x, a x ≤ C * b x := by
  refine ⟨1+∑ i, |c i|,by positivity,?_⟩
  intro x
  obtain ⟨i,hi⟩ := h x
  have l : |c i| ≤ ∑ j, |c j| :=
    Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact hi.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self (c i)]) (hb x))

end Periods.Heights
