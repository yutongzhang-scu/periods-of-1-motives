import Periods.RelativeMorphism

/-! # Recovering a morphism from two relative morphisms (§4)

The two de Rham kernels are W₋₂ and F⁰. Their intersection is zero
because the torus has type (−1,−1). The duality equation is the
matrix identity for the perfect functorial pairing of Bertapelle,
Theorem 4.3. We derive the recovery formula. -/
noncomputable section
open Module Matrix
namespace Periods.Heights
variable {F : Type} [Field F]
    {Y Z I J U V P Q : Type} [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
    [Fintype U] [Fintype V] [Fintype P] [Fintype Q]
    {H B : ℝ}

omit [Fintype I] [Fintype J] in
theorem separate (a : Matrix I Y F) (b : Matrix J Y F)
    (h : Disjoint a.mulVecLin.ker b.mulVecLin.ker) :
    Function.Injective (fun y => (a.mulVecLin y,b.mulVecLin y)) := by
  intro x y eq
  have l : x-y ∈ a.mulVecLin.ker := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact congrArg Prod.fst eq
  have r : x-y ∈ b.mulVecLin.ker := by
    rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
    exact congrArg Prod.snd eq
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp h _ l r)

/-- The two natural squares and the inverse matrices on the
corresponding algebraic charts. The last equation is duality on
the semi-abelian part. -/
structure TwoSquares (S : Matrix Y Z F) (A : Matrix I J F) (D : Matrix V U F)
    (P Q : Type) [Fintype P] [Fintype Q] [DecidableEq Y] [DecidableEq Q] [DecidableEq U] where
  abTarget : Matrix I Y F
  abSource : Matrix J Z F
  lieTarget : Matrix P Y F
  lieSource : Matrix Q Z F
  recoverA : Matrix Y I F
  recoverG : Matrix Y P F
  recover : recoverA * abTarget + recoverG * lieTarget = 1
  abelian : abTarget * S = A * abSource
  onLie : Matrix P Q F
  lie : lieTarget * S = onLie * lieSource
  onGroup : Matrix U V F
  quotientTarget : Matrix P U F
  quotientSource : Matrix Q V F
  sectionLie : Matrix V Q F
  sectionEq : quotientSource * sectionLie = 1
  quotient : quotientTarget * onGroup = onLie * quotientSource
  pairTarget : Matrix U U F
  pairSource : Matrix V V F
  invPair : Matrix U U F
  perfect : invPair * pairTarget = 1
  duality : pairTarget * onGroup = D.transpose * pairSource

variable [DecidableEq Y] [DecidableEq Q] [DecidableEq U]
    {S : Matrix Y Z F} {A : Matrix I J F} {D : Matrix V U F}

namespace TwoSquares
variable (p : TwoSquares S A D P Q)

omit [Fintype Z] in
theorem group_formula : p.onGroup = p.invPair * D.transpose * p.pairSource := by
  rw [Matrix.mul_assoc,← p.duality,← Matrix.mul_assoc,p.perfect,Matrix.one_mul]

omit [Fintype Z] in
theorem lie_formula : p.onLie = p.quotientTarget * p.onGroup * p.sectionLie := by
  rw [p.quotient,Matrix.mul_assoc,p.sectionEq,Matrix.mul_one]

omit [Fintype Z] in
theorem recover_formula :
    S = p.recoverA * A * p.abSource + p.recoverG * p.onLie * p.lieSource := by
  have t := congrArg (fun M => M*S) p.recover
  rw [Matrix.add_mul,Matrix.mul_assoc,Matrix.mul_assoc,p.abelian,p.lie,
    Matrix.one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc] at t
  exact t.symm

variable [NumberField F]
/-- Bounds for fixed frame and pairing maps only. -/
structure Frames (B H : ℝ) : Prop where
  a : Entries p.recoverA (B*H)
  b : Entries p.abSource (B*H)
  g : Entries p.recoverG (B*H)
  h : Entries p.lieSource (B*H)
  q : Entries p.quotientTarget (B*H)
  s : Entries p.sectionLie (B*H)
  left : Entries p.invPair (B*H)
  right : Entries p.pairSource (B*H)

def pairedCost (n m : ℕ) (B c : ℝ) := mulCost m (mulCost n B c) B

def recoveryCost (i j u v p q : ℕ) (B c d : ℝ) :=
  1 + pairedCost i j B c +
    pairedCost p q B (pairedCost u v B (pairedCost u v B d))

omit [Fintype Z] in
theorem bound {c d : ℝ} (big : 1 ≤ H) (f : p.Frames B H)
    (a : Entries A (c*H)) (dmap : Entries D (d*H)) :
    Entries S (recoveryCost (Fintype.card I) (Fintype.card J) (Fintype.card U)
      (Fintype.card V) (Fintype.card P) (Fintype.card Q) B c d * H) := by
  have hg := (f.left.mul dmap.transpose big).mul f.right big
  rw [← p.group_formula] at hg
  have hl := (f.q.mul hg big).mul f.s big
  rw [← p.lie_formula] at hl
  have a1 := (f.a.mul a big).mul f.b big
  have a2 := (f.g.mul hl big).mul f.h big
  rw [p.recover_formula]
  apply (a1.add a2).mono
  unfold recoveryCost pairedCost
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

end TwoSquares
end Periods.Heights
