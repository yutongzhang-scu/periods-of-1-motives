import Periods.OrderFlag
import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! # Restriction of the formal chart and construction of its jet filtration

The completed local ring of the ambient affine space is the formal
power series ring in the translated entries. Smoothness of the closed
subgroup identifies the kernel of restriction with the extension of
its polynomial ideal. The chosen formal coordinates are centered.
-/
noncomputable section
open Module MvPowerSeries
namespace Periods.Transport.Jets
open MatrixLocus PolynomialSpace
variable {m : Type} [Fintype m] [DecidableEq m] {l n d : ℕ} {I : Ideal (Pol m)}
  {w : Pol m →ₐ[ℂ] Series l} {g : Equations}

abbrev Ambient (m : Type) := MvPowerSeries (m × m) ℂ

def taylor (m : Type) [DecidableEq m] : Pol m →ₐ[ℂ] Ambient m :=
  MvPolynomial.aeval fun a => C ((1 : Sq m) a.1 a.2) + X a

theorem centered_subst {m l : ℕ} (z : Fin m → Series l)
    (h : ∀ i, (z i).constantCoeff = 0) (f : Series m) :
    f.order ≤ (f.subst z).order := by
  apply le_trans _ (le_order_subst (hasSubst_of_constantCoeff_zero h) f)
  have a : 1 ≤ ⨅ i, (z i).order := le_iInf (fun i => one_le_order_iff_constCoeff_eq_zero.mpr (h i))
  exact (one_mul f.order).symm.le.trans (mul_le_mul_left a _)

structure Completion (I : Ideal (Pol m)) (w : Pol m →ₐ[ℂ] Series l) where
  group : Ambient m →ₐ[ℂ] Series (PolynomialSpace.dimension I)
  source : Ambient m →ₐ[ℂ] Series l
  pull : ∀ f, source (taylor m f) = w f
  smooth : RingHom.ker group = Ideal.map (taylor m) I
  retract : Series (PolynomialSpace.dimension I) →ₐ[ℂ] Ambient m
  right : ∀ f, group (retract f) = f
  sourceCoords : Fin (PolynomialSpace.dimension I) → Series l
  centered : ∀ i, (sourceCoords i).constantCoeff = 0
  substitution : ∀ f, source (retract f) = f.subst sourceCoords

/-- Inputs for the same graph before varying the degree or the flag. -/
structure GraphData (g : Equations) (c : Completion I w) where
  ev : g.R →+* ℂ
  graph : g.ι → Ambient m
  base : ∀ i, coeff 0 (g.specialized (PolynomialSpace.dimension I) ev i) = 0
  image : ∀ i, c.source (graph i) = 0
  restrict : ∀ i, c.group (graph i) = g.specialized (PolynomialSpace.dimension I) ev i

variable (c : Completion I w)

omit [Fintype m] in
theorem Completion.generators (h : Elimination.byDegree I d) :
    RingHom.ker c.group = Ideal.span (Set.range (taylor m ∘ gen I d)) := by
  rw [c.smooth,Set.range_comp,← Ideal.map_span,generate I h]

omit [Fintype m] in
theorem Completion.allowed_eq (d j : ℕ) :
    allowed j c.source (taylor m ∘ gen I d) = allowed j w (gen I d) := by
  unfold allowed
  simp only [Function.comp_apply,c.pull]

omit [Fintype m] in
theorem Completion.vanishing_eq (d j : ℕ) :
    flag I w d j = vanishing j c.source (taylor m ∘ gen I d)
      ((taylor m).toLinearMap.comp (poly I d)) := by
  unfold flag vanishing
  rw [c.allowed_eq]
  ext x
  change read l j (w (poly I d x)) ∈ allowed j w (gen I d) ↔
    read l j (c.source (taylor m (poly I d x))) ∈ allowed j w (gen I d)
  rw [c.pull]

def Completion.chart (n : ℕ) (a : GraphData g c)
    (h : Elimination.byDegree I d)
    (bad : ∃ i, g.specialized (PolynomialSpace.dimension I) a.ev i ≠ 0) :
    LocalChart g (quotient I d) (flag I w d) (PolynomialSpace.dimension I) n where
  R := Ambient m
  l := l
  ι := equations I d
  group := c.group
  source := c.source
  representative := (taylor m).toLinearMap.comp (poly I d)
  gen := taylor m ∘ gen I d
  ideal := c.generators h
  retract := c.retract
  right := c.right
  centered := by
    intro j f hj
    rw [c.substitution]
    exact hj.trans (centered_subst _ c.centered f)
  ev := a.ev
  base := a.base
  graph := a.graph
  image := a.image
  restrict := a.restrict
  detects := bad
  flag := fun _ _ _ => c.vanishing_eq _ _

end Periods.Transport.Jets
