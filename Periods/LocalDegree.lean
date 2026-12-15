import Periods.AnalyticRestriction
import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! # Equations generating only at the identity

For the transport theorem the degree bound concerns the closed
subscheme near 1. A denominator nonzero at 1 becomes a unit in the
completion and cancels in the linearized equations. -/
noncomputable section
open Module NormedSpace
open scoped Matrix.Norms.Operator
namespace Periods.Transport
open MatrixLocus PolynomialSpace
variable {m : Type} [Fintype m] [DecidableEq m] {I : Ideal (Pol m)}
    {d e l : ℕ} {w : Pol m →ₐ[ℂ] Jets.Series l} {g : Jets.Equations}

def boundedPart (I : Ideal (Pol m)) (d : ℕ) :=
  Ideal.span {f | f ∈ I ∧ f.totalDegree ≤ d}

def LocalDegree (I : Ideal (Pol m)) (d : ℕ) : Prop :=
  ∀ f ∈ I, ∃ u, atMatrix 1 u ≠ 0 ∧ u*f ∈ boundedPart I d

omit [Fintype m] [DecidableEq m] in
theorem boundedPart_le : boundedPart I d ≤ I :=
  Ideal.span_le.mpr fun _ h => h.1

omit [Fintype m] [DecidableEq m] in
theorem boundedPart_gen : Elimination.byDegree (boundedPart I d) d := by
  apply le_antisymm
  · exact Ideal.span_le.mpr (fun _ h => Ideal.subset_span ⟨Ideal.subset_span h,h.2⟩)
  · exact boundedPart_le

namespace LocalDegree

omit [Fintype m] in
theorem global (h : Elimination.byDegree I d) : LocalDegree I d := by
  intro f hf
  refine ⟨1,by simp,?_⟩
  rw [one_mul]
  exact (show I ≤ boundedPart I d from h.le) hf

omit [Fintype m] in
theorem mono (h : LocalDegree I d) (hd : d ≤ e) : LocalDegree I e := by
  intro f hf
  obtain ⟨u,hu,hs⟩ := h f hf
  have le : boundedPart I d ≤ boundedPart I e := by
    apply Ideal.span_mono
    intro f hf
    exact ⟨hf.1,hf.2.trans hd⟩
  exact ⟨u,hu,le hs⟩

theorem tangent_eq (h : LocalDegree I d) (one : ∀ f ∈ I, atMatrix 1 f = 0) :
    tangent I = tangent (boundedPart I d) := by
  apply le_antisymm
  · exact fun _ hv f hf => hv f (boundedPart_le hf)
  intro V hv f hf
  obtain ⟨u,hu,hs⟩ := h f hf
  have a := hv _ hs
  simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,one f hf,zero_mul,add_zero] at a
  exact (mul_eq_zero.mp a).resolve_left hu

open Jets MvPowerSeries

omit [Fintype m] in
theorem at_one (f : Pol m) : constantCoeff (taylor m f) = atMatrix 1 f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [taylor,atMatrix]; exact constantCoeff_C _
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f a hf =>
    rw [map_mul,map_mul,hf,map_mul]
    simp [taylor,atMatrix]

omit [Fintype m] in
theorem map_eq (h : LocalDegree I d) :
    Ideal.map (taylor m) I = Ideal.map (taylor m) (boundedPart I d) := by
  apply le_antisymm _ (Ideal.map_mono boundedPart_le)
  apply Ideal.map_le_iff_le_comap.mpr
  intro f hf
  obtain ⟨u,hu,hs⟩ := h f hf
  have a := Ideal.mem_map_of_mem (taylor m) hs
  rw [map_mul] at a
  have hv : IsUnit (taylor m u) := by
    rw [isUnit_iff_constantCoeff,at_one,isUnit_iff_ne_zero]
    exact hu
  obtain ⟨v,hv⟩ := hv
  rw [← hv] at a
  have z := Ideal.mul_mem_left _ (↑v⁻¹) a
  rw [← mul_assoc,Units.inv_mul,one_mul] at z
  exact z

omit [Fintype m] in
theorem generators (h : LocalDegree I d) (c : Completion I w) :
    RingHom.ker c.group = Ideal.span (Set.range (taylor m ∘ gen I d)) := by
  rw [c.smooth,h.map_eq,Set.range_comp,← Ideal.map_span,range_gen]
  rfl

def chart (h : LocalDegree I d) (c : Completion I w) (n : ℕ) (a : GraphData g c)
    (bad : ∃ i, g.specialized (dimension I) a.ev i ≠ 0) :
    LocalChart g (quotient I d) (flag I w d) (dimension I) n where
  R := Ambient m
  l := l
  ι := equations I d
  group := c.group
  source := c.source
  representative := (taylor m).toLinearMap.comp (poly I d)
  gen := taylor m ∘ gen I d
  ideal := h.generators c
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

theorem logarithm {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
    (car : LogChart.Carlson) (h : LocalDegree (groupRelations J) d)
    {Z : Sq m} (eq : exp Z = LinearMap.toMatrix' g.val) (small : d * ‖Z‖ ≤ 1)
    (hg : g ∈ J) : Z ∈ tangent (groupRelations J) := by
  have one : ∀ f ∈ groupRelations J, atMatrix 1 f = 0 := by
    intro f hf
    exact MatrixLocus.mem.mp hf _ ⟨1,J.one_mem,LinearMap.toMatrix'_one⟩
  rw [h.tangent_eq one]
  apply LogChart.tangent_log car boundedPart_gen _ small
  intro n f hf
  apply MatrixLocus.mem.mp (boundedPart_le hf : f ∈ groupRelations J)
  refine ⟨g^n,J.pow_mem hg n,?_⟩
  rw [eq]
  change LinearMap.toMatrix' (↑(g^n) : End ℂ (m → ℂ)) = _
  rw [Units.val_pow_eq_pow_val]
  exact map_pow (LinearMap.toMatrixAlgEquiv' : End ℂ (m → ℂ) ≃ₐ[ℂ] Sq m) _ _

end LocalDegree
end Periods.Transport
