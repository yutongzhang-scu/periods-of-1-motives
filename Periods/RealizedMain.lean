import Periods.PacketSelection

/-! # Main theorem for the two realization functors

The hypotheses are split into those about the tensor category and those
about the family of comparisons. The comparison family is independent
of the quotient being considered. All lower bounds, the selected
point, and the tangent inclusion are conclusions. -/
noncomputable section
open Module Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Realization
open Transport

variable {n : Type} [Fintype n] [DecidableEq n] {F : Ground}
    {M : SumRealization} {N : Object n}

/-- Analytic coordinates for a sum after adjoining the two Tate
summands. The real and complex comparison data use the same marking. -/
structure Variation (F : Ground) (M : SumRealization) where
  B : Type
  [nb : NormedAddCommGroup B]
  [sb : NormedSpace ℂ B]
  [fb : FiniteDimensional ℂ B]
  E : Type
  [ne : NormedAddCommGroup E]
  [se : NormedSpace ℂ E]
  x : B
  Φ : B → Sq M.index
  connection : FlatConnection F M.index
  chart : ComparisonChart connection M.M.comparison Φ x
  actions : B → Bool → Sq M.index
  atBase : actions x = M.actions
  experiments : Experiments E Φ x actions

attribute [instance] Variation.nb Variation.sb Variation.fb Variation.ne Variation.se

namespace Variation
variable (p : Variation F M)

def spread (a : p.experiments.Inputs) : Spread F M.M.comparison (tangent M.M.MT) where
  E := p.E
  B := p.B
  Φ := p.Φ
  x := p.x
  connection := p.connection
  chart := p.chart
  hp := M.M.iso
  ι := Bool
  Y := p.actions p.x
  indices := by rw [p.atBase]; exact M.deligne.2
  realization := by rw [p.atBase]; exact M.lie
  family := Classical.choice (p.experiments.family a)

theorem differential (a : p.experiments.Inputs) :
    tangent M.M.MT ≤ (fderiv ℂ p.Φ p.x).toLinearMap.range ∧
    dimension M.M.MT ≤ finrank ℂ (fderiv ℂ p.Φ p.x).toLinearMap.range ∧
      finrank ℂ (fderiv ℂ p.Φ p.x).toLinearMap.range ≤ finrank ℂ p.B :=
  ⟨(p.spread a).inclusion, Submodule.finrank_mono (p.spread a).inclusion,
    LinearMap.finrank_range_le _⟩

/-- Dropping the Tate summands by naturality of comparison and
surjectivity of the map on Lie algebras. -/
theorem project (a : p.experiments.Inputs)
    {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    (u : p.B → D) (Ψ : D → Sq n) (R : Sq M.index →L[ℂ] Sq n)
    (du : DifferentiableAt ℂ u p.x) (dΨ : DifferentiableAt ℂ Ψ (u p.x))
    (naturality : Ψ ∘ u =ᶠ[𝓝 p.x] R ∘ p.Φ)
    (image : (tangent M.M.MT).map R.toLinearMap = tangent N.MT) :
    tangent N.MT ≤ (fderiv ℂ Ψ (u p.x)).toLinearMap.range :=
  (p.spread a).summand u Ψ R du dΨ naturality image

end Variation

/-- Coordinates of the Betti and de Rham fiber functors. The indices
of the sums label the admissible generators in the specified category.
The two named external statements are displayed separately below. -/
structure Realizations (F : Ground) where
  Objects : Type
  index : Objects → Type
  [f : ∀ N, Fintype (index N)]
  [d : ∀ N, DecidableEq (index N)]
  obj : ∀ N, Object (index N)
  Sums : Type
  gen : Sums → SumRealization

attribute [instance] Realizations.f Realizations.d

namespace Realizations
variable (R : Realizations F)

def Andre : Prop := ∀ N, (R.obj N).MT = (R.obj N).Gal

def Tannakian : Prop :=
  ∀ N, ∃ i, Nonempty (Generated F (R.gen i) (R.obj N))

/-- The spreading and arithmetic hypotheses are kept separate from
both group identifications. -/
structure Comparisons (hf : FinTrdeg ℚ F) where
  family : ∀ i, Variation F (R.gen i)
  estimates : ∀ i, (family i).experiments.Inputs

def LocalTheory : Prop := ∀ hf : FinTrdeg ℚ F, Nonempty (R.Comparisons hf)

theorem main (andre : R.Andre) (tann : R.Tannakian) (loc : R.LocalTheory) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) ∧
      dimension (R.obj N).MT = dimension (R.obj N).Gal := by
  refine ⟨?_,congrArg dimension (andre N)⟩
  by_cases hf : FinTrdeg ℚ F
  · obtain ⟨i,⟨q⟩⟩ := tann N
    obtain ⟨v⟩ := loc hf
    exact q.bound ((v.family i).spread (v.estimates i))
  · exact infinite_base F (R.obj N).comparison _ hf

theorem fixed [Algebra.IsAlgebraic ℚ F]
    (andre : R.Andre) (tann : R.Tannakian) (loc : R.LocalTheory) (N : R.Objects)
    (torsor : Algebra.trdeg F (IntermediateField.adjoin F (entries (R.obj N).comparison)) ≤
      (dimension (R.obj N).Gal : Cardinal)) :
    Algebra.trdeg ℚ (periodField F (R.obj N).comparison) = dimension (R.obj N).MT := by
  rw [← andre N] at torsor
  exact equality_of_torsor F _ _ (R.main andre tann loc N).1 torsor

theorem allone (F : Ground) (R : Realizations (closedBase F))
    (andre : R.Andre) (tann : R.Tannakian) (loc : R.LocalTheory) (N : R.Objects) :
    (dimension (R.obj N).MT : Cardinal) ≤ Algebra.trdeg ℚ (periodField F (R.obj N).comparison) :=
  lower_bound_descends_from_closedBase F _ _ (R.main andre tann loc N).1

end Realizations
end Periods.Realization
