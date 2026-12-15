import Periods.ComparisonChart
import Periods.Synthesis
import Periods.HodgeClosure

/-! # Consequences for a presented tensor quotient

A reduction, not a construction of the spreading or of the Betti and
de Rham realizations of arbitrary Nori motives. The finite transcendence
degree branch is the only one requiring the comparison data. -/
noncomputable section
open Module Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Transport

variable {m n k r ι : Type} [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] [Fintype k] [Fintype r] [DecidableEq r]
  {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  {P : Sq m} {F : Ground} {Y : ι → Sq m} {A : Submodule ℂ (Sq m)}
  {Φ : B → Sq m} {x : B} {T : Tensor P r}

/-- Data of the reduction on a finite-dimensional chart. -/
structure Spread (F : Ground) (P : Sq m) (A : Submodule ℂ (Sq m)) where
  E : Type
  [ne : NormedAddCommGroup E]
  [se : NormedSpace ℂ E]
  B : Type
  [nb : NormedAddCommGroup B]
  [sb : NormedSpace ℂ B]
  Φ : B → Sq m
  x : B
  connection : FlatConnection F m
  chart : ComparisonChart connection P Φ x
  hp : IsUnit P.det
  ι : Type
  Y : ι → Sq m
  indices : ∀ i, Y i * Y i = -Y i
  realization : A = HodgeWords.Lie Y
  family : Family E Φ x Y

attribute [instance] Spread.ne Spread.se Spread.nb Spread.sb
namespace Spread
variable (p : Spread F P A)

theorem minimal : generated p.Y A := by
  have h := HodgeWords.infinitesimal p.Y p.indices
  exact fun a ha hy => p.realization.le.trans (h a ha hy)

theorem inclusion : A ≤ (fderiv ℂ p.Φ p.x).toLinearMap.range := by
  rw [p.chart.tangent p.hp]
  exact p.family.inclusion (p.connection.form P p.hp) (p.chart.identity p.hp)
    p.chart.regular.hasFDerivAt
    (p.chart.tangent p.hp) p.minimal

theorem rank_bounds [FiniteDimensional ℂ p.B] :
    finrank ℂ A ≤ finrank ℂ (fderiv ℂ p.Φ p.x).toLinearMap.range ∧
    finrank ℂ (fderiv ℂ p.Φ p.x).toLinearMap.range ≤ finrank ℂ p.B :=
  ⟨Submodule.finrank_mono p.inclusion, LinearMap.finrank_range_le _⟩

/-- Chain rule for projecting out the auxiliary summands. The map R
is the block projection in Betti coordinates. -/
theorem summand (u : p.B → B) (Ψ : B → Sq n) (R : Sq m →L[ℂ] Sq n)
    (du : DifferentiableAt ℂ u p.x) (dΨ : DifferentiableAt ℂ Ψ (u p.x))
    (pullback : Ψ ∘ u =ᶠ[𝓝 p.x] R ∘ p.Φ)
    {L : Submodule ℂ (Sq n)} (surj : A.map R.toLinearMap = L) :
    L ≤ (fderiv ℂ Ψ (u p.x)).toLinearMap.range := by
  have e := (dΨ.hasFDerivAt.comp p.x du.hasFDerivAt).unique
    ((R.hasFDerivAt.comp p.x p.chart.regular.hasFDerivAt).congr_of_eventuallyEq pullback)
  rw [← surj]
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨w,rfl⟩ := p.inclusion hv
  exact ⟨fderiv ℂ u p.x w, DFunLike.congr_fun e w⟩

include p in
theorem bound (S : Subquotient F T A n k) :
    (finrank ℂ S.action.range : Cardinal) ≤ Algebra.trdeg ℚ (periodField F S.periods) := by
  have h := p.inclusion.trans_eq (p.chart.tangent p.hp)
  exact S.period_bound p.hp (p.connection.differential P) h

end Spread

/-- A tensor presentation in coordinates. The equality image is the
Tannakian identification, and is not derived from the matrix calculus. -/
structure Presentation (F : Ground) (Q : Sq n) (L : Submodule ℂ (Sq n)) where
  m : Type
  [fm : Fintype m]
  [dm : DecidableEq m]
  r : Type
  [fr : Fintype r]
  [dr : DecidableEq r]
  k : Type
  [fk : Fintype k]
  P : Sq m
  A : Submodule ℂ (Sq m)
  T : Tensor P r
  S : Subquotient F T A n k
  periods : S.periods = Q
  image : S.action.range = L
  spread : Spread F P A

variable {Q : Sq n} {L : Submodule ℂ (Sq n)}

/-- The unconditional branch does not require a presentation, any
packet data or any assumptions about the dimension of the base. -/
theorem presented_bound
    (finite : FinTrdeg ℚ F → Nonempty (Presentation F Q L)) :
    (finrank ℂ L : Cardinal) ≤ Algebra.trdeg ℚ (periodField F Q) := by
  by_cases h : FinTrdeg ℚ F
  · obtain ⟨p⟩ := finite h
    let := p.fm
    let := p.dm
    let := p.fr
    let := p.dr
    let := p.fk
    have hb := p.spread.bound p.S
    rw [p.periods, p.image] at hb
    exact hb
  · exact infinite_base F Q _ h

theorem presented_motivic_bound
    (finite : FinTrdeg ℚ F → Nonempty (Presentation F Q L))
    {G : Submodule ℂ (Sq n)} (andre : L ≃ₗ[ℂ] G) :
    (finrank ℂ L : Cardinal) ≤ Algebra.trdeg ℚ (periodField F Q) ∧
    finrank ℂ L = finrank ℂ G :=
  ⟨presented_bound finite, andre.finrank_eq⟩

theorem presented_fixed [Algebra.IsAlgebraic ℚ F]
    (finite : FinTrdeg ℚ F → Nonempty (Presentation F Q L))
    (torsor : Algebra.trdeg F (IntermediateField.adjoin F (entries Q)) ≤ (finrank ℂ L : Cardinal)) :
    Algebra.trdeg ℚ (periodField F Q) = finrank ℂ L :=
  equality_of_torsor F Q _ (presented_bound finite) torsor

theorem presented_allone
    (finite : FinTrdeg ℚ (closedBase F) → Nonempty (Presentation (closedBase F) Q L)) :
    (finrank ℂ L : Cardinal) ≤ Algebra.trdeg ℚ (periodField F Q) :=
  lower_bound_descends_from_closedBase F Q _ (presented_bound finite)

end Periods.Transport
