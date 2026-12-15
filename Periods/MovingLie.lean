import Periods.GermTransport
import Periods.MaurerCartan
import Periods.MainTheorem
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Varying rational Lie algebras in a fixed marking

Use the smallest rational Lie algebra containing both infinitesimal Hodge
actions after complexification. Its identification with the Lie algebra
of the Mumford–Tate group is a separate algebraic group question.
-/
noncomputable section
open Filter Topology Module
open scoped Matrix.Norms.Operator
namespace Periods.Transport
variable {m : Type} [Fintype m] [DecidableEq m]

/-- Span of the rational matrices in the chosen coordinates. -/
def complexify (A : Submodule ℚ (Matrix m m ℚ)) : Submodule ℂ (Sq m) :=
  Submodule.span ℂ (betti '' (A : Set (Matrix m m ℚ)))

/-- Infinitesimal generation condition, with an arbitrary family of generators. -/
def generated {ι : Type} (Y : ι → Sq m) (L : Submodule ℂ (Sq m)) : Prop :=
  ∀ A : Submodule ℚ (Matrix m m ℚ),
    (∀ a ∈ A, ∀ b ∈ A, a*b-b*a ∈ A) →
    (∀ i, Y i ∈ complexify A) → L ≤ complexify A

theorem rational_hull (ω : MaurerCartanForm ℚ ℂ m) :
    complexify ω.constantImage ≤ ω.form.range := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  exact ha

/-- All rational subspaces already inside the form image are inside the
same complex subspace. This permits a different rational group at every scale. -/
theorem limit_inclusion (ω : MaurerCartanForm ℚ ℂ m)
    {ι : Type} {Y : ι → Sq m} {L : Submodule ℂ (Sq m)}
    (minimal : generated Y L) (Yp : ℕ → ι → Sq m)
    (lim : ∀ i, Tendsto (fun n => Yp n i) atTop (𝓝 (Y i)))
    (J : ℕ → Submodule ℚ (Matrix m m ℚ))
    (hJ : ∀ᶠ n in atTop, complexify (J n) ≤ ω.form.range)
    (action : ∀ᶠ n in atTop, ∀ i, Yp n i ∈ complexify (J n)) :
    L ≤ ω.form.range := by
  refine le_trans (minimal ω.constantImage
    (fun _ ha _ hb => ω.constantImage_commutator ha hb) ?_) (rational_hull ω)
  intro i
  apply (complexify ω.constantImage).closed_of_finiteDimensional.mem_of_tendsto (lim i)
  filter_upwards [hJ, action] with n hn h
  have ha : J n ≤ ω.constantImage := by
    intro a hmem
    exact hn (Submodule.subset_span (Set.mem_image_of_mem betti hmem))
  exact (Submodule.span_mono (Set.image_mono ha)) (h i)

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Φ : B → Sq m} {x : B} {D : B →L[ℂ] Sq m}

/-- The remaining hypotheses after choosing the auxiliary degrees.
In particular, failure of a germ must imply the stated jet estimate.
The points here have already been selected by a mean-order estimate. -/
structure Sample (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Φ : B → Sq m) (x : B) (N L u d : ℕ) where
  chart : Chart E B (Sq m) Φ x
  z : E
  inside : z ∈ chart.U
  rational : Submodule ℚ (Matrix m m ℚ)
  represented : complexify rational = chart.J.toLinearMap.range
  dim : ℕ
  q : ℕ
  flag : ℕ → ℕ
  bounded : dim ≤ N
  hilbert : (d+dim).choose dim ≤ q
  jets : ¬ (Φ ∘ chart.lift =ᶠ[𝓝 z] chart.ψ) → 1 ≤ dim ∧ ∀ j, 1 ≤ j → j ≤ L*d →
    q + (dim+(j-u)-1).choose dim ≤ flag j + (dim+j-1).choose dim
  mean : 2 * (∑ i ∈ Finset.range (L*d), flag (i+1)) < L*d*q

/-- Conditional synthesis of §§2 and 6. No input inclusion of the target
Lie algebra in the image is required. The chart, jet, generation and
flatness hypotheses remain substantial mathematical obligations. -/
theorem quotient_of_samples {F : Ground} {P : Sq m}
    {p n k : Type} [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n] [Fintype k]
    {T : Tensor P p} {A : Submodule ℂ (Sq m)}
    (S : Subquotient F T A n k) (hp : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (ω : MaurerCartanForm ℚ ℂ m) (form : ω.form = theta F P dC)
    (dΦ : HasFDerivAt Φ D x) (tangent : D.toLinearMap.range = ω.form.range)
    {ι : Type} {Y : ι → Sq m} (minimal : generated Y A)
    (N L u : ℕ) (hN : 0 < N)
    (samples : ∀ᶠ d : ℕ in atTop, ∃ (c : ℕ → Sample E Φ x N L u d)
      (Yp : ℕ → ι → Sq m), (∀ i, Tendsto (fun l => Yp l i) atTop (𝓝 (Y i))) ∧
      ∀ᶠ l in atTop, ∀ i, Yp l i ∈ complexify (c l).rational) :
    A ≤ LinearMap.range (theta F P dC) ∧
      (finrank ℂ S.action.range : Cardinal) ≤ Algebra.trdeg ℚ (periodField F S.periods) := by
  obtain ⟨d, hd, c, Yp, lim, act⟩ :=
    ((jet_transport (E := E) N L u hN dΦ).and samples).exists
  suffices h : A ≤ LinearMap.range (theta F P dC) from ⟨h, S.period_bound hp dC h⟩
  rw [← form]
  apply limit_inclusion ω minimal Yp lim (fun l => (c l).rational) _ act
  apply Eventually.of_forall
  intro l
  rw [(c l).represented, ← tangent]
  exact (hd _ _ (c l).inside _ _ (c l).bounded (c l).hilbert _
    (c l).jets (c l).mean).2

end Periods.Transport
