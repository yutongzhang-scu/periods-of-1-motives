import Periods.AlgebraicGerms

/-! # Generic directions are realized by arcs, simultaneously for all relations

Every finite tuple of elements of a finite transcendence degree field
admits an analytic arc through the point with the prescribed derivative.
The coefficient ring is moved by a ring homomorphism to germs. The
Noetherian argument is needed to choose one common neighborhood.
-/
noncomputable section
open Filter Topology MvPolynomial
namespace Periods.Realization.ArcLift
open Periods.Realization.Affine

variable {E : Type} [Field E] [CharZero E] [Algebra E ℂ]
  {ι : Type} {D : AmbientDer}

omit [Algebra E ℂ] in
theorem rational_map (φ : E →+* R) (x : ℚ) :
    φ (algebraMap ℚ E x) = germ (fun _ => algebraMap ℚ ℂ x) := by
  have h : φ.comp (algebraMap ℚ E) = germ.comp ((Pi.constRingHom ℂ ℂ).comp (algebraMap ℚ ℂ)) :=
    Subsingleton.elim _ _
  exact DFunLike.congr_fun h x

omit [Algebra E ℂ] in
theorem polynomial_eval (u : ι → E) (φ : E →+* R) (t : ℂ → ι → ℂ)
    (fit : ∀ i, germ (fun z => t z i) = φ (u i))
    (q : MvPolynomial ι ℚ) :
    germ (fun z => aeval (t z) q) = φ (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [aeval_C,rational_map]
  | add p q hp hq =>
    simp only [map_add]
    rw [← hp,← hq,← map_add]; rfl
  | mul_X q i h =>
    simp only [map_mul,aeval_X]
    rw [← h,← fit,← map_mul]; rfl

theorem relations [Fintype ι] {b : ι → ℂ} {t : ℂ → ι → ℂ}
    (holds : ∀ q : MvPolynomial ι ℚ, aeval b q = 0 → ∀ᶠ z in 𝓝 0, aeval (t z) q = 0) :
    ∀ᶠ z in 𝓝 0, ∀ q : MvPolynomial ι ℚ, aeval b q = 0 → aeval (t z) q = 0 := by
  let I := RingHom.ker (aeval b : MvPolynomial ι ℚ →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  have gen : Ideal.span (s : Set (MvPolynomial ι ℚ)) = I := hs
  have vanish : ∀ᶠ z in 𝓝 0, ∀ q ∈ s, aeval (t z) q = 0 := by
    apply (eventually_all_finset s).mpr
    intro q hq
    apply holds
    change q ∈ I
    rw [← gen]
    exact Ideal.subset_span hq
  filter_upwards [vanish] with z hz
  have le : I ≤ RingHom.ker (aeval (t z) : MvPolynomial ι ℚ →ₐ[ℚ] ℂ).toRingHom := by
    rw [← gen]
    exact Ideal.span_le.mpr fun q hq => hz q hq
  exact fun q hq => @le q hq

variable {F : Ground}

theorem arc_of_lift (p : Parameters F) (D : AmbientDer) (u : p.index → E)
    (inc : ∀ i, algebraMap E ℂ (u i) = (p.b i : ℂ))
    (φ : E →+* R) (fit : ∀ y, Jet D (algebraMap E ℂ y) (φ y)) : Nonempty (Arc p D) := by
  choose a ha an base v using fun i => fit (u i)
  let t := fun z i => a i z
  have he : (IsScalarTower.toAlgHom ℚ E ℂ).comp (aeval u) = aeval (asComplex p.b) := by
    ext i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    exact inc i
  refine ⟨⟨t,funext fun i => (base i).trans (inc i),an,fun i => ?_,?_⟩⟩
  · have h := v i
    rw [inc] at h
    exact h
  · apply relations
    intro q hq
    have h : aeval u q = 0 := by
      apply (algebraMap E ℂ).injective
      rw [map_zero]
      exact (DFunLike.congr_fun he q).trans hq
    have eq := polynomial_eval u φ t ha q
    rw [h,map_zero,← map_zero germ] at eq
    exact same.mp eq

theorem arcs (F : Ground) [FinTrdeg ℚ F] : ArcsExist F := by
  intro p D
  obtain ⟨s,hs⟩ := exists_finset_isTranscendenceBasis ℚ F
  let b : s → F := Subtype.val
  let K := IntermediateField.adjoin ℚ (Set.range b)
  let L := IntermediateField.adjoin K (Set.range p.b)
  obtain ⟨ψ,hψ⟩ := fractions D hs.1
  let : Algebra K R := ψ.toAlgebra
  have h : Compatible K D := hψ
  have : Algebra.IsAlgebraic K F := hs.isAlgebraic_field
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨φ,fit⟩ := finite_extension (E := L) h
  let u : p.index → L := fun i => ⟨p.b i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  exact arc_of_lift p D u (fun _ => rfl) φ fit

end Periods.Realization.ArcLift
