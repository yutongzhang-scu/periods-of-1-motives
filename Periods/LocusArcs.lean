import Periods.CoefficientArcs

/-! # Actual arcs on the algebraic locus of any finite tuple -/
noncomputable section
open Filter Topology MvPolynomial
namespace Periods.Realization.ArcLift
variable {k : Ground} {ι : Type} [Fintype ι]

def Locus (k : Ground) (x y : ι → ℂ) : Prop :=
  ∀ q : MvPolynomial ι k, aeval x q = 0 → aeval y q = 0

theorem simultaneous (k : Ground) {b : ι → ℂ} {t : ℂ → ι → ℂ}
    (holds : ∀ q : MvPolynomial ι k, aeval b q = 0 → ∀ᶠ z in 𝓝 0, aeval (t z) q = 0) :
    ∀ᶠ z in 𝓝 0, ∀ q : MvPolynomial ι k, aeval b q = 0 → aeval (t z) q = 0 := by
  let I := RingHom.ker (aeval b : MvPolynomial ι k →ₐ[k] ℂ).toRingHom
  obtain ⟨s,hs⟩ := IsNoetherian.noetherian I
  have gen : Ideal.span (s : Set (MvPolynomial ι k)) = I := hs
  have vanish : ∀ᶠ z in 𝓝 0, ∀ q ∈ s, aeval (t z) q = 0 := by
    apply (eventually_all_finset s).mpr
    intro q hq
    apply holds
    change q ∈ I
    rw [← gen]
    exact Ideal.subset_span hq
  filter_upwards [vanish] with z hz
  have le : I ≤ RingHom.ker (aeval (t z) : MvPolynomial ι k →ₐ[k] ℂ).toRingHom := by
    rw [← gen]
    exact Ideal.span_le.mpr fun q hq => hz q hq
  exact fun q hq => @le q hq

theorem arc (k : Ground) [Algebra.IsAlgebraic ℚ k] (x : ι → ℂ) (D : AmbientDer) :
    ∃ t : ℂ → ι → ℂ, t 0 = x ∧ (∀ i, AnalyticAt ℂ (fun z => t z i) 0) ∧
      HasDerivAt t (GenericTuple.differential x D) 0 ∧
      ∀ᶠ z in 𝓝 0, Locus k x (t z) := by
  obtain ⟨w,hw,h⟩ := fixed_lift D k x
  choose a ha an base vel using hw
  let t := fun z i => a i z
  have he (q : MvPolynomial ι k) :
      germ (fun z => aeval (t z) q) =
        eval₂Hom (germ.comp ((Pi.constRingHom ℂ ℂ).comp (algebraMap k ℂ))) w q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp only [aeval_C,eval₂Hom_C]; rfl
    | add p q hp hq =>
      simp only [map_add]
      rw [← hp,← hq,← map_add]; rfl
    | mul_X q i ih =>
      simp only [map_mul,aeval_X,eval₂Hom_X']
      rw [← ih,← ha,← map_mul]; rfl
  refine ⟨t,funext base,an,hasDerivAt_pi.mpr vel,simultaneous k (t := t) (b := x) ?_⟩
  intro q hq
  exact same.mp ((he q).trans ((h q hq).trans (map_zero germ).symm))

omit [Fintype ι] in
theorem polynomial_speed (k : Ground) {x v : ι → ℂ} {f : ℂ → ι → ℂ}
    (base : f 0 = x) (d : ∀ i, HasDerivAt (fun z => f z i) (v i) 0)
    (q : MvPolynomial ι k) :
    HasDerivAt (fun z => aeval (f z) q) (GenericTuple.deformation k x v q).snd 0 := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C,GenericTuple.deformation,eval₂Hom_C]
    exact hasDerivAt_const _ _
  | add u w hu hw =>
    simp only [map_add,TrivSqZeroExt.snd_add]
    exact hu.add hw
  | mul_X u i hu =>
    have s := hu.fun_mul (d i)
    rw [base] at s
    simp only [map_mul,aeval_X,TrivSqZeroExt.snd_mul,GenericTuple.base]
    have eq : GenericTuple.deformation k x v (X i) = GenericTuple.dual (x i) (v i) :=
      eval₂Hom_X' _ _ _
    rw [eq,show GenericTuple.evaluation k x (X i) = x i from eval₂Hom_X' _ _ _]
    change HasDerivAt (fun z => aeval (f z) u * f z i) (aeval x u * v i + (GenericTuple.deformation k x v u).snd * x i) (0:ℂ)
    rw [add_comm]
    exact s

omit [Fintype ι] in
theorem tangent {x v : ι → ℂ} {f : ℂ → ι → ℂ} (base : f 0 = x)
    (d : ∀ i, HasDerivAt (fun z => f z i) (v i) 0)
    (locus : ∀ᶠ z in 𝓝 0, Locus k x (f z)) : GenericTuple.Tangent k x v := by
  intro q hq
  change aeval x q = 0 at hq
  have eq : (fun z => aeval (f z) q) =ᶠ[𝓝 0] fun _ => 0 :=
    locus.mono (fun _ h => h q hq)
  have zero := (polynomial_speed k base d q).unique
    ((hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq eq)
  exact TrivSqZeroExt.ext ((GenericTuple.base k x v q).trans hq) zero

end Periods.Realization.ArcLift
