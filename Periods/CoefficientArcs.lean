import Periods.MarkedDescent

/-! # Analytic arcs in the locus over an algebraic coefficient field

The ambient derivation kills the algebraic coefficients. We choose
a transcendence basis of the complex numbers over that field and move
its elements affinely. All coordinates of the tuple are contained in
a single finite separable extension of this rational function field.
The coefficients stay constant in the germ realization.
-/
noncomputable section
open Filter Topology MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin
namespace Periods.Realization.ArcLift
variable {k : Ground} [Algebra.IsAlgebraic ℚ k] {ι : Type} {b : ι → ℂ}
    {D : AmbientDer}

def motion (k : Ground) (D : AmbientDer) (b : ι → ℂ) : MvPolynomial ι k →+* R :=
  eval₂Hom (germ.comp ((Pi.constRingHom ℂ ℂ).comp (algebraMap k ℂ)))
    (fun i => germ fun z => b i + z * D (b i))

theorem motion_jet (D : AmbientDer) (p : MvPolynomial ι k) :
    Jet D (aeval b p) (motion k D b p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,motion,eval₂Hom_C]
    refine ⟨fun _ => algebraMap k ℂ c,rfl,analyticAt_const,rfl,?_⟩
    rw [GenericTuple.constants]
    exact hasDerivAt_const _ _
  | add u v h l => rw [map_add,map_add]; exact h.add l
  | mul_X u i h =>
    rw [map_mul,aeval_X,map_mul]
    apply h.mul
    rw [motion,eval₂Hom_X']
    exact Jet.linear _ _

theorem constant_fractions (D : AmbientDer) (hb : AlgebraicIndependent k b) :
    ∃ φ : (IntermediateField.adjoin k (Set.range b)) →+* R,
      (∀ z, Jet D z.val (φ z)) ∧ ∀ c : k,
        φ (algebraMap k _ c) = germ (fun _ => algebraMap k ℂ c) := by
  let A := Algebra.adjoin k (Set.range b)
  let L := IntermediateField.adjoin k (Set.range b)
  let ψ : A →+* R := (motion k D b).comp hb.repr.toRingHom
  have fit (x : A) : Jet D x.val (ψ x) := by
    have t := motion_jet (b := b) D (hb.repr x)
    rw [hb.aeval_repr] at t
    exact t
  have unit (y : nonZeroDivisors A) : IsUnit (ψ y.val) := by
    apply (fit y.val).unit
    exact fun h => (nonZeroDivisors.ne_zero y.property) (Subtype.ext h)
  let φ : L →+* R := IsLocalization.lift unit
  have eq (x : A) : φ (algebraMap A L x) = ψ x := IsLocalization.lift_eq unit x
  refine ⟨φ,fun z => ?_,fun c => ?_⟩
  · obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective A z
    have nz : y.val ≠ 0 := fun h => (nonZeroDivisors.ne_zero hy) (Subtype.ext h)
    have nL : algebraMap A L y ≠ 0 := fun h => nz (congrArg (fun t : L => t.val) h)
    rw [div_eq_mul_inv,map_mul,eq]
    refine (fit x).mul ((fit y).inv nz ?_)
    rw [← eq,← map_mul,mul_inv_cancel₀ nL,map_one]
  · rw [IsScalarTower.algebraMap_apply k A L,eq]
    change motion k D b (hb.repr (algebraMap k A c)) = _
    rw [hb.repr.commutes,algebraMap_eq,motion,eval₂Hom_C]
    rfl

theorem fixed_lift [Fintype ι] (D : AmbientDer) (k : Ground) [Algebra.IsAlgebraic ℚ k]
    (x : ι → ℂ) :
    ∃ w : ι → R, (∀ i, Jet D (x i) (w i)) ∧
      ∀ g : MvPolynomial ι k, aeval x g = 0 →
        eval₂Hom (germ.comp ((Pi.constRingHom ℂ ℂ).comp (algebraMap k ℂ))) w g = 0 := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis k ℂ
  let K := IntermediateField.adjoin k (Set.range ((↑) : s → ℂ))
  let L := IntermediateField.adjoin K (Set.range x)
  obtain ⟨ψ,hψ,hc⟩ := constant_fractions D hs.1
  let : Algebra K R := ψ.toAlgebra
  have h : Compatible K D := hψ
  have : Algebra.IsAlgebraic K ℂ := hs.isAlgebraic_field
  have : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    fun y _ => Algebra.IsIntegral.isIntegral y
  let a := Field.powerBasisOfFiniteOfSeparable K L
  have hx : Polynomial.aeval (algebraMap L ℂ a.gen) (minpoly K a.gen) = 0 := by
    rw [Polynomial.aeval_algebraMap_apply,minpoly.aeval,map_zero]
  obtain ⟨v,hv,eq⟩ := root h (Algebra.IsSeparable.isSeparable K a.gen) _ hx
  let φ := a.lift v eq
  have fit (y : L) : Jet D (algebraMap L ℂ y) (φ y) := by
    obtain ⟨p,rfl⟩ := a.exists_eq_aeval' y
    rw [← Polynomial.aeval_algebraMap_apply,← Polynomial.aeval_algHom_apply]
    change Jet D _ (Polynomial.aeval (a.lift v eq a.gen) p)
    rw [a.lift_gen]
    exact polynomial_jet h hv p
  let u : ι → L := fun i => ⟨x i,IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
  let ε : MvPolynomial ι k →+* L := eval₂Hom ((algebraMap K L).comp (algebraMap k K)) u
  have e : (algebraMap L ℂ).comp ε = (aeval x : MvPolynomial ι k →ₐ[k] ℂ).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change _ = aeval x (C c)
      unfold ε
      rw [RingHom.comp_apply,eval₂Hom_C,aeval_C]
      rfl
    · intro i
      change _ = aeval x (X i)
      unfold ε
      rw [RingHom.comp_apply,eval₂Hom_X',aeval_X]
      rfl
  have e' : φ.toRingHom.comp ε =
      eval₂Hom (germ.comp ((Pi.constRingHom ℂ ℂ).comp (algebraMap k ℂ))) (φ ∘ u) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      unfold ε
      rw [RingHom.comp_apply,eval₂Hom_C,eval₂Hom_C,RingHom.comp_apply]
      exact (φ.commutes _).trans (hc c)
    · intro i
      unfold ε
      rw [RingHom.comp_apply,eval₂Hom_X',eval₂Hom_X']
      rfl
  refine ⟨φ ∘ u,fun i => fit (u i),fun g hg => ?_⟩
  have he : ε g = 0 := (algebraMap L ℂ).injective
    ((DFunLike.congr_fun e g).trans (hg.trans (map_zero _).symm))
  rw [← e',RingHom.comp_apply,he,map_zero]

end Periods.Realization.ArcLift
