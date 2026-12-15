import Periods.Subquotient

/-! # Building the tensor subquotient from exact realizations (§6)

The input consists of two commuting comparison squares and the
infinitesimal functoriality of their Betti maps. The kernel of the
epimorphism is presented by the columns of a rational idempotent.
No choice of a basis of that kernel is necessary. -/

noncomputable section
open Matrix Module
namespace Periods.Realization

variable {m r j n : Type} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n] {F : Ground}
  {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}

def deRham (a : Matrix r j F) := a.map (algebraMap F ℂ)

omit [Fintype r] [DecidableEq r] [DecidableEq j] [Fintype n] [DecidableEq n] in
theorem bmul (a : Matrix r j ℚ) (b : Matrix j n ℚ) : betti (a*b) = betti a * betti b :=
  Matrix.map_mul

omit [Fintype j] in
theorem bone : betti (1 : Matrix j j ℚ) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

omit [Fintype r] [DecidableEq r] [DecidableEq j] [Fintype n] [DecidableEq n] in
theorem dmul (a : Matrix r j F) (b : Matrix j n F) : deRham (a*b) = deRham a * deRham b :=
  Matrix.map_mul

omit [Fintype j] in
theorem done_eq : deRham (1 : Matrix j j F) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

theorem retract {K : Type} [Field K] (a : Matrix r j K)
    (h : Function.Injective a.mulVecLin) : ∃ b : Matrix j r K, b * a = 1 := by
  obtain ⟨b,hb⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' a)
    (LinearMap.ker_eq_bot.mpr h)
  refine ⟨LinearMap.toMatrix' b, ?_⟩
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
    using congrArg LinearMap.toMatrix' hb

theorem lift {K : Type} [Field K] (a : Matrix n j K)
    (h : Function.Surjective a.mulVecLin) : ∃ b : Matrix j n K, a * b = 1 := by
  obtain ⟨b,hb⟩ := LinearMap.exists_rightInverse_of_surjective (Matrix.toLin' a)
    (LinearMap.range_eq_top.mpr h)
  refine ⟨LinearMap.toMatrix' b, ?_⟩
  simpa only [LinearMap.toMatrix'_comp,LinearMap.toMatrix'_toLin',LinearMap.toMatrix'_id]
    using congrArg LinearMap.toMatrix' hb

/-- Inclusions of the subobject and projections onto the quotient in
two fiber functors. The isomorphisms in the vertical direction are
the comparison isomorphisms in the chosen bases. -/
structure Diagram (F : Ground) {P : Sq m} (T : Tensor P r) (L : Submodule ℂ (Sq m))
    (Q : Sq n) (j : Type) [Fintype j] [DecidableEq j] where
  b : Matrix r j ℚ
  q : Matrix n j ℚ
  a : Matrix r j F
  t : Matrix n j F
  injective : Function.Injective b.mulVecLin
  onto : Function.Surjective q.mulVecLin
  mono : Function.Injective a.mulVecLin
  epi : Function.Surjective t.mulVecLin
  U : Sq j
  subIso : IsUnit U.det
  iso : IsUnit Q.det
  compIn : T.matrix * betti b = deRham a * U
  compOut : deRham t * U = Q * betti q
  onSub : L →ₗ[ℂ] Sq j
  onQuot : L →ₗ[ℂ] Sq n
  equivIn : ∀ X : L, T.lie X * betti b = betti b * onSub X
  equivOut : ∀ X : L, betti q * onSub X = onQuot X * betti q

namespace Diagram
variable (p : Diagram F T L Q j)

omit [DecidableEq m] in
/-- Both linear splittings are constructed over the original fields. -/
theorem realize : ∃ S : Subquotient F T L n j, S.periods = Q ∧ S.action = p.onQuot := by
  obtain ⟨l,hl⟩ := retract p.b p.injective
  obtain ⟨s,hs⟩ := lift p.q p.onto
  obtain ⟨e,he⟩ := retract p.a p.mono
  let z := (1 : Matrix j j ℚ) - s * p.q
  have left : betti l * betti p.b = 1 := by rw [← bmul,hl,bone]
  have right : betti p.q * betti s = 1 := by rw [← bmul,hs,bone]
  have split : deRham e * deRham p.a = 1 := by rw [← dmul,he,done_eq]
  have hz : betti z = 1 - betti s * betti p.q := by
    change ((1 : Matrix j j ℚ) - s * p.q).map (algebraMap ℚ ℂ) = _
    rw [Matrix.map_sub _ (map_sub _)]
    exact congrArg₂ (· - ·) bone (bmul _ _)
  have zero : betti p.q * betti z = 0 := by
    rw [hz,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,right,Matrix.one_mul,sub_self]
  have proj : betti (p.q * l) * betti p.b = betti p.q := by
    rw [bmul,Matrix.mul_assoc,left,Matrix.mul_one]
  have restrict : deRham (p.t * e) * T.matrix * betti p.b = Q * betti p.q := by
    rw [Matrix.mul_assoc,p.compIn,dmul,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (deRham p.a),
      split,Matrix.mul_one,p.compOut]
  have period : deRham (p.t * e) * T.matrix * betti (p.b * s) = Q := by
    rw [bmul,← Matrix.mul_assoc,restrict,Matrix.mul_assoc,right,Matrix.mul_one]
  have correct {k : Type} (A : Matrix j k ℂ) (h : betti p.q * A = 0) :
      betti z * A = A := by
    rw [hz,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_zero,sub_zero]
  let S : Subquotient F T L n j := {
    i := p.b * s
    j := p.b * z
    π := p.q * l
    section_eq := by rw [bmul p.b,← Matrix.mul_assoc,proj,right]
    kill := by rw [bmul p.b,← Matrix.mul_assoc,proj,zero]
    stable₀ := by
      intro X
      refine ⟨p.onSub X * betti z, ?_⟩
      rw [bmul,← Matrix.mul_assoc,p.equivIn,Matrix.mul_assoc,Matrix.mul_assoc,
        correct _ (by rw [← Matrix.mul_assoc,p.equivOut,Matrix.mul_assoc,zero,Matrix.mul_zero])]
    stable₁ := by
      intro X
      refine ⟨p.onQuot X,p.onSub X * betti s - betti s * p.onQuot X, ?_⟩
      rw [bmul,bmul,← Matrix.mul_assoc,p.equivIn,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
        correct _ (by rw [Matrix.mul_sub,← Matrix.mul_assoc,p.equivOut,Matrix.mul_assoc,right,
          Matrix.mul_one,← Matrix.mul_assoc,right,Matrix.one_mul,sub_self]), ← Matrix.mul_add,
        add_sub_cancel]
    r := deRham (p.t * e)
    definedOver := fun i k => ((p.t * e) i k).property
    descends := by rw [bmul,← Matrix.mul_assoc,restrict,Matrix.mul_assoc,zero,Matrix.mul_zero]
    unit := by rw [period]; exact p.iso }
  refine ⟨S,period,?_⟩
  apply LinearMap.ext
  intro X
  change betti (p.q * l) * (T.lie X * betti (p.b * s)) = p.onQuot X
  rw [bmul p.b,← Matrix.mul_assoc (T.lie X),p.equivIn,Matrix.mul_assoc (betti p.b),
    ← Matrix.mul_assoc,proj,← Matrix.mul_assoc,p.equivOut,Matrix.mul_assoc,right,Matrix.mul_one]

end Diagram
end Periods.Realization
