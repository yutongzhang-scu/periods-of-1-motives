import Periods.Tannakian

/-! # Differential inclusion descends along horizontal exact diagrams

In the period inequality the vertical argument only differentiates
along derivations killing the base. For the second assertion of the
main theorem this restriction is unavailable. We use both horizontal
squares and cancel the de Rham inclusion and the Betti quotient. -/
noncomputable section
open Module Matrix
namespace Periods.Realization

variable {m r j n : Type} [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n] {F : Ground}
  {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}

abbrev Differential (F : Ground) (m : Type) := Derivation ℚ F ℂ →ₗ[ℂ] Sq m

/-- Comparison derivative for a tensor word, in right logarithmic
coordinates of the generator. -/
def tensorChange (T : Tensor P r) (A : Sq m) := T.matrix * T.lie (P⁻¹ * A)

theorem tensor_difference (T : Tensor P r) (D : AmbientDer) (h : IsUnit P.det)
    (a : Differential F m) :
    δ T.matrix D - tensorChange T (a (restrictDer F D)) =
      T.matrix * T.lie (theta F P a D) := by
  have hh := T.chain D (P⁻¹ * δ P D) (Matrix.mul_nonsing_inv_cancel_left P _ h).symm
  change _ = T.matrix * T.lie (P⁻¹ * (δ P D - a (restrictDer F D)))
  rw [hh,Matrix.mul_sub,map_sub,Matrix.mul_sub]
  rfl

namespace Diagram
variable (p : Diagram F T L Q j)

/-- The two identities come from differentiating the two comparison
squares for the analytic horizontal frames, with the de Rham maps
allowed to vary over the field of definition. -/
structure Horizontal (a : Differential F m) (b : Differential F n) where
  middle : Differential F j
  sub : ∀ D : AmbientDer,
    tensorChange T (a (restrictDer F D)) * betti p.b =
      δ (deRham p.a) D * p.U + deRham p.a * middle (restrictDer F D)
  quotient : ∀ D : AmbientDer,
    δ (deRham p.t) D * p.U + deRham p.t * middle (restrictDer F D) =
      b (restrictDer F D) * betti p.q

variable {a : Differential F m} {b : Differential F n}

theorem sub_difference (h : p.Horizontal a b) (hp : IsUnit P.det)
    (D : AmbientDer) (X : L) (hx : theta F P a D = X.val) :
    δ p.U D - h.middle (restrictDer F D) = p.U * p.onSub X := by
  obtain ⟨e,he⟩ := retract p.a p.mono
  have left : deRham e * deRham p.a = 1 := by rw [← dmul,he,done_eq]
  have hh := congrArg (fun M => δ M D) p.compIn
  have hz : δ (betti p.b) D = 0 := δ_rational _ _
  simp only [δ_mul,hz,Matrix.mul_zero,add_zero] at hh
  have ht := tensor_difference T D hp a
  rw [hx] at ht
  have st := congrArg (fun M => M * betti p.b) ht
  rw [Matrix.sub_mul,hh,h.sub,add_sub_add_left_eq_sub,← Matrix.mul_sub,
    Matrix.mul_assoc T.matrix,p.equivIn,← Matrix.mul_assoc T.matrix,p.compIn,
    Matrix.mul_assoc (deRham p.a)] at st
  have eq := congrArg (fun M => deRham e * M) st
  rwa [← Matrix.mul_assoc,left,Matrix.one_mul,← Matrix.mul_assoc,left,Matrix.one_mul] at eq

theorem quotient_difference (h : p.Horizontal a b) (hp : IsUnit P.det)
    (D : AmbientDer) (X : L) (hx : theta F P a D = X.val) :
    theta F Q b D = p.onQuot X := by
  obtain ⟨s,hs⟩ := lift p.q p.onto
  have right : betti p.q * betti s = 1 := by rw [← bmul,hs,bone]
  have hh := congrArg (fun M => δ M D) p.compOut
  have hz : δ (betti p.q) D = 0 := δ_rational _ _
  simp only [δ_mul,hz,Matrix.mul_zero,add_zero] at hh
  have eq : (δ Q D - b (restrictDer F D)) * betti p.q = (Q * p.onQuot X) * betti p.q := by
    rw [Matrix.sub_mul,← hh,← h.quotient,add_sub_add_left_eq_sub,← Matrix.mul_sub,
      p.sub_difference h hp D X hx,← Matrix.mul_assoc,p.compOut,Matrix.mul_assoc,
      p.equivOut,Matrix.mul_assoc]
  have e := congrArg (fun M => M * betti s) eq
  rw [Matrix.mul_assoc,right,Matrix.mul_one,Matrix.mul_assoc,right,Matrix.mul_one] at e
  change Q⁻¹ * (δ Q D - b (restrictDer F D)) = _
  rw [e,Matrix.nonsing_inv_mul_cancel_left Q _ p.iso]

theorem descend (h : p.Horizontal a b) (hp : IsUnit P.det)
    (inc : L ≤ (theta F P a).range) :
    p.onQuot.range ≤ (theta F Q b).range := by
  rintro _ ⟨X,rfl⟩
  obtain ⟨D,hD⟩ := inc X.property
  exact ⟨D,p.quotient_difference h hp D X hD⟩

end Diagram
end Periods.Realization
