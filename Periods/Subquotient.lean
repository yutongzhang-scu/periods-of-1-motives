import Periods.Tensor

/-!
# The tensor subquotient argument (§6, after (6.1))

Choose columns i lifting a basis of N and columns j spanning the kernel N₀.
The projection π is arbitrary outside N₁. Stability is stated in these bases.
We construct the differential representation on N and its image, so no
surjectivity of an independent map and no kernel inclusion are postulated.
-/

noncomputable section
open Matrix Module Algebra Cardinal
namespace Periods

variable {m p n k : Type} [Fintype m] [DecidableEq m] [Fintype p] [DecidableEq p]
  [Fintype n] [DecidableEq n] [Fintype k]

/-- Differential of C⁻¹σ at x, in coordinates where C(x) = σ(x) = P.
The analytic comparison is pulled back from the parameter field F. -/
def theta (F : Ground) (P : Sq m)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m) : AmbientDer →ₗ[ℂ] Sq m :=
  (LinearMap.mulLeft ℂ P⁻¹).comp (δ P - dC.comp (restrictDer F))

theorem theta_vertical {F : Ground} {P : Sq m} (hp : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m) {D : AmbientDer} (hd : restrictDer F D = 0) :
    δ P D = P * theta F P dC D := by
  change δ P D = P * (P⁻¹ * (δ P D - dC (restrictDer F D)))
  rw [hd, map_zero, sub_zero, Matrix.mul_nonsing_inv_cancel_left _ _ hp]

/-- Rational matrices in complex coordinates. -/
def betti (A : Matrix m n ℚ) : Matrix m n ℂ := A.map (algebraMap ℚ ℂ)

/-- A presentation of N₁/N₀ in a tensor construction of the generator.
The two stability conditions express preservation of N₀ and N₁ by L.
The extension r of the de Rham quotient map is defined over F. -/
structure Subquotient (F : Ground) {P : Sq m} (T : Tensor P p)
    (L : Submodule ℂ (Sq m)) (n k : Type) [Fintype n] [DecidableEq n] [Fintype k] where
  i : Matrix p n ℚ
  j : Matrix p k ℚ
  π : Matrix n p ℚ
  section_eq : betti π * betti i = 1
  kill : betti π * betti j = 0
  stable₀ : ∀ X : L, ∃ B : Sq k, T.lie X * betti j = betti j * B
  stable₁ : ∀ X : L, ∃ (A : Sq n) (B : Matrix k n ℂ),
    T.lie X * betti i = betti i * A + betti j * B
  r : Matrix n p ℂ
  definedOver : DefinedOver F r
  descends : r * T.matrix * betti j = 0
  unit : IsUnit (r * T.matrix * betti i).det

namespace Subquotient

variable {F : Ground} {P : Sq m} {T : Tensor P p} {L : Submodule ℂ (Sq m)}
  (S : Subquotient F T L n k)

/-- The matrix of periods of the presented subquotient. -/
def periods : Sq n := S.r * T.matrix * betti S.i

/-- The action on the quotient in the basis lifted by i. -/
def action : L →ₗ[ℂ] Sq n where
  toFun X := betti S.π * (T.lie X * betti S.i)
  map_add' := by
    intro X Y
    simp only [Submodule.coe_add, map_add, Matrix.add_mul, Matrix.mul_add]
  map_smul' := by
    intro c X
    simp only [Submodule.coe_smul_of_tower, map_smul, Matrix.smul_mul, Matrix.mul_smul,
      RingHom.id_apply]

omit [DecidableEq m] in
/-- Adding a map into N₀ to the section does not change the action. -/
theorem action_section_independent (X : L) (B : Matrix k n ℂ) :
    betti S.π * (T.lie X * (betti S.i + betti S.j * B)) = S.action X := by
  obtain ⟨Y,hY⟩ := S.stable₀ X
  rw [Matrix.mul_add, ← Matrix.mul_assoc (T.lie X), hY, Matrix.mul_add,
    ← Matrix.mul_assoc (betti S.π) (betti S.j * Y), ← Matrix.mul_assoc (betti S.π) (betti S.j), S.kill,
    Matrix.zero_mul, Matrix.zero_mul, add_zero]
  rfl

omit [DecidableEq m] in
theorem lift_action (X : L) :
    ∃ B : Matrix k n ℂ, T.lie X * betti S.i = betti S.i * S.action X + betti S.j * B := by
  obtain ⟨A,B,h⟩ := S.stable₁ X
  have ha : S.action X = A := by
    change betti S.π * (T.lie X * betti S.i) = A
    rw [h, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, S.section_eq, S.kill,
      Matrix.one_mul, Matrix.zero_mul, add_zero]
  exact ⟨B, by rw [ha, h]⟩

omit [DecidableEq m] in
/-- The action induced on a stable subquotient preserves the Lie bracket.
The correction terms through `N₀` disappear after applying the quotient
projection. This is the representation-theoretic step needed to identify
the differential image on a tensor subquotient with a Lie algebra. -/
theorem action_commutator (hT : T.LieCompatible)
    (hL : ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L) (X Y : L) :
    S.action ⟨X.val * Y.val - Y.val * X.val,
      hL X.val X.property Y.val Y.property⟩ =
      S.action X * S.action Y - S.action Y * S.action X := by
  obtain ⟨BX, hXi⟩ := S.lift_action X
  obtain ⟨BY, hYi⟩ := S.lift_action Y
  obtain ⟨CX, hXj⟩ := S.stable₀ X
  have hXkill : betti S.π * (T.lie X.val * betti S.j) = 0 := by
    calc
      betti S.π * (T.lie X.val * betti S.j) =
          betti S.π * (betti S.j * CX) := by rw [hXj]
      _ = (betti S.π * betti S.j) * CX := by rw [← Matrix.mul_assoc]
      _ = 0 := by rw [S.kill]; simp
  have hXcorr : betti S.π * (T.lie X.val * (betti S.j * BY)) = 0 := by
    rw [← Matrix.mul_assoc (T.lie X.val), ← Matrix.mul_assoc (betti S.π)]
    rw [hXkill]
    simp
  have hXmain : betti S.π * (T.lie X.val * (betti S.i * S.action Y)) =
      S.action X * S.action Y := by
    rw [← Matrix.mul_assoc (T.lie X.val), ← Matrix.mul_assoc (betti S.π)]
    rfl
  have hYprod : betti S.π * (T.lie X.val * (T.lie Y.val * betti S.i)) =
      S.action X * S.action Y := by
    rw [hYi]
    calc
      betti S.π * (T.lie X.val * (betti S.i * S.action Y + betti S.j * BY)) =
          betti S.π * (T.lie X.val * (betti S.i * S.action Y)) +
            betti S.π * (T.lie X.val * (betti S.j * BY)) := by
              rw [Matrix.mul_add, Matrix.mul_add]
      _ = S.action X * S.action Y := by rw [hXmain, hXcorr, add_zero]
  obtain ⟨CY, hYj⟩ := S.stable₀ Y
  have hYkill : betti S.π * (T.lie Y.val * (T.lie X.val * betti S.i)) =
      S.action Y * S.action X := by
    have hYkill' : betti S.π * (T.lie Y.val * betti S.j) = 0 := by
      calc
        betti S.π * (T.lie Y.val * betti S.j) =
            betti S.π * (betti S.j * CY) := by rw [hYj]
        _ = (betti S.π * betti S.j) * CY := by rw [← Matrix.mul_assoc]
        _ = 0 := by rw [S.kill]; simp
    have hYcorr : betti S.π * (T.lie Y.val * (betti S.j * BX)) = 0 := by
      rw [← Matrix.mul_assoc (T.lie Y.val), ← Matrix.mul_assoc (betti S.π)]
      rw [hYkill']
      simp
    have hYmain : betti S.π * (T.lie Y.val * (betti S.i * S.action X)) =
        S.action Y * S.action X := by
      rw [← Matrix.mul_assoc (T.lie Y.val), ← Matrix.mul_assoc (betti S.π)]
      rfl
    rw [hXi]
    calc
      betti S.π * (T.lie Y.val * (betti S.i * S.action X + betti S.j * BX)) =
          betti S.π * (T.lie Y.val * (betti S.i * S.action X)) +
            betti S.π * (T.lie Y.val * (betti S.j * BX)) := by
              rw [Matrix.mul_add, Matrix.mul_add]
      _ = S.action Y * S.action X := by rw [hYmain, hYcorr, add_zero]
  change betti S.π * (T.lie (X.val * Y.val - Y.val * X.val) *
    betti S.i) = _
  rw [hT X.val Y.val]
  calc
    betti S.π * ((T.lie X.val * T.lie Y.val - T.lie Y.val * T.lie X.val) *
        betti S.i) =
        betti S.π * (T.lie X.val * (T.lie Y.val * betti S.i)) -
          betti S.π * (T.lie Y.val * (T.lie X.val * betti S.i)) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = S.action X * S.action Y - S.action Y * S.action X := by
      rw [hYprod, hYkill]

omit [DecidableEq m] in
/-- The crucial vertical chain rule, including the correction term
through N₀, which vanishes under the de Rham quotient map. -/
theorem vertical_chain (D : AmbientDer) (X : L)
    (hv : restrictDer F D = 0) (hx : δ P D = P * X.val) :
    δ S.periods D = S.periods * S.action X := by
  obtain ⟨B, hb⟩ := S.lift_action X
  have hi : δ (betti S.i) D = 0 := δ_rational _ _
  have hr := δ_of_definedOver S.definedOver hv
  rw [periods, δ_mul, hi, Matrix.mul_zero, add_zero, δ_mul, hr, Matrix.zero_mul,
    zero_add, T.chain D _ hx, ← Matrix.mul_assoc, Matrix.mul_assoc _ (T.lie X),
    hb, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc _ (betti S.j),
    S.descends, Matrix.zero_mul, add_zero]

/-- Kill the induced Lie action if the tangent vanishes on F(P_N). -/
theorem kernel (hp : IsUnit P.det) (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (D : AmbientDer) (X : L) (hx : theta F P dC D = X.val)
    (hz : restrictDer (periodField F S.periods) D = 0) : S.action X = 0 := by
  have hv := restrictDer_mono (base_le_periodField F S.periods) hz
  have hP := theta_vertical hp dC hv
  rw [hx] at hP
  have hN := S.vertical_chain D X hv hP
  rw [δ_of_definedOver (entry_mem F S.periods) hz] at hN
  have e := congrArg (fun A => S.periods⁻¹ * A) hN
  rw [Matrix.mul_zero, Matrix.nonsing_inv_mul_cancel_left S.periods _ S.unit] at e
  exact e.symm

/-- §6. Restrict to Eₓ, map onto the image of the infinitesimal
representation and bound its dimension by the absolute transcendence degree.
There is no finite-generation or algebraic-closedness hypothesis here. -/
theorem period_bound (hp : IsUnit P.det) (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (hincl : L ≤ LinearMap.range (theta F P dC)) :
    (finrank ℂ S.action.range : Cardinal) ≤ trdeg ℚ (periodField F S.periods) := by
  let θ := theta F P dC
  let E := L.comap θ
  let u : E →ₗ[ℂ] L := (θ.comp E.subtype).codRestrict L fun v => v.property
  have hu : Function.Surjective u := by
    intro X
    obtain ⟨D, hD⟩ := hincl X.property
    exact ⟨⟨D, show θ D ∈ L from hD.symm ▸ X.property⟩, Subtype.ext hD⟩
  let du := (restrictDer (periodField F S.periods)).comp E.subtype
  apply bound_of_kernel du (S.action.rangeRestrict.comp u)
    ((LinearMap.range_eq_top.mp S.action.range_rangeRestrict).comp hu)
  intro v hv
  exact Subtype.ext (S.kernel hp dC v.val (u v) rfl hv)

/-- The part of the ambient Lie space which is actually attained by the
differential of the comparison map. This is the intersection of the Lie
space with the image of `theta`. -/
def accessible (_S : Subquotient F T L n k)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m) : Submodule ℂ (Sq m) :=
  L ⊓ LinearMap.range (theta F P dC)

/-- The quotient period bound holds unconditionally for the differential-
accessible part of the Lie action. This isolates the purely differential and
field-theoretic argument from the geometric theorem that proves the full Lie
space is accessible. -/
theorem accessible_period_bound (hp : IsUnit P.det)
    (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m) :
    (finrank ℂ ((S.action.comp
      ((S.accessible dC).subtype.codRestrict L (fun X => X.property.1))).range) : Cardinal) ≤
      trdeg ℚ (periodField F S.periods) := by
  let θ := theta F P dC
  let A := S.accessible dC
  let E := A.comap θ
  let u : E →ₗ[ℂ] A := (θ.comp E.subtype).codRestrict A (fun v => v.property)
  have hu : Function.Surjective u := by
    intro X
    obtain ⟨D, hD⟩ := X.property.2
    refine ⟨⟨D, ?_⟩, ?_⟩
    · change theta F P dC D ∈ L ∧ theta F P dC D ∈ LinearMap.range (theta F P dC)
      constructor
      · rw [hD]
        exact X.property.1
      · exact ⟨D, rfl⟩
    · exact Subtype.ext hD
  let du := (restrictDer (periodField F S.periods)).comp E.subtype
  let f : A →ₗ[ℂ] L := A.subtype.codRestrict L (fun X => X.property.1)
  let a : A →ₗ[ℂ] Sq n := S.action.comp f
  let q : E →ₗ[ℂ] a.range := a.rangeRestrict.comp u
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨X, hX⟩ := y.property
    obtain ⟨v, hv⟩ := hu X
    refine ⟨v, ?_⟩
    apply Subtype.ext
    change a (u v) = y.val
    rw [hv, hX]
  apply bound_of_kernel du q hq
  intro v hv
  have hz := S.kernel hp dC v.val (f (u v)) rfl hv
  apply Subtype.ext
  change S.action (f (u v)) = 0
  exact hz

/-- The tensor inequality written for a specified target Lie space,
using the Tannakian identification of this space with the image. -/
theorem period_bound_of_image (hp : IsUnit P.det) (dC : Derivation ℚ F ℂ →ₗ[ℂ] Sq m)
    (hincl : L ≤ LinearMap.range (theta F P dC))
    (N : Submodule ℂ (Sq n)) (hN : S.action.range = N) :
    (finrank ℂ N : Cardinal) ≤ trdeg ℚ (periodField F S.periods) := by
  rw [← hN]
  exact S.period_bound hp dC hincl

end Subquotient
end Periods
