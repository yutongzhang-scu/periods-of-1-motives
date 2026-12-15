import Periods.Fields
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Matrix.Block

/-!
# Change of frames and matrix differentiation

The differential is applied entrywise. It is a derivation on the field,
so there is no real or complex continuity assumption on this operation.
-/

noncomputable section
open Matrix
open scoped Kronecker
namespace Periods

abbrev Sq (ι : Type) := Matrix ι ι ℂ
abbrev AmbientDer := Derivation ℚ ℂ ℂ

variable {m n p : Type}

/-- In the specified field, entry by entry. -/
def DefinedOver (F : Ground) (A : Matrix m n ℂ) : Prop := ∀ i j, A i j ∈ F

theorem DefinedOver.mono {F K : Ground} {A : Matrix m n ℂ}
    (h : DefinedOver F A) (hle : F ≤ K) : DefinedOver K A :=
  fun i j => hle (h i j)

theorem DefinedOver.mul [Fintype n] {F : Ground} {A : Matrix m n ℂ} {B : Matrix n p ℂ}
    (ha : DefinedOver F A) (hb : DefinedOver F B) : DefinedOver F (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact F.sum_mem fun k _ => F.mul_mem (ha i k) (hb k j)

theorem DefinedOver.inv [Fintype n] [DecidableEq n] {F : Ground} {A : Sq n}
    (h : DefinedOver F A) : DefinedOver F A⁻¹ := by
  let B : Matrix n n F := Matrix.of fun i j => ⟨A i j, h i j⟩
  let f := algebraMap F ℂ
  have hf : f.mapMatrix B = A := rfl
  have hdet : f B.det = A.det := (f.map_det B).trans (congrArg Matrix.det hf)
  have hadj : f.mapMatrix B.adjugate = A.adjugate :=
    (f.map_adjugate B).trans (congrArg Matrix.adjugate hf)
  rw [Matrix.inv_def, Ring.inverse_eq_inv, ← hdet, ← hadj]
  intro i j
  exact F.mul_mem (F.inv_mem (B.det).2) (B.adjugate i j).2

theorem DefinedOver.transpose {F : Ground} {A : Matrix m n ℂ}
    (h : DefinedOver F A) : DefinedOver F Aᵀ :=
  fun i j => h j i

theorem DefinedOver.kronecker {F : Ground} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : DefinedOver F A) (hb : DefinedOver F B) :
    DefinedOver F (A ⊗ₖ B) := by
  intro i j
  rcases i with ⟨i₁, i₂⟩
  rcases j with ⟨j₁, j₂⟩
  rw [Matrix.kronecker_apply]
  exact F.mul_mem (ha i₁ j₁) (hb i₂ j₂)

/-- Inversion preserves the generated field. -/
theorem periodField_inv [Fintype n] [DecidableEq n] (F : Ground)
    (P : Sq n) (hp : IsUnit P.det) : periodField F P⁻¹ = periodField F P := by
  apply le_antisymm
  · exact periodField_le (base_le_periodField F P) (DefinedOver.inv (entry_mem F P))
  · apply periodField_le (base_le_periodField F P⁻¹)
    have h := DefinedOver.inv (entry_mem F P⁻¹)
    rwa [Matrix.nonsing_inv_nonsing_inv P hp] at h

theorem periodField_transpose (F : Ground) (P : Sq n) :
    periodField F Pᵀ = periodField F P := by
  apply le_antisymm
  · apply periodField_le (base_le_periodField F P)
    intro i j
    exact entry_mem F P j i
  · apply periodField_le (base_le_periodField F Pᵀ)
    intro i j
    exact entry_mem F Pᵀ j i

theorem periodField_inv_transpose [Fintype n] [DecidableEq n] (F : Ground)
    (P : Sq n) (hp : IsUnit P.det) :
    periodField F P⁻¹ᵀ = periodField F P := by
  rw [periodField_transpose]
  exact periodField_inv F P hp

/-- Change of de Rham and Betti bases. In particular this covers rational
Betti bases, as every field considered contains ℚ. -/
theorem periodField_frames [Fintype n] [DecidableEq n] (F : Ground) (A P S : Sq n)
    (ha : DefinedOver F A) (hs : DefinedOver F S) (ua : IsUnit A.det) (us : IsUnit S.det) :
    periodField F (A * P * S) = periodField F P := by
  apply le_antisymm
  · have h := base_le_periodField F P
    exact periodField_le h (((ha.mono h).mul (entry_mem F P)).mul (hs.mono h))
  · have h := base_le_periodField F (A * P * S)
    apply periodField_le h
    have he := ((ha.inv.mono h).mul (entry_mem F (A * P * S))).mul (hs.inv.mono h)
    rwa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left A P ua,
      Matrix.mul_nonsing_inv_cancel_right S P us] at he

/-- Restriction of an ambient tangent vector to a field of functions. -/
def restrictDer (F : Ground) : AmbientDer →ₗ[ℂ] Derivation ℚ F ℂ :=
  Derivation.compAlgebraMapL ℚ F ℂ ℂ

theorem restrictDer_zero {F : Ground} {D : AmbientDer} (h : restrictDer F D = 0)
    {x : ℂ} (hx : x ∈ F) : D x = 0 :=
  Derivation.congr_fun h ⟨x, hx⟩

theorem restrictDer_mono {F K : Ground} (h : F ≤ K) {D : AmbientDer}
    (hz : restrictDer K D = 0) : restrictDer F D = 0 :=
  Derivation.ext fun a => restrictDer_zero hz (h a.2)

/-- Entrywise algebraic differential of a matrix at the generic point. -/
def δ (A : Matrix m n ℂ) : AmbientDer →ₗ[ℂ] Matrix m n ℂ where
  toFun D := A.map D
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem δ_apply (A : Matrix m n ℂ) (D : AmbientDer) (i : m) (j : n) :
    δ A D i j = D (A i j) := rfl

theorem δ_of_definedOver {F : Ground} {A : Matrix m n ℂ}
    (h : DefinedOver F A) {D : AmbientDer} (hz : restrictDer F D = 0) : δ A D = 0 :=
  Matrix.ext fun i j => restrictDer_zero hz (h i j)

theorem δ_rational (A : Matrix m n ℚ) (D : AmbientDer) :
    δ (A.map (algebraMap ℚ ℂ)) D = 0 :=
  Matrix.ext fun i j => D.map_algebraMap (A i j)

@[simp] theorem δ_one [DecidableEq n] (D : AmbientDer) : δ (1 : Sq n) D = 0 := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem δ_mul [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) (D : AmbientDer) :
    δ (A * B) D = δ A D * B + A * δ B D := by
  ext i j
  simp only [δ_apply, Matrix.mul_apply, map_sum, Matrix.add_apply, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [add_comm, mul_comm (B k j)]

theorem δ_dual [Fintype n] [DecidableEq n] (A X : Sq n)
    (ha : IsUnit A.det) (D : AmbientDer) (h : δ A D = A * X) :
    δ A⁻¹ᵀ D = A⁻¹ᵀ * (-Xᵀ) := by
  have hz := δ_mul A A⁻¹ D
  rw [Matrix.mul_nonsing_inv A ha, δ_one, h, Matrix.mul_assoc, ← Matrix.mul_add] at hz
  have he := congrArg (fun B => A⁻¹ * B) hz
  rw [Matrix.mul_zero, Matrix.nonsing_inv_mul_cancel_left A _ ha] at he
  have hinv : δ A⁻¹ D = -(X * A⁻¹) := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact he.symm)
  change (δ A⁻¹ D)ᵀ = _
  rw [hinv, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_neg]

theorem δ_tensor [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A X : Sq m) (B Y : Sq n) (D : AmbientDer)
    (ha : δ A D = A * X) (hb : δ B D = B * Y) :
    δ (A ⊗ₖ B) D = (A ⊗ₖ B) * (X ⊗ₖ (1 : Sq n) + (1 : Sq m) ⊗ₖ Y) := by
  have e : δ (A ⊗ₖ B) D = (δ A D) ⊗ₖ B + A ⊗ₖ (δ B D) := by
    ext ⟨i,k⟩ ⟨j,l⟩
    simp only [δ_apply, Matrix.kronecker_apply, Matrix.add_apply, Derivation.leibniz, smul_eq_mul]
    rw [add_comm, mul_comm (B k l)]
  rw [e, ha, hb, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]

/-- Direct sum in the Betti and de Rham frames. -/
def diagSum (A : Sq m) (B : Sq n) : Sq (m ⊕ n) :=
  Matrix.fromBlocks A 0 0 B

theorem DefinedOver.diagSum {F : Ground} {A : Sq m} {B : Sq n}
    (ha : DefinedOver F A) (hb : DefinedOver F B) :
    DefinedOver F (diagSum A B) := by
  intro i j
  rcases i with i | i
  · rcases j with j | j
    · change A i j ∈ F
      exact ha i j
    · change (0 : ℂ) ∈ F
      exact F.zero_mem
  · rcases j with j | j
    · change (0 : ℂ) ∈ F
      exact F.zero_mem
    · change B i j ∈ F
      exact hb i j

theorem periodField_kronecker_le [Fintype m] [Fintype n]
    (F : Ground) (A : Sq m) (B : Sq n) :
    periodField F (A ⊗ₖ B) ≤ periodField F A ⊔ periodField F B := by
  let K : Ground := periodField F A ⊔ periodField F B
  have hF : F ≤ K := (base_le_periodField F A).trans le_sup_left
  have hA : DefinedOver K A := DefinedOver.mono (entry_mem F A) le_sup_left
  have hB : DefinedOver K B := DefinedOver.mono (entry_mem F B) le_sup_right
  exact periodField_le hF (hA.kronecker hB)

theorem periodField_diagSum_le [Fintype m] [Fintype n]
    (F : Ground) (A : Sq m) (B : Sq n) :
    periodField F (diagSum A B) ≤ periodField F A ⊔ periodField F B := by
  let K : Ground := periodField F A ⊔ periodField F B
  have hF : F ≤ K := (base_le_periodField F A).trans le_sup_left
  have hA : DefinedOver K A := DefinedOver.mono (entry_mem F A) le_sup_left
  have hB : DefinedOver K B := DefinedOver.mono (entry_mem F B) le_sup_right
  exact periodField_le hF (hA.diagSum hB)

theorem δ_sum [Fintype m] [Fintype n] (A X : Sq m) (B Y : Sq n)
    (D : AmbientDer) (ha : δ A D = A * X) (hb : δ B D = B * Y) :
    δ (diagSum A B) D = diagSum A B * diagSum X Y := by
  have e : δ (diagSum A B) D = diagSum (δ A D) (δ B D) := by
    ext i j
    cases i <;> cases j <;> simp [diagSum]
  rw [e, ha, hb]
  simp [diagSum, Matrix.fromBlocks_multiply]

end Periods
