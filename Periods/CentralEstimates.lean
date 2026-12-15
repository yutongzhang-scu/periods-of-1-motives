import Periods.PacketAssembly
import Periods.MarkedGroup
import Periods.DeterminantCost
import Periods.PivotPolynomial
import Periods.PolynomialGap
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Quantitative inputs before the final Cramer test

The gap applies to all polynomials within a common complexity budget.
The specialized numerator must be shown to respect this budget. -/
noncomputable section
open Module Real Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Packet

variable {m : Type} [Fintype m] [DecidableEq m]
local notation "V" => (m → ℂ)
local notation "EndV" => Module.End ℂ V

/-- Bound the tested difference using the rate for g - 1. -/
theorem tested_error {K : ℝ} (g : (EndV)ˣ) (Y : EndV) (f : Module.Dual ℂ EndV)
    (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ X, ‖f X‖ ≤ M * ‖LinearMap.toMatrix' X‖)
    (size : 2 * M * ‖LinearMap.toMatrix' (↑g⁻¹ : EndV)‖ * ‖LinearMap.toMatrix' Y‖ ≤ exp K)
    (close : ‖LinearMap.toMatrix' (↑g : EndV) - 1‖ ≤ exp (-4*K)) :
    ‖f ((↑g⁻¹ : EndV) * Y * ↑g - Y)‖ ≤ exp (-3*K) := by
  let e : EndV ≃ₐ[ℂ] Matrix m m ℂ := LinearMap.toMatrixAlgEquiv'
  let u := Units.map e.toMonoidHom g
  have err := PacketBounds.conjugation_sub_self_norm_le u (e Y)
  apply (bound _).trans
  rw [map_sub, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul]
  refine (mul_le_mul_of_nonneg_left err hM).trans ?_
  change M * (‖LinearMap.toMatrix' (↑g⁻¹ : EndV)‖ * ‖LinearMap.toMatrix' Y‖ *
    ‖LinearMap.toMatrix' (↑g : EndV) - 1‖ + ‖LinearMap.toMatrix' (↑g⁻¹ : EndV)‖ *
    ‖LinearMap.toMatrix' (↑g : EndV) - 1‖ * ‖LinearMap.toMatrix' Y‖) ≤ _
  have h := mul_le_mul size close (norm_nonneg _) (exp_pos _).le
  rw [← exp_add, show K + -4*K = -3*K by ring] at h
  exact le_trans (le_of_eq (by ring)) h

/-- Specialization of the polynomial gap at one point. All four sizes use a common bound. -/
structure GapTest {s : LastBlock.Setup V} {F : Submodule ℂ V} (p : Pivot s F)
    (f : Module.Dual ℂ EndV) {d : ℕ} (x : Fin d → ℂ) (budget : ℝ) where
  R : Type
  [field : Field R]
  [nf : NumberField R]
  σ : R →+* ℂ
  system : PolynomialPivot p f R d (MvPolynomial.eval₂Hom σ x)
  small : Sheet.Bits budget system.numerator

omit [Fintype m] [DecidableEq m] in
theorem GapTest.specialize {s : LastBlock.Setup V} {F : Submodule ℂ V}
    {p : Pivot s F} {f : Module.Dual ℂ EndV} {K γ b : ℝ} {d : ℕ} {x : Fin d → ℂ}
    (a : GapTest p f x b) (gap : Sheet.Gap K γ b x) :
    p.numerator f = 0 ∨ exp (-(K^γ)) ≤ ‖p.numerator f‖ := by
  let := a.field
  let := a.nf
  have e := gap ⟨a.R, a.σ, a.system.numerator⟩ a.small
  change MvPolynomial.eval₂Hom a.σ x a.system.numerator = 0 ∨
    exp (-(K^γ)) ≤ ‖MvPolynomial.eval₂Hom a.σ x a.system.numerator‖ at e
  rw [a.system.eval_numerator] at e
  exact e

/-- Entrywise polynomial data before choosing any pivot indices. -/
structure SystemTest {s : LastBlock.Setup V} {F : Submodule ℂ V} (p : System s F)
    (f : Module.Dual ℂ EndV) {d : ℕ} (x : Fin d → ℂ) (budget : ℝ) where
  R : Type
  [field : Field R]
  [nf : NumberField R]
  σ : R →+* ℂ
  system : PolynomialSystem p f R d (MvPolynomial.eval₂Hom σ x)
  fieldSize : Heights.degree R ≤ budget
  matrix : ∀ i j, Sheet.Bits budget (system.A i j)
  rhs : ∀ i, Sheet.Bits budget (system.b i)
  weights : ∀ i, Sheet.Bits budget (system.w i)

def enlarged (m : Type) [Fintype m] (b : ℝ) :=
  Sheet.costAt b (Sheet.operations (Fintype.card (Frame.Rows m)))

omit [DecidableEq m] in
def SystemTest.pivot {s : LastBlock.Setup V} {F : Submodule ℂ V} {p : System s F}
    {f : Module.Dual ℂ EndV} {d : ℕ} {x : Fin d → ℂ} {b : ℝ}
    (t : SystemTest p f x b) (hb : 1 ≤ b) (e : ∃ X, s.Solves F X)
    (size : Fintype.card p.R ≤ Fintype.card (Frame.Rows m)) :
    GapTest (p.pivot e) f x (enlarged m b) := by
  let := t.field
  let := t.nf
  let a := RankMinor.select p.matrix
  refine ⟨t.R,t.σ,t.system.minor a e,?_⟩
  change Sheet.Bits (enlarged m b) (t.system.numerator a)
  apply Sheet.Bits.mono _ (Sheet.cost_mono hb
    (Sheet.operations_mono (p.matrix.rank_le_card_height.trans size)))
  exact Sheet.Bits.numerator (t.system.A.submatrix a.rows a.cols) (t.system.b ∘ a.rows)
    (t.system.w ∘ a.cols) hb t.fieldSize
    (fun i j => t.matrix (a.rows i) (a.cols j)) (fun i => t.rhs (a.rows i)) (fun i => t.weights (a.cols i))

/-- Main central step prior to specialization and norm estimation. -/
structure CentralInput {d : ℕ} (x : Fin d → ℂ) (K bits : ℝ) (J : Subgroup (EndV)ˣ) (g j b : (EndV)ˣ) where
  s : LastBlock.Setup V
  a : EndV
  ha : a ∈ s.d
  unip : b = s.unipotent a ha
  realization : ∀ X ∈ s.J, LinearMap.toMatrix' X ∈ MatrixLocus.tangent (Transport.groupRelations J)
  Y : EndV
  hY : Y ∈ s.J
  conjugate : (↑j⁻¹ : EndV) * Y * ↑j = s.Z
  frame : Frame s ((LinearMap.ker Y).comap (↑g : EndV))
  r : ℕ
  basis : Basis (Fin r) ℂ s.J.dualAnnihilator
  polynomials : ∀ i, SystemTest frame.system (basis i) x bits
  H : ℝ
  nonneg : 0 ≤ H
  entries : ∀ i l, ‖frame.system.matrix i l‖ ≤ H
  budget : ∀ n ≤ Fintype.card (Frame.Rows m), (n.factorial : ℝ) * H^n ≤ exp K
  M : ℝ
  positive : 0 ≤ M
  functionals : ∀ i X, ‖(basis i : Module.Dual ℂ EndV) X‖ ≤ M * ‖LinearMap.toMatrix' X‖
  size : 2 * M * ‖LinearMap.toMatrix' (↑g⁻¹ : EndV)‖ * ‖LinearMap.toMatrix' Y‖ ≤ exp K

theorem CentralInput.consistent {K : ℝ} {J : Subgroup (EndV)ˣ} {g j b : (EndV)ˣ}
    {d : ℕ} {x : Fin d → ℂ} {bits : ℝ}
    (c : CentralInput x K bits J g j b) (eq : g = j*b) :
    ∃ X, c.s.Solves ((LinearMap.ker c.Y).comap (↑g : EndV)) X := by
  have h := (c.s.lemma_5_2 c.ha j c.Y c.conjugate).1
  have e : g = j * c.s.unipotent c.a c.ha := eq.trans (congrArg (j * ·) c.unip)
  simpa only [e] using h

def CentralInput.data {K γ : ℝ} {J : Subgroup (EndV)ˣ} {g j b : (EndV)ˣ}
    {d : ℕ} {x : Fin d → ℂ} {bits : ℝ}
    (c : CentralInput x K bits J g j b) {ι : Type} {Z : ι → Sq m}
    (marked : Transport.IsMarked J Z) (eq : g = j*b) (one : 1 ≤ bits)
    (gap : Sheet.Gap K γ (enlarged m bits) x)
    (close : ‖LinearMap.toMatrix' (↑g : EndV) - 1‖ ≤ exp (-4*K)) : CentralData K γ J g j b where
  s := c.s
  a := c.a
  ha := c.ha
  unip := c.unip
  integrate := marked.integrate c.s c.realization
  Y := c.Y
  hY := c.hY
  conjugate := c.conjugate
  pivot := c.frame.system.pivot (c.consistent eq)
  r := c.r
  basis := c.basis
  gap i := ((c.polynomials i).pivot one (c.consistent eq) le_rfl).specialize gap
  den := (minor_bound c.nonneg _ (c.frame.system.selected_entries (c.consistent eq) c.entries)).trans
    (c.budget _ (c.frame.system.size (c.consistent eq)).2)
  tiny i := tested_error g c.Y _ c.M c.positive (c.functionals i) c.size close

end Periods.Packet
