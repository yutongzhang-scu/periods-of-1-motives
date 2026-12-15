import Periods.FrameBudget

/-! # Building the equations and the pairing polynomials from the raw frames

The two de Rham frame matrices may be polynomial multiples of an actual
frame. Only their image and kernel at the given point are needed.
-/
noncomputable section
open Module Real
open scoped Matrix.Norms.Operator
namespace Periods.Packet
open Weights Sheet

variable {m : Type} [Fintype m] [DecidableEq m]
  {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
  {K bits : ℝ} {w : Weights (m → ℂ)} {u : HodgeStep w}
  {d : ℕ} {x : Fin d → ℂ}
local notation "V" => (m → ℂ)
local notation "E" => End ℂ (m → ℂ)
local notation "AutV" => (End ℂ (m → ℂ))ˣ

structure PolynomialFrame {d : ℕ} (x : Fin d → ℂ) (bits : ℝ)
    (w : Weights V) (J : Subgroup AutV) (g : AutV) (u : HodgeStep w) where
  S : Type
  [cols : Fintype S]
  gen : S → E
  spanning : Submodule.span ℂ (Set.range gen) = lie J ⊔ w.central
  r : ℕ
  basis : Basis (Fin r) ℂ (lie J).dualAnnihilator
  R : Type
  [field : Field R]
  [nf : NumberField R]
  σ : R →+* ℂ
  fieldSize : Heights.degree R ≤ bits
  U : PolyMatrix m R d
  D : PolyMatrix m R d
  genMatrix : S → PolyMatrix m R d
  functional : Fin r → PolyMatrix m R d
  image : ((MvPolynomial.eval₂Hom σ x).mapMatrix U).mulVecLin.range = (LinearMap.ker u.Y).comap g.val
  kernel : ((MvPolynomial.eval₂Hom σ x).mapMatrix D).mulVecLin.ker = (LinearMap.ker u.Y).comap g.val
  genValue : ∀ i, (MvPolynomial.eval₂Hom σ x).mapMatrix (genMatrix i) = LinearMap.toMatrix' (gen i)
  functionalValue : ∀ l i j, MvPolynomial.eval₂Hom σ x (functional l i j) =
    (basis l : Dual ℂ E) (LinearMap.toMatrix'.symm (Matrix.single i j 1))
  smallU : ∀ i j, Bits bits (U i j)
  smallD : ∀ i j, Bits bits (D i j)
  smallGen : ∀ l i j, Bits bits (genMatrix l i j)
  smallFun : ∀ l i j, Bits bits (functional l i j)
  sizeU : ∀ i j, ‖MvPolynomial.eval₂Hom σ x (U i j)‖ ≤ bits
  sizeD : ∀ i j, ‖MvPolynomial.eval₂Hom σ x (D i j)‖ ≤ bits
  sizeGen : ∀ l i j, ‖LinearMap.toMatrix' (gen l) i j‖ ≤ bits
  sizeFun : ∀ l i j, ‖MvPolynomial.eval₂Hom σ x (functional l i j)‖ ≤ bits
  sizeInv : ‖LinearMap.toMatrix' (↑g⁻¹ : E)‖ ≤ bits
  sizeY : ‖LinearMap.toMatrix' u.Y‖ ≤ bits

attribute [instance] PolynomialFrame.cols PolynomialFrame.field PolynomialFrame.nf

namespace PolynomialFrame
variable (p : PolynomialFrame x bits w J g u)

def ev := MvPolynomial.eval₂Hom p.σ x
def U' := p.ev.mapMatrix p.U
def D' := p.ev.mapMatrix p.D
def A : Matrix (Frame.Rows m) p.S (MvPolynomial (Fin d) p.R) :=
  Matrix.of fun i j => Sum.elim
    (fun a : m × m => (p.genMatrix j * p.U) a.1 a.2)
    (fun a : m × m => (p.D * p.genMatrix j) a.1 a.2) i
def rhs : Frame.Rows m → MvPolynomial (Fin d) p.R :=
  Sum.elim (fun _ => 0) (fun a => -p.D a.1 a.2)
def weights (l : Fin p.r) (s : p.S) := ∑ i, ∑ j, p.functional l i j * p.genMatrix s i j

theorem matrix (i : Frame.Rows m) (l : p.S) : p.ev (p.A i l) =
    Sum.elim (fun ij : m × m => (LinearMap.toMatrix' (p.gen l) * p.U') ij.1 ij.2)
      (fun ij : m × m => (p.D' * LinearMap.toMatrix' (p.gen l)) ij.1 ij.2) i := by
  have e : p.ev.mapMatrix (p.genMatrix l) = LinearMap.toMatrix' (p.gen l) := p.genValue _
  rcases i with ⟨i,j⟩ | ⟨i,j⟩
  · change (p.ev.mapMatrix (p.genMatrix l * p.U)) i j = _
    rw [map_mul,e]
    rfl
  · change (p.ev.mapMatrix (p.D * p.genMatrix l)) i j = _
    rw [map_mul,e]
    rfl

theorem coeff (l : Fin p.r) (s : p.S) :
    p.ev (p.weights l s) = (p.basis l : Dual ℂ E) (p.gen s) := by
  let L := (p.basis l : Dual ℂ E).comp (LinearMap.toMatrix'.symm.toLinearMap)
  have ans := MatrixLocus.expand L (LinearMap.toMatrix' (p.gen s))
  have h : L (LinearMap.toMatrix' (p.gen s)) = (p.basis l : Dual ℂ E) (p.gen s) := by simp [L]
  rw [h] at ans
  have e (i j : m) : p.ev (p.genMatrix s i j) = LinearMap.toMatrix' (p.gen s) i j :=
    congrArg (fun A : Sq m => A i j) (p.genValue s)
  have a (i j : m) : p.ev (p.functional l i j) = L (Matrix.single i j 1) := p.functionalValue l i j
  simpa only [weights,map_sum,map_mul,e,a] using ans

def coefficients (hb : 1 ≤ bits) (big : Adequate m K bits) :
    Coefficients x K (costAt bits (sums m)) w J g u where
  S := p.S
  gen := p.gen
  spanning := p.spanning
  U := p.U'
  D := p.D'
  image := p.image
  kernel := p.kernel
  r := p.r
  basis := p.basis
  R := p.R
  σ := p.σ
  fieldSize := p.fieldSize.trans (cost_lo hb _)
  A := p.A
  b := p.rhs
  q := p.weights
  matrix := p.matrix
  rhs := by
    rintro (i|i)
    · exact map_zero p.ev
    · exact map_neg p.ev _
  coeff := p.coeff
  smallA := by
    rintro (i|i) l
    · exact mul_bits _ _ hb p.fieldSize (p.smallGen l) p.smallU _ _
    · exact mul_bits _ _ hb p.fieldSize p.smallD (p.smallGen l) _ _
  smallb := by
    rintro (i|i)
    · apply Bits.mono _ (cost_lo hb _)
      change Bits bits (0 : MvPolynomial (Fin d) p.R)
      simp [Bits,p.fieldSize,show 0 ≤ bits by linarith]
    · exact ((p.smallD _ _).neg).mono (cost_lo hb _)
  smallq := fun l s => pair_bits _ _ hb p.fieldSize (p.smallFun l) (p.smallGen s)
  H := (Fintype.card m : ℝ) * bits^2
  nonneg := by positivity
  entries := by
    intro i l
    change ‖p.ev (p.A i l)‖ ≤ _
    rw [p.matrix]
    rcases i with i|i
    · exact mul_size _ p.U' (p.sizeGen l) p.sizeU _ _
    · exact mul_size p.D' _ p.sizeD (p.sizeGen l) _ _
  budget := big.budget
  M := (Fintype.card m : ℝ)^2 * bits
  positive := by positivity
  functionals := by
    intro l
    apply dual_size
    intro i j
    rw [← p.functionalValue]
    exact p.sizeFun _ _ _
  size := by
    apply le_trans _ big.size
    have a := p.sizeInv
    have b := p.sizeY
    gcongr

end PolynomialFrame
end Periods.Packet
