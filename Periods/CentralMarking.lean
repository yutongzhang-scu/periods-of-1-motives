import Periods.TangentIdentities
import Periods.GradedRecovery
import Periods.CentralEstimates

/-! # Recovering the central setup in a single marking

Only the filtration at the selected point and the original, unpivoted
coefficient data occur in the input. The Lie algebra, conjugated Hodge
operator and central endomorphism are constructed after the graded
and adjacent comparisons, independently of the choice of lift.
-/
noncomputable section
open Module Real
open scoped Matrix.Norms.Operator
namespace Periods.Packet
open Transport Weights
variable {m ι : Type} [Fintype m] [DecidableEq m]
  {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
  {K α C bits : ℝ} {Y : ι → Sq m} {w : Weights (m → ℂ)}
local notation "V" => (m → ℂ)
local notation "E" => End ℂ (m → ℂ)
local notation "AutV" => (End ℂ (m → ℂ))ˣ

/-- The first Deligne cocharacter in the marked fiber. -/
structure HodgeStep (w : Weights V) where
  Y : E
  square : ∀ v, Y (Y v) = - Y v
  lattice : ∀ v, Y v ∈ w.W₁
  torus : ∀ v ∈ w.W₂, Y v = -v

def TestData.setup (t : TestData K α C J g) (u : HodgeStep t.w)
    (mark : IsMarked J Y) (hy : u.Y ∈ lie J) (j : AutV) (hj : j ∈ J) :
    LastBlock.Setup V where
  W₁ := t.w.W₁
  W₂ := t.w.W₂
  nested := t.w.nested
  J := lie J
  bracket := lie_bracket mark
  stable₁ := lie_stable _ (fun a ha => (t.ext.preserves a ha).1)
  stable₂ := lie_stable _ (fun a ha => (t.ext.preserves a ha).2)
  Z := (↑j⁻¹ : E) * u.Y * j.val
  mem := lie_conjugate j hj u.Y hy
  indices := by
    intro v
    have left (x : V) : j.val ((↑j⁻¹ : E) x) = x := DFunLike.congr_fun j.val_inv x
    simp only [Module.End.mul_apply,left,u.square,map_neg]
  lattice := fun v => (t.ext.preserves j⁻¹ (J.inv_mem hj)).1 _ (u.lattice _)
  torus := by
    intro v hv
    have right (x : V) : (↑j⁻¹ : E) (j.val x) = x := DFunLike.congr_fun j.inv_val x
    rw [Module.End.mul_apply,Module.End.mul_apply,u.torus _ ((t.ext.preserves _ hj).2 v hv),map_neg,right]

structure Coefficients {d : ℕ} (x : Fin d → ℂ) (K bits : ℝ) (w : Weights V)
    (J : Subgroup AutV) (g : AutV) (u : HodgeStep w) where
  S : Type
  [cols : Fintype S]
  gen : S → E
  spanning : Submodule.span ℂ (Set.range gen) = lie J ⊔ w.central
  U : Sq m
  D : Sq m
  image : U.mulVecLin.range = (LinearMap.ker u.Y).comap g.val
  kernel : D.mulVecLin.ker = (LinearMap.ker u.Y).comap g.val
  r : ℕ
  basis : Basis (Fin r) ℂ (lie J).dualAnnihilator
  R : Type
  [field : Field R]
  [nf : NumberField R]
  σ : R →+* ℂ
  fieldSize : Heights.degree R ≤ bits
  A : Matrix (Frame.Rows m) S (MvPolynomial (Fin d) R)
  b : Frame.Rows m → MvPolynomial (Fin d) R
  q : Fin r → S → MvPolynomial (Fin d) R
  matrix : ∀ i l, MvPolynomial.eval₂Hom σ x (A i l) =
    Sum.elim (fun ij : m × m => (LinearMap.toMatrix' (gen l) * U) ij.1 ij.2)
      (fun ij : m × m => (D * LinearMap.toMatrix' (gen l)) ij.1 ij.2) i
  rhs : ∀ i, MvPolynomial.eval₂Hom σ x (b i) =
    Sum.elim (fun _ => 0) (fun ij : m × m => -D ij.1 ij.2) i
  coeff : ∀ i l, MvPolynomial.eval₂Hom σ x (q i l) = (basis i : Dual ℂ E) (gen l)
  smallA : ∀ i l, Sheet.Bits bits (A i l)
  smallb : ∀ i, Sheet.Bits bits (b i)
  smallq : ∀ i l, Sheet.Bits bits (q i l)
  H : ℝ
  nonneg : 0 ≤ H
  entries : ∀ i l, ‖MvPolynomial.eval₂Hom σ x (A i l)‖ ≤ H
  budget : ∀ n ≤ Fintype.card (Frame.Rows m), (n.factorial : ℝ) * H^n ≤ exp K
  M : ℝ
  positive : 0 ≤ M
  functionals : ∀ i X, ‖(basis i : Dual ℂ E) X‖ ≤ M * ‖LinearMap.toMatrix' X‖
  size : 2 * M * ‖LinearMap.toMatrix' (↑g⁻¹ : E)‖ * ‖LinearMap.toMatrix' u.Y‖ ≤ exp K

attribute [instance] Coefficients.cols Coefficients.field Coefficients.nf
variable {d : ℕ} {x : Fin d → ℂ}

def TestData.central (t : TestData K α C J g) (u : HodgeStep t.w)
    (p : Coefficients x K bits t.w J g u)
    (mark : IsMarked J Y) (hy : u.Y ∈ lie J) (j : AutV) (hj : j ∈ J)
    (b : AutV) (hb : b ∈ t.w.last) : CentralInput x K bits J g j b where
  s := t.setup u mark hy j hj
  a := b.val-1
  ha := hb
  unip := Units.ext (show b.val = 1+(b.val-1) by abel)
  realization := fun _ h => h
  Y := u.Y
  hY := hy
  conjugate := rfl
  frame := ⟨p.S,p.gen,p.spanning,p.U,p.D,p.image,p.kernel⟩
  r := p.r
  basis := p.basis
  polynomials i := {
    R := p.R
    σ := p.σ
    system := ⟨p.A,p.b,p.q i,p.matrix,p.rhs,p.coeff i⟩
    fieldSize := p.fieldSize
    matrix := p.smallA
    rhs := p.smallb
    weights := p.smallq i
  }
  H := p.H
  nonneg := p.nonneg
  entries i l := by
    have h := p.entries i l
    rw [p.matrix i l] at h
    exact h
  budget := p.budget
  M := p.M
  positive := p.positive
  functionals := p.functionals
  size := p.size

theorem TestData.member (t : TestData K α C J g) (u : HodgeStep t.w)
    (p : Coefficients x K bits t.w J g u)
    (mark : IsMarked J Y) (hy : u.Y ∈ lie J)
    {γ : ℝ} (one : 1 ≤ bits) (gap : Sheet.Gap K γ (enlarged m bits) x)
    (e : Exact K α C) (hK : 1 < K) (hγ : γ < 1)
    (close : ‖LinearMap.toMatrix' g.val - 1‖ ≤ exp (-4*K)) : g ∈ J := by
  obtain ⟨j,hj,b,hb,eq⟩ := t.remove mark e
  exact central_finish hj eq ((t.central u p mark hy j hj b hb).data mark eq one gap close) hK hγ

end Periods.Packet
