import Periods.WeightCoordinates

/-! # From (A2) and (A3) to the central linear system

All coefficients in the Lie generators and their annihilator are
constructed from the orbit of one row of monomials. The degree is
fixed independently of the auxiliary degree of the mean order test.
-/
noncomputable section
open Module Filter Real MvPolynomial
open scoped Matrix.Norms.Operator
namespace Periods.Packet
open Weights Sheet Orbit Transport

variable {m ι Γ : Type} [Fintype m] [DecidableEq m]
    {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
    {w : Weights (m → ℂ)} {u : HodgeStep w} {b : ℝ}
    {n d : ℕ} {x : Fin n → ℂ} {Y : ι → Sq m}
    {G : Γ → Matrix m m ℚ_[2]}

local notation "E" => End ℂ (m → ℂ)

structure OrbitRows (G : Γ → Matrix m m ℚ_[2]) (d : ℕ) (b : ℝ) where
  rows : ℕ
  M : Matrix (Fin rows) (Exps m d) ℤ
  span : Submodule.span ℚ_[2] (Set.range (Orbit.cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G))
  small : ∀ i j, ‖M i j‖ ≤ b

def budget (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) (b : ℝ) :=
  max b (max (lieCost m d b) (diffCost m d b))

theorem budget_le : b ≤ budget m d b := le_max_left _ _

theorem budget_subpower {K a : ℕ → ℝ} (grow : Tendsto K atTop atTop)
    (one : ∀ i, 1 ≤ a i) (small : Subpower K a) :
    Subpower K (fun i => budget m d (a i)) := by
  have diff : Subpower K (fun i => diffCost m d (a i)) := by
    intro ε he
    have eh : 0 < ε / 2 := half_pos he
    have h := (tendsto_rpow_atTop eh).comp grow
    filter_upwards [Orbit.subpower grow (Fintype.card (Exps m d)) one small (ε/2) eh,
      h.eventually (eventually_ge_atTop (jacBound m d)),
      grow.eventually (eventually_gt_atTop 0)] with i h1 h2 hi
    change _ ≤ K i ^ (ε/2) at h2
    apply (mul_le_mul h1 h2 (zero_le_one.trans jac_ge) (Real.rpow_nonneg hi.le _)).trans
    rw [← Real.rpow_add hi,add_halves]
  have lie : Subpower K (fun i => lieCost m d (a i)) :=
    Orbit.subpower grow _ (fun i => diff_ge (one i)) diff
  intro ε he
  filter_upwards [small ε he,lie ε he,diff ε he] with i h1 h2 h3
  exact max_le h1 (max_le h2 h3)

/-- Polynomial matrices for the Hodge filtration. No coefficients
of the arithmetic Lie algebra occur in this input. -/
structure FiltrationFrame {n : ℕ} (x : Fin n → ℂ) (b : ℝ)
    {w : Weights (m → ℂ)} (g : (End ℂ (m → ℂ))ˣ) (u : HodgeStep w) where
  R : Type
  [field : Field R]
  [nf : NumberField R]
  σ : R →+* ℂ
  fieldSize : Heights.degree R ≤ b
  U : PolyMatrix m R n
  D : PolyMatrix m R n
  image : ((eval₂Hom σ x).mapMatrix U).mulVecLin.range = (LinearMap.ker u.Y).comap g.val
  kernel : ((eval₂Hom σ x).mapMatrix D).mulVecLin.ker = (LinearMap.ker u.Y).comap g.val
  smallU : ∀ i j, Bits b (U i j)
  smallD : ∀ i j, Bits b (D i j)
  sizeU : ∀ i j, ‖eval₂Hom σ x (U i j)‖ ≤ b
  sizeD : ∀ i j, ‖eval₂Hom σ x (D i j)‖ ≤ b
  sizeInv : ‖LinearMap.toMatrix' (↑g⁻¹ : E)‖ ≤ b
  sizeY : ‖LinearMap.toMatrix' u.Y‖ ≤ b

attribute [instance] FiltrationFrame.field FiltrationFrame.nf

theorem FiltrationFrame.extend (p : FiltrationFrame x b g u) (a : Adapted w) (one : 1 ≤ b)
    (e : LieFrame m (lie J) (lieCost m d b) (diffCost m d b)) :
    Nonempty (PolynomialFrame x (budget m d b) w J g u) := by
  classical
  let S := (m × m) ⊕ a.extreme
  let v : S → m × m → ℤ := Sum.elim e.gens a.unitVector
  have h : b ≤ budget m d b := budget_le
  have h' := one.trans h
  have hf := p.fieldSize.trans h
  have hv (i : S) (j : m × m) : ‖v i j‖ ≤ budget m d b := by
    rcases i with i | i
    · exact (e.small i j).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (a.unitBound _ _).trans h'
  have ht (i j) : ‖e.tests i j‖ ≤ budget m d b :=
    (e.smallDual _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  let mat (f : m × m → ℤ) : PolyMatrix m p.R n :=
    Matrix.of fun i j => C (f (i,j) : p.R)
  have ev (f : m × m → ℤ) (i j) :
      eval₂Hom p.σ x (mat f i j) = (f (i,j) : ℂ) := by
    simp [mat]
  refine ⟨{
    S := S
    gen := fun i => Adapted.ofZ (v i)
    spanning := ?_
    r := _
    basis := e.basis
    R := p.R
    σ := p.σ
    fieldSize := hf
    U := p.U
    D := p.D
    genMatrix := mat ∘ v
    functional := mat ∘ e.tests
    image := p.image
    kernel := p.kernel
    genValue := ?_
    functionalValue := ?_
    smallU := fun i j => (p.smallU i j).mono h
    smallD := fun i j => (p.smallD i j).mono h
    smallGen := fun l i j => constant_bits n h' hf _ (hv l (i,j))
    smallFun := fun l i j => constant_bits n h' hf _ (ht l (i,j))
    sizeU := fun i j => (p.sizeU i j).trans h
    sizeD := fun i j => (p.sizeD i j).trans h
    sizeGen := ?_
    sizeFun := ?_
    sizeInv := p.sizeInv.trans h
    sizeY := p.sizeY.trans h }⟩
  · have eq : Set.range (fun i => Adapted.ofZ (v i)) =
        Set.range (fun i => Adapted.ofZ (e.gens i)) ∪
        Set.range (fun i => Adapted.ofZ (a.unitVector i)) := by
      ext z
      constructor
      · rintro ⟨i|i,rfl⟩
        · exact Or.inl ⟨i,rfl⟩
        · exact Or.inr ⟨i,rfl⟩
      · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
        · exact ⟨Sum.inl i,rfl⟩
        · exact ⟨Sum.inr i,rfl⟩
    rw [eq,Submodule.span_union,a.span]
    exact congrArg (· ⊔ w.central) e.span
  · intro l
    apply Matrix.ext
    intro i j
    rw [Adapted.ofZ_coord]
    exact ev _ _ _
  · intro l i j
    rw [e.coord]
    exact ev _ _ _
  · intro l i j
    rw [Adapted.ofZ_coord,Complex.norm_intCast,← Int.norm_eq_abs]
    exact hv _ _
  · intro l i j
    rw [Function.comp_apply,ev,Complex.norm_intCast,← Int.norm_eq_abs]
    exact ht _ _

theorem FiltrationFrame.construct (p : FiltrationFrame x b g u) (a : Adapted w) (one : 1 ≤ b)
    (mark : IsMarked J Y) (matchG : Matching Y G) (e : Elimination.Uniform)
    (r : OrbitRows G (degree m e) b) :
    Nonempty (PolynomialFrame x (budget m (degree m e) b) w J g u) := by
  obtain ⟨f⟩ := lie_frame mark (generates e _ le_rfl) matchG r.M r.span one r.small
  exact p.extend a one f

end Periods.Packet
