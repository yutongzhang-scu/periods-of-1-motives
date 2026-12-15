import Periods.ConjugatePacket
import Periods.PacketRecovery
import Periods.PacketBounds

/-! # From coordinate estimates to membership in the moving subgroup (§5)
Each arithmetic comparison below is for *one* coordinate. The number
field is allowed to change even between coordinates of a single tensor. -/

noncomputable section
open Module Real Filter NumberField
namespace Periods.Packet

def Exact (K α C : ℝ) : Prop :=
  ∀ x y, PacketCoordinate K α C x y → x = y

theorem eventually_exact {α C : ℝ} (ha : α < 1) (hc : 0 < C) :
    ∀ᶠ K : ℝ in atTop, Exact K α C := by
  filter_upwards [Arithmetic.exact_at_scale ha hc] with K hK
  exact fun _ _ e => e.exact hK

/-- Coordinates of two de Rham tensors in a common frame, with an
injective test for equality. -/
structure Tests (K α C : ℝ) {W : Type} (x y : W) where
  n : ℕ
  original : Fin n → ℂ
  transported : Fin n → ℂ
  covariance : original = transported → x = y
  coord : ∀ i, PacketCoordinate K α C (original i) (transported i)

theorem Tests.equal {K α C : ℝ} {W : Type} {x y : W} (t : Tests K α C x y)
    (h : Exact K α C) : x = y :=
  t.covariance (funext fun i => h _ _ (t.coord i))

variable {V B U G : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup B] [Module ℂ B] [AddCommGroup U] [Module ℂ U] [Group G]
local notation "𝔤" => End ℂ V

/-- Common linear data at a point. The graded projection is used only
on weight-preserving elements. The kernel of the adjacent map is the last block D.
Arithmetic tests are required only for invariant tensors and the
auxiliary morphism. -/
structure Blocks (K α C : ℝ) (J : Subgroup (End ℂ V)ˣ) (g : (End ℂ V)ˣ)
    (G B U : Type) [Group G] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup U] [Module ℂ U] where
  gr : (End ℂ V)ˣ → G
  J₀ : Subgroup G
  unipotent : Subgroup (End ℂ V)ˣ
  fiber : ∀ a ∈ J₀, ∃ j ∈ J, gr j = a
  quotient : ∀ j ∈ J, gr j = gr g → j⁻¹*g ∈ unipotent
  R : G → End ℂ B
  ev : G → Dual ℂ B
  I : Submodule ℂ B
  cuts : ∀ a, (∀ f ∈ I, ev a f = 0) ↔ a ∈ J₀
  translate : ∀ f, ev (gr g)⁻¹ f = ev 1 (R (gr g) f)
  P : End ℂ B
  image : P.range = I
  invariant : Set (End ℂ B)
  span : P ∈ Submodule.span ℂ invariant
  pure : ∀ X ∈ invariant, Tests K α C (R (gr g) * X) (X * R (gr g))
  D : Subgroup (End ℂ V)ˣ
  adj : (End ℂ V)ˣ → U
  mul : ∀ a ∈ unipotent, ∀ b ∈ unipotent, adj (a*b) = adj a + adj b
  ker : ∀ a ∈ unipotent, adj a = 0 ↔ a ∈ D
  B₁ : Submodule ℂ U
  lifts : ∀ b ∈ B₁, ∃ a ∈ J, a ∈ unipotent ∧ adj a = b
  proj : End ℂ U
  kill : ∀ u ∈ B₁, proj u = 0
  section_eq : ∀ u, proj u - u ∈ B₁
  c : U
  mixed : ∀ j ∈ J, gr j = gr g →
    Tests K α C (auxMap proj c (adj (j⁻¹*g),1)) (auxMap proj c (0,1))

variable {K α C γ : ℝ} {J : Subgroup (End ℂ V)ˣ} {g : (End ℂ V)ˣ}

theorem Blocks.remove (p : Blocks K α C J g G B U) (h : Exact K α C) :
    ∃ j ∈ J, ∃ b ∈ p.D, g = j*b := by
  have hg := graded p.J₀ (p.gr g) p.R p.ev p.I p.cuts p.translate p.P
    p.image p.invariant p.span (fun X hx => (p.pure X hx).equal h)
  obtain ⟨j,hj,he⟩ := p.fiber _ hg
  have hK : j⁻¹*g ∈ p.unipotent := p.quotient _ hj he
  have ker := (projection p.proj p.B₁ p.kill p.section_eq).2
  apply mod_central J p.unipotent p.D p.adj p.mul p.ker g j hj hK p.proj p.c
  · rw [ker]
    exact p.lifts
  · exact (p.mixed j hj he).equal h

/-- Compatible choices at the central factor. All pivot data refer to
the actual pulled back Hodge step. -/
structure CentralData (K γ : ℝ) (J : Subgroup (End ℂ V)ˣ) (g j b : (End ℂ V)ˣ) where
  s : LastBlock.Setup V
  a : 𝔤
  ha : a ∈ s.d
  unip : b = s.unipotent a ha
  integrate : ∀ x, ∀ hx : x ∈ s.d, x ∈ s.J → s.unipotent x hx ∈ J
  Y : 𝔤
  hY : Y ∈ s.J
  conjugate : (↑j⁻¹ : 𝔤) * Y * ↑j = s.Z
  pivot : Pivot s ((LinearMap.ker Y).comap (↑g : 𝔤))
  r : ℕ
  basis : Basis (Fin r) ℂ s.J.dualAnnihilator
  gap : ∀ i, pivot.numerator (basis i) = 0 ∨ exp (-(K^γ)) ≤ ‖pivot.numerator (basis i)‖
  den : ‖pivot.A.det‖ ≤ exp K
  tiny : ∀ i, ‖(basis i : Dual ℂ 𝔤) ((↑g⁻¹ : 𝔤) * Y * ↑g - Y)‖ ≤ exp (-3*K)

theorem central_finish {j b : (End ℂ V)ˣ} (hj : j ∈ J) (eq : g = j*b)
    (p : CentralData K γ J g j b) (hK : 1 < K) (hγ : γ < 1) : g ∈ J := by
  obtain ⟨s,a,ha,hu,hi,Y,hy,hz,piv,r,basis,gap,den,tiny⟩ := p
  cases eq
  cases hu
  exact recover s J hi ha j hj Y hz hy piv basis hK hγ gap den tiny

/-- The quantifier over packet points comes *after* the uniform threshold.
This is conditional on the geometric test data and the pivot estimates. -/
theorem packet_of_tests {α C γ : ℝ} (ha : α < 1) (hc : 0 < C) (hγ : γ < 1) :
    ∀ᶠ K : ℝ in atTop, ∀ (J : Subgroup (End ℂ V)ˣ) (g : (End ℂ V)ˣ)
      (p : Blocks K α C J g G B U),
      (∀ j ∈ J, ∀ b ∈ p.D, g = j*b → Nonempty (CentralData K γ J g j b)) → g ∈ J := by
  filter_upwards [eventually_exact ha hc, eventually_gt_atTop 1] with K h hK
  intro J g p pivot
  obtain ⟨j,hj,b,hb,e⟩ := p.remove h
  obtain ⟨q⟩ := pivot j hj b hb e
  exact central_finish hj e q hK hγ

end Periods.Packet
