import Periods.LiftRelations
import Periods.PureHeight

/-! # From local vector-extension computations to the packet height bound -/
noncomputable section
open Real NumberField Filter
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F]

/-- Local coordinates of a column of a signed relation. The integer
length counts all marked points with multiplicities on both sides. -/
structure Column (x E : ℝ) (l : ℕ) where
  rel : Relation E l
  coord : x ≤ ‖rel.delta‖

structure ArchColumn (x E : ℝ) (l : ℕ) extends Column x E l where
  scale : ∀ (n : ℕ) (v : rel.V), ‖n • v‖ = (n : ℝ) * ‖v‖

structure FiniteColumn (x E : ℝ) (l : ℕ) extends Column x E l where
  ultra : ∀ u v : rel.V, ‖u+v‖ ≤ max ‖u‖ ‖v‖
  p : ℕ
  hp : 0 < p
  t : ℝ
  ht : 0 ≤ t
  ht' : t < 1
  scale : ∀ (a : ℕ) (v : rel.V), ‖(p^a) • v‖ = t^a * ‖v‖
  divisible : ∀ (a : ℕ) (x : rel.A), ∃ y, (p^a) • y = x

/-- Summing the local estimates. The profiles for the local sections
and the vector kernel map are independent. -/
theorem liftrelations {z : F} {C L : Profile F} {H hL : ℝ} (l : ℕ)
    (hc : C.Fits H) (hl : L.Fits hL)
    (inf : ∀ v : InfinitePlace F, ArchColumn (v z) (exp (C.arch v + L.arch v)) l)
    (fin : ∀ v : FinitePlace F, FiniteColumn (v z) (exp (C.fin v + L.fin v)) l) :
    height z ≤ H + hL + log (4 * (l : ℝ) + 8) := by
  have hlog : 0 ≤ log (4 * (l : ℝ) + 8) := log_nonneg (by linarith [(Nat.cast_nonneg (α := ℝ) l)])
  apply ((hc.add hl).add (Profile.infinity_fits F _ hlog)).height_le
  constructor
  · intro v
    have h := (inf v).coord.trans ((inf v).rel.arch (exp_pos _).le (inf v).scale)
    change _ ≤ exp ((C.arch v + L.arch v) + log (4 * (l : ℝ) + 8))
    rwa [exp_add, exp_log (by positivity), mul_comm]
  · intro v
    let d := fin v
    change _ ≤ exp ((C.fin v + L.fin v) + 0)
    rw [add_zero]
    exact d.coord.trans (d.rel.finite (exp_pos _).le d.ultra d.p d.hp d.t d.ht d.ht'
      d.scale d.divisible)

/-- The local geometry needed for a pure coordinate. -/
structure Pure (z : F) where
  profile : Profile F
  H : ℝ
  fits : profile.Fits H
  a : ℝ
  N : ℝ
  ha : 0 ≤ a
  hn : 0 ≤ N
  m : ℕ
  fin : ∀ w : FinitePlace F, CurveChart w z m (profile.fin w)
  inf : ∀ w : InfinitePlace F, Sector (w z) (profile.arch w) a N

def Pure.cost {z : F} (p : Pure z) : ℝ :=
  ((p.m : ℝ) + 2*p.a)*p.H + (2*p.a + log (1+p.N))

theorem Pure.bound {z : F} (p : Pure z) : height z ≤ p.cost :=
  pure_integral p.m p.ha p.hn p.fits p.fin p.inf

/-- Scalar expression for a coordinate in prescribed frames. This inductive
relation permits sums and products of arbitrary fixed arity, including
division by nonzero frame determinants. Costs are computed at every node. -/
inductive Estimate (F : Type) [Field F] [NumberField F] : F → ℝ → Prop
  | base (x : F) : Estimate F x (height x)
  | pure (x : F) (p : Pure x) : Estimate F x p.cost
  | delta (z : F) (C L : Profile F) (H hL : ℝ) (l : ℕ)
      (hc : C.Fits H) (hl : L.Fits hL)
      (inf : ∀ v : InfinitePlace F, ArchColumn (v z) (exp (C.arch v + L.arch v)) l)
      (fin : ∀ v : FinitePlace F, FiniteColumn (v z) (exp (C.fin v + L.fin v)) l) :
      Estimate F z (H + hL + log (4 * (l : ℝ) + 8))
  | sub {x y : F} {u v : ℝ} : Estimate F x u → Estimate F y v →
      Estimate F (x-y) (log 2 + u + v)
  | add {x y : F} {u v : ℝ} : Estimate F x u → Estimate F y v →
      Estimate F (x+y) (log 2 + u + v)
  | mul {x y : F} {u v : ℝ} : Estimate F x u → Estimate F y v → Estimate F (x*y) (u+v)
  | div {x y : F} {u v : ℝ} : Estimate F x u → Estimate F y v → Estimate F (x/y) (u+v)

theorem Estimate.bound {x : F} {u : ℝ} (h : Estimate F x u) : height x ≤ u := by
  induction h with
  | base => exact le_rfl
  | pure x p => exact p.bound
  | delta z C L H hL l hc hl inf fin => exact liftrelations l hc hl inf fin
  | sub _ _ h₁ h₂ => exact (height_sub _ _).trans (add_le_add (add_le_add le_rfl h₁) h₂)
  | @add x y u v _ _ h₁ h₂ =>
    have e : height (-y) = height y := by simp [height, Height.logHeight₁_neg]
    have b := height_sub x (-y)
    rw [sub_neg_eq_add, e] at b
    exact b.trans (add_le_add (add_le_add le_rfl h₁) h₂)
  | mul _ _ h₁ h₂ => exact (height_mul _ _).trans (add_le_add h₁ h₂)
  | div _ _ h₁ h₂ => exact (height_div _ _).trans (add_le_add h₁ h₂)

/-- The same threshold applies to all coordinates of every tensor for which
the local calculations, conjugation bound and packet budget are available. -/
theorem exact_coordinates {α C : ℝ} (ha : α < 1) (hc : 0 < C) :
    ∀ᶠ K : ℝ in atTop, ∀ (L : Type) [Field L] [NumberField L]
      (S : Finset (InfinitePlace L)) (x y : L) (u v H δ : ℝ),
      0 < δ → δ * degree L ≤ Arithmetic.weight S → H ≤ δ * K^α →
      Estimate L x u → Estimate L y v → log 2 + u + v ≤ C * H →
      (∀ w ∈ S, w (x-y) ≤ exp (-K)) → x = y := by
  filter_upwards [Arithmetic.exact_at_scale ha hc] with K hk
  intro L _ _ S x y u v H δ hδ hS hH hx hy cost tiny
  apply sub_eq_zero.mp
  apply hk L S _ H δ hδ hS hH _ tiny
  exact (div_le_iff₀ (degree_pos L)).mp ((Estimate.sub hx hy).bound.trans cost)

end Periods.Heights
