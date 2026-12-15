import Periods.SectionCharts

/-! # The joint height of signed lift relations (§4)

The input names the local extensions, their section polynomials and
the actual lifted differences at each place. The output is a joint
Weil height with a constant independent of the extension field and
of the homomorphism. -/
noncomputable section
open Real NumberField
namespace Periods.Heights
variable {F : Type} [Field F] [NumberField F]
    {I J U W : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype W]
    {N : Matrix J I ℤ} {i : I} {n r : ℕ} {B H : ℝ}
    {coeff : Fin r → F} {L : Matrix W U F} {Δ : Matrix W I F}

/-- A column in the local realization. The readout is the max-norm
coordinate property. The identity involving `Delta` is in the extension
itself, before applying either local bound. -/
structure AtPlace (N : Matrix J I ℤ) (i : I) (v : F → ℝ) (coeff : Fin r → F) (n : ℕ)
    (L : Matrix W U F) (Δ : Matrix W I F) where
  p : Lifted N i
  charts : p.Patches v coeff n L
  vector : p.VB
  difference : p.injB vector = p.Delta
  read : ∀ j, v (Δ j i) ≤ ‖vector‖

structure ArchAt (N : Matrix J I ℤ) (i : I) (v : InfinitePlace F)
    (coeff : Fin r → F) (n : ℕ) (L : Matrix W U F) (Δ : Matrix W I F)
    extends AtPlace N i (v ·) coeff n L Δ where
  scale : ∀ (a : ℕ) (x : p.VB), ‖a • x‖ = (a:ℝ)*‖x‖

structure FiniteAt (N : Matrix J I ℤ) (i : I) (v : FinitePlace F)
    (coeff : Fin r → F) (n : ℕ) (L : Matrix W U F) (Δ : Matrix W I F)
    extends AtPlace N i (v ·) coeff n L Δ where
  ultraA : ∀ x y : p.VA, ‖x+y‖ ≤ max ‖x‖ ‖y‖
  ultraB : ∀ x y : p.VB, ‖x+y‖ ≤ max ‖x‖ ‖y‖
  prime : ℕ
  pos : 0 < prime
  t : ℝ
  nonneg : 0 ≤ t
  lt : t < 1
  scale : ∀ (a : ℕ) (x : p.VB), ‖(prime^a) • x‖ = t^a * ‖x‖
  divisible : ∀ (a : ℕ) (x : p.A), ∃ y, (prime^a) • y = x

def archCost (n u : ℕ) := log (Lifted.patchFactor n u)

theorem archCost_nn (n u : ℕ) : 0 ≤ archCost n u := log_nonneg (Lifted.factor_ge _ _)

def sectionProfile (coeff : Fin r → F) (n u : ℕ) :=
  Profile.joint coeff + Profile.infinity F (archCost n u) (archCost_nn _ _)

theorem sectionProfile_fits (hh : ∀ j, height (coeff j) ≤ H) (n u : ℕ) :
    (sectionProfile coeff n u).Fits ((r:ℝ)*H + archCost n u) := by
  simpa only [sectionProfile,Fintype.card_fin] using
    (Profile.joint_fits coeff hh).add (Profile.infinity_fits F _ (archCost_nn n u))

def ArchAt.asColumn {v : InfinitePlace F} (p : ArchAt N i v coeff n L Δ) (j : W) :
    ArchColumn (v (Δ j i))
      (exp ((sectionProfile coeff n (Fintype.card U)).arch v + (Profile.matrix L).arch v))
      (lengthBudget N) := by
  have h := p.charts.arch (fun k => (Profile.joint_controls coeff k).1 v)
    (fun a b => (Profile.matrix_controls L a b).1 v) ((Profile.matrix L).arch_nn v)
  refine ⟨⟨p.p.column h,?_⟩,p.scale⟩
  have eq : p.vector = (p.p.column h).delta :=
    p.p.injective (p.difference.trans (p.p.column_value h).symm)
  exact (p.read j).trans_eq (congrArg (fun x : p.p.VB => ‖x‖) eq)

def FiniteAt.asColumn {v : FinitePlace F} (p : FiniteAt N i v coeff n L Δ) (j : W) :
    FiniteColumn (v (Δ j i))
      (exp ((sectionProfile coeff n (Fintype.card U)).fin v + (Profile.matrix L).fin v))
      (lengthBudget N) := by
  have h := p.charts.finite (fun k => (Profile.joint_controls coeff k).2 v)
    (fun a b => (Profile.matrix_controls L a b).2 v) ((Profile.matrix L).fin_nn v)
    p.ultraA p.ultraB
  change FiniteColumn _ (exp (((Profile.joint coeff).fin v+0) + _)) _
  rw [add_zero]
  refine ⟨⟨p.p.column h,?_⟩,p.ultraB,p.prime,p.pos,p.t,p.nonneg,p.lt,p.scale,p.divisible⟩
  have eq : p.vector = (p.p.column h).delta :=
    p.p.injective (p.difference.trans (p.p.column_value h).symm)
  exact (p.read j).trans_eq (congrArg (fun x : p.p.VB => ‖x‖) eq)

structure Relations (N : Matrix J I ℤ) (L : Matrix W U F) (Δ : Matrix W I F)
    (r n : ℕ) (B H : ℝ) where
  coefficients : Fin r → F
  frames : ∀ j, height (coefficients j) ≤ B * (1+H)
  arch : ∀ i v, ArchAt N i v coefficients n L Δ
  finite : ∀ i v, FiniteAt N i v coefficients n L Δ

def relationCost (r n u w s : ℕ) (B : ℝ) :=
  (r:ℝ)*B + archCost n u + (w:ℝ)*u + (4*(s:ℝ)+8) + 1

variable (p : Relations N L Δ r n B H)

include p in
theorem Relations.coordinate (i : I) (j : W) :
    height (Δ j i) ≤ r * (B * (1+H)) + archCost n (Fintype.card U) +
      (Fintype.card (W × U) : ℝ) * matHeight L + log (4 * (lengthBudget N : ℝ) + 8) :=
  liftrelations _ (sectionProfile_fits p.frames n (Fintype.card U))
    (Profile.matrix_fits L) (fun v => (p.arch i v).asColumn j) (fun v => (p.finite i v).asColumn j)

theorem log_length (N : Matrix J I ℤ) :
    log (4 * (lengthBudget N : ℝ) + 8) ≤
      (4 * (Fintype.card J : ℝ) + 8) + log (2 + (supEntry N : ℝ)) := by
  have h : 4 * (lengthBudget N : ℝ) + 8 ≤
      (4 * (Fintype.card J : ℝ) + 8) * (2 + (supEntry N : ℝ)) := by
    rw [lengthBudget,Nat.cast_mul]
    linarith [(Nat.cast_nonneg (α := ℝ) (Fintype.card J)), (Nat.cast_nonneg (α := ℝ) (supEntry N))]
  apply (log_le_log (by positivity) h).trans
  rw [log_mul (by positivity) (by positivity)]
  exact add_le_add (le_trans (log_le_sub_one_of_pos (by positivity)) (by linarith)) le_rfl

theorem relationCost_nn (r n u w s : ℕ) (hB : 0 ≤ B) : 0 ≤ relationCost r n u w s B := by
  have := archCost_nn n u
  unfold relationCost
  positivity

include p in
theorem Relations.entries (hB : 0 ≤ B) (hh : 0 ≤ H) :
    Entries Δ (relationCost r n (Fintype.card U) (Fintype.card W) (Fintype.card J) B *
      (1+H+matHeight L+log (2 + (supEntry N : ℝ)))) := by
  have hn := log_nonneg (show (1:ℝ) ≤ 2+(supEntry N : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) (supEntry N)])
  have hl := mat_nonneg L
  have ha := archCost_nn n (Fintype.card U)
  intro j i
  apply ((p.coordinate i j).trans (add_le_add le_rfl (log_length N))).trans
  let t := 1+H+matHeight L+log (2+(supEntry N:ℝ))
  have h1 : 1+H ≤ t := by unfold t; linarith
  have h2 : 1 ≤ t := by linarith
  have h3 : matHeight L ≤ t := by unfold t; linarith
  have h4 : log (2+(supEntry N:ℝ)) ≤ t := by unfold t; linarith
  rw [Fintype.card_prod,Nat.cast_mul,relationCost]
  change _ ≤ _ * t
  linarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (r:ℝ)*B by positivity),
    mul_le_mul_of_nonneg_left h2 ha,
    mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ (Fintype.card W:ℝ)*Fintype.card U by positivity),
    mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 4*(Fintype.card J:ℝ)+8 by positivity)]

include p in
theorem liftrelations_matrix (hB : 0 ≤ B) (hh : 0 ≤ H) :
    matHeight Δ ≤ (Fintype.card W : ℝ) * Fintype.card I *
      relationCost r n (Fintype.card U) (Fintype.card W) (Fintype.card J) B *
      (1+H+matHeight L+log (2+(supEntry N:ℝ))) := by
  rw [mul_assoc ((Fintype.card W : ℝ) * Fintype.card I)]
  exact (p.entries hB hh).joint

end Periods.Heights
