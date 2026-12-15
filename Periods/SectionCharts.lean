import Periods.SignedLifts
import Periods.ArrayProfile

/-! # Local section charts on the addition graph

A normalized polynomial consists of a finite sum of coefficients
times monomials on a unit polydisc. The coefficient pool is common
to all choices of affine patches. The bound for the discrepancy of
a fixed homomorphism can depend on that homomorphism. It disappears
when applying the local defect lemmas. -/
noncomputable section
open Real NumberField
namespace Periods.Heights
variable {F : Type} {I J U W : Type}
    [Fintype J] [Fintype U]
    {N : Matrix J I ℤ} {i : I} {n r : ℕ} {a b : ℝ}
    {v : F → ℝ} {coeff : Fin r → F} {L : Matrix W U F}

def Expansion {V : Type} [NormedAddCommGroup V] (v : F → ℝ) (coeff : Fin r → F)
    (n : ℕ) (x : V) : Prop :=
  ∃ t : Fin n → V, x = ∑ j, t j ∧ ∀ j, t j = 0 ∨ ∃ k, ‖t j‖ ≤ v (coeff k)

namespace Expansion
variable {V : Type} [NormedAddCommGroup V] {x : V}

theorem bound (h : Expansion v coeff n x) (hs : ∀ j, v (coeff j) ≤ exp a) :
    ∃ t : Fin n → V, x = ∑ j, t j ∧ ∀ j, ‖t j‖ ≤ exp a := by
  obtain ⟨t,he,ht⟩ := h
  refine ⟨t,he,?_⟩
  intro j
  rcases ht j with hz|⟨k,hk⟩
  · simpa only [hz,norm_zero] using (exp_pos a).le
  · exact hk.trans (hs k)

theorem arch (h : Expansion v coeff n x) (hs : ∀ j, v (coeff j) ≤ exp a) :
    ‖x‖ ≤ (n:ℝ)*exp a := by
  obtain ⟨t,rfl,ht⟩ := h.bound hs
  simpa only [Fintype.card_fin] using Profile.terms_arch t ht

theorem finite (h : Expansion v coeff n x) (hs : ∀ j, v (coeff j) ≤ exp a)
    (ultra : ∀ y z : V, ‖y+z‖ ≤ max ‖y‖ ‖z‖) : ‖x‖ ≤ exp a := by
  obtain ⟨t,rfl,ht⟩ := h.bound hs
  exact Profile.terms_fin t ultra (exp_pos _).le ht

end Expansion

namespace Lifted
variable (p : Lifted N i)

/-- For a local maximum norm the j-th column contribution to Lx
has norm at most the largest absolute value in that column times
the norm of x. Zero columns and a zero-dimensional target are allowed. -/
structure Patches (p : Lifted N i) (v : F → ℝ) (coeff : Fin r → F) (n : ℕ)
    (L : Matrix W U F) : Prop where
  addA : ∀ x y, Expansion v coeff n (p.cA x y)
  addB : ∀ x y, Expansion v coeff n (p.cB x y)
  u : Expansion v coeff n p.u
  marks : ∀ j, Expansion v coeff n (p.v j)
  linear : ∀ x : p.VA, ∃ t : U → p.VB, p.L x = ∑ j, t j ∧
    ∀ j, t j = 0 ∨ ∃ k, ‖t j‖ ≤ v (L k j) * ‖x‖
  fixedMap : ∃ (k : ℕ) (d : ℝ), ∀ x, ∃ t : Fin k → p.VB,
    p.D x = ∑ j, t j ∧ ∀ j, ‖t j‖ ≤ d

def patchFactor (n u : ℕ) := ((n:ℝ)+1)*((u:ℝ)+1)

theorem factor_ge (n u : ℕ) : 1 ≤ patchFactor n u := by
  change 1 ≤ ((n:ℝ)+1)*((u:ℝ)+1)
  exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)

namespace Patches
variable {p} (h : p.Patches v coeff n L) (hs : ∀ j, v (coeff j) ≤ exp a)
    (hl : ∀ i j, v (L i j) ≤ exp b)

include h in
theorem bounded : ∃ M, ∀ x, ‖p.D x‖ ≤ M := by
  obtain ⟨k,d,e⟩ := h.fixedMap
  refine ⟨(k:ℝ)*d,?_⟩
  intro x
  obtain ⟨t,ht,ha⟩ := e x
  rw [ht]
  simpa only [Fintype.card_fin] using Profile.terms_arch t ha

include h hl in
theorem operator_terms (x : p.VA) :
    ∃ t : U → p.VB, p.L x = ∑ j, t j ∧ ∀ j, ‖t j‖ ≤ exp b * ‖x‖ := by
  obtain ⟨t,he,ht⟩ := h.linear x
  refine ⟨t,he,?_⟩
  intro j
  rcases ht j with hz|⟨k,hk⟩
  · rw [hz,norm_zero]; positivity
  · exact hk.trans (mul_le_mul_of_nonneg_right (hl _ _) (norm_nonneg _))

include h hl hs in
theorem arch (hb : 0 ≤ b) :
    p.Bounds (exp ((a + log (patchFactor n (Fintype.card U))) + b)) := by
  let u : ℝ := Fintype.card U
  let E := exp ((a + log (patchFactor n (Fintype.card U))) + b)
  have fac : E = ((n:ℝ)+1)*(u+1)*exp a*exp b := by
    unfold E
    rw [exp_add,exp_add,exp_log (lt_of_lt_of_le zero_lt_one (factor_ge _ _))]
    change exp a * (((n:ℝ)+1)*(u+1)) * exp b = _
    ring
  have u0 : 0 ≤ u := Nat.cast_nonneg _
  have n0 : (0:ℝ) ≤ n := by positivity
  have bound : u * (exp b * ((n:ℝ)*exp a)) + n*exp a ≤ E := by
    rw [fac]
    have h1 := mul_le_mul_of_nonneg_left (one_le_exp hb) (show 0 ≤ (n:ℝ)*exp a by positivity)
    have h2 : 0 ≤ (u+1)*exp a*exp b := by positivity
    linarith
  have op (x : p.VA) (hx : Expansion v coeff n x) :
      ‖p.L x‖ ≤ u * (exp b * ((n:ℝ)*exp a)) := by
    obtain ⟨t,he,ht⟩ := h.operator_terms hl x
    rw [he]
    exact (Profile.terms_arch t ht).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hx.arch hs) (exp_pos _).le) u0)
  have single : (n:ℝ)*exp a ≤ E :=
    (le_add_of_nonneg_left (by positivity)).trans bound
  refine ⟨h.bounded,?_,fun x y => ((h.addB x y).arch hs).trans single,
    (op _ h.u).trans ((le_add_of_nonneg_right (by positivity)).trans bound),
    fun j => ((h.marks j).arch hs).trans single⟩
  intro x y
  exact (norm_sub_le _ _).trans ((add_le_add (op _ (h.addA x y))
    ((h.addB _ _).arch hs)).trans bound)

include h hl hs in
theorem finite (hb : 0 ≤ b)
    (ua : ∀ x y : p.VA, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (ub : ∀ x y : p.VB, ‖x+y‖ ≤ max ‖x‖ ‖y‖) :
    p.Bounds (exp (a+b)) := by
  have op (x : p.VA) (hx : Expansion v coeff n x) : ‖p.L x‖ ≤ exp (a+b) := by
    obtain ⟨t,he,ht⟩ := h.operator_terms hl x
    rw [he,exp_add,mul_comm]
    exact (Profile.terms_fin t ub (by positivity) ht).trans
      (mul_le_mul_of_nonneg_left (hx.finite hs ua) (exp_pos _).le)
  have single := exp_le_exp.mpr (le_add_of_nonneg_right (a := a) hb)
  refine ⟨h.bounded,?_,fun x y => ((h.addB x y).finite hs ub).trans single,
    op _ h.u,fun j => ((h.marks j).finite hs ub).trans single⟩
  intro x y
  rw [sub_eq_add_neg]
  apply (ub _ _).trans
  rw [norm_neg]
  exact max_le (op _ (h.addA x y)) (((h.addB _ _).finite hs ub).trans single)

end Patches
end Lifted
end Periods.Heights
