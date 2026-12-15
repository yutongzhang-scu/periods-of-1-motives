import Periods.GraphOrder

/-! # Multipliers and the vanishing flag

A scalar jet of a multiplier is an arbitrary vector of coefficients on
monomials of degree < j. Each coefficient can be chosen independently for
each defining equation of J. We show that the image of the generated
ideal consists of corrections of exactly this form.
-/
noncomputable section
open Module MvPowerSeries
namespace Periods.Transport.Jets
variable {m j : ℕ}

theorem read_zero {f : Series m} (h : (j : ℕ∞) ≤ f.order) : read m j f = 0 := by
  funext a
  exact coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast mem.mp a.property) h)

theorem read_mul {f g : Series m} (h : read m j f = read m j g) (p : Series m) :
    read m j (f*p) = read m j (g*p) := by
  apply sub_eq_zero.mp
  rw [← map_sub, ← sub_mul]
  have eq : read m j (f-g) = 0 := by rw [map_sub, h, sub_self]
  apply read_zero
  rw [order_mul]
  exact (order_ge _ eq).trans le_self_add

variable {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type}

/-- Space of allowed corrections. On a single generating equation we
allow the full monomial coefficient vector, with no restriction on its size. -/
def allowed (j : ℕ) (w : R →ₐ[ℂ] Series m) (gen : ι → R) : Submodule ℂ (Jet m j) :=
  Submodule.span ℂ {v | ∃ (i : ι) (a : Jet m j), read m j (extend m j a * w (gen i)) = v}

theorem multiples (w : R →ₐ[ℂ] Series m) (gen : ι → R) {b : R}
    (hb : b ∈ Ideal.span (Set.range gen)) :
    read m j (w b) ∈ allowed j w gen := by
  suffices ∀ c : R, read m j (w (c*b)) ∈ allowed j w gen by
    simpa using this 1
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨i,rfl⟩ := hb
    intro c
    rw [map_mul]
    apply Submodule.subset_span
    exact ⟨i,read m j (w c),read_mul (read_extend _) _⟩
  | zero =>
    intro c
    simp
  | add a b _ _ ha hb =>
    intro c
    rw [mul_add, map_add, map_add]
    exact Submodule.add_mem _ (ha c) (hb c)
  | smul a b _ ih =>
    intro c
    rw [smul_eq_mul, ← mul_assoc]
    exact ih _

variable {Q : Type} [AddCommGroup Q] [Module ℂ Q]

def vanishing (j : ℕ) (w : R →ₐ[ℂ] Series m) (gen : ι → R)
    (representative : Q →ₗ[ℂ] R) : Submodule ℂ Q :=
  (allowed j w gen).comap ((read m j).comp (w.toLinearMap.comp representative))

/-- In particular the test can be carried out with the negative of
every correction, as in the equation in the source. -/
theorem mem_vanishing {w : R →ₐ[ℂ] Series m} {gen : ι → R}
    {representative : Q →ₗ[ℂ] R} {a : Q} :
    a ∈ vanishing j w gen representative ↔
      ∃ v ∈ allowed j w gen, read m j (w (representative a)) + v = 0 := by
  change read m j (w (representative a)) ∈ allowed j w gen ↔ _
  constructor
  · intro h
    exact ⟨_,(allowed j w gen).neg_mem h,add_neg_cancel _⟩
  · rintro ⟨v,hv,eq⟩
    rw [eq_neg_of_add_eq_zero_left eq]
    exact Submodule.neg_mem _ hv

end Periods.Transport.Jets
