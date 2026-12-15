import Periods.LastBlock
import Periods.PacketExactness

/-!
# The Hodge solution and packet exactness

This module connects the linear-system conclusion of Lemma 5.2 with the
finite-annihilator exactness argument used at the end of the packet proof.
The arithmetic estimates that produce the polynomial gap and the
super-exponential upper bound remain separate inputs.
-/

noncomputable section
open Filter Module

namespace Periods.LastBlock

variable {V ι : Type} [AddCommGroup V] [Module ℂ V] [Fintype ι]

/-- If a sequence of Hodge-system solutions has the polynomial gap and
super-exponential smallness on a basis of the annihilator of `J`, then the
recovered lattice-to-torus blocks eventually lie in `J`.

The premise `solves` is the linear system in Lemma 5.2, with the Hodge step
written in the coordinates `ker (Z - a n)`. The result combines that lemma
with the exactness principle proved in `PacketExactness.lean`.
-/
theorem eventually_recovered_block_mem
    (s : Setup V) (b : Basis ι ℂ s.J.dualAnnihilator)
    (a x : ℕ → End ℂ V) (γ : ℝ) (hγ : γ < 1)
    (ha : ∀ n, a n ∈ s.d)
    (solves : ∀ n, s.Solves (LinearMap.ker (s.Z - a n)) (x n))
    (hgap : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i : Module.Dual ℂ (End ℂ V)) (x n) = 0 ∨
        Real.exp (-((n : ℝ) ^ γ)) ≤
          ‖(b i : Module.Dual ℂ (End ℂ V)) (x n)‖)
    (hsmall : ∀ i, ∀ᶠ n : ℕ in atTop,
      ‖(b i : Module.Dual ℂ (End ℂ V)) (x n)‖ < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, a n ∈ s.J := by
  apply PacketExactness.eventually_mem_of_packet_exactness
    s.J b x a γ hγ
  · intro n
    exact (s.last_block (ha n) (F := LinearMap.ker (s.Z - a n)) rfl).2
      (x n) (solves n)
  · exact hgap
  · exact hsmall

/-- Packet exactness after clearing the Cramer-rule denominator.  In the
paper, each annihilator coordinate of the solution of the Hodge system is a
quotient of low-bit-size polynomials.  The polynomial-gap input applies to
the numerator, while its denominator has subexponential size.  This theorem
performs that clearing step explicitly and then invokes the Hodge uniqueness
lemma. -/
theorem eventually_recovered_block_mem_of_cleared_gap
    (s : Setup V) (b : Basis ι ℂ s.J.dualAnnihilator)
    (a x : ℕ → End ℂ V) (γ β : ℝ) (hγ : γ < 1) (hβ : β < 1)
    (ha : ∀ n, a n ∈ s.d)
    (solves : ∀ n, s.Solves (LinearMap.ker (s.Z - a n)) (x n))
    (numerator denominator : ι → ℕ → ℂ)
    (hgap : ∀ i, ∀ᶠ n : ℕ in atTop,
      numerator i n = 0 ∨
        Real.exp (-((n : ℝ) ^ γ)) ≤ ‖numerator i n‖)
    (hdenom : ∀ i, ∀ᶠ n : ℕ in atTop,
      ‖denominator i n‖ ≤ Real.exp ((n : ℝ) ^ β))
    (hne : ∀ i, ∀ᶠ n : ℕ in atTop, denominator i n ≠ 0)
    (hrepresentation : ∀ i n,
      numerator i n = denominator i n *
        ((b i : Module.Dual ℂ (End ℂ V)) (x n)))
    (hsmall : ∀ i, ∀ᶠ n : ℕ in atTop,
      ‖(b i : Module.Dual ℂ (End ℂ V)) (x n)‖ <
        Real.exp (-2 * (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, a n ∈ s.J := by
  have hxzero : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i : Module.Dual ℂ (End ℂ V)) (x n) = 0 := by
    intro i
    exact PacketExactness.eventually_zero_of_scaled_exp_gap_norm
      (numerator i) (denominator i)
      (fun n => (b i : Module.Dual ℂ (End ℂ V)) (x n))
      γ β hγ hβ (hgap i) (hdenom i) (hne i)
      (Filter.Eventually.of_forall (hrepresentation i)) (hsmall i)
  have hgap' : ∀ i, ∀ᶠ n : ℕ in atTop,
      (b i : Module.Dual ℂ (End ℂ V)) (x n) = 0 ∨
        Real.exp (-((n : ℝ) ^ γ)) ≤
          ‖(b i : Module.Dual ℂ (End ℂ V)) (x n)‖ := by
    intro i
    filter_upwards [hxzero i] with n hn
    exact Or.inl hn
  have hsmall' : ∀ i, ∀ᶠ n : ℕ in atTop,
      ‖(b i : Module.Dual ℂ (End ℂ V)) (x n)‖ < Real.exp (-(n : ℝ)) := by
    intro i
    filter_upwards [hxzero i] with n hn
    rw [hn, norm_zero]
    exact Real.exp_pos _
  exact eventually_recovered_block_mem s b a x γ hγ ha solves hgap' hsmall'

/-- Finite-dimensional endomorphism spaces have a canonical finite basis of
the annihilator, so the user of the packet criterion need not supply one. -/
theorem eventually_recovered_block_mem_finiteDimensional
    (s : Setup V) [FiniteDimensional ℂ V]
    (a x : ℕ → End ℂ V) (γ : ℝ) (hγ : γ < 1)
    (ha : ∀ n, a n ∈ s.d)
    (solves : ∀ n, s.Solves (LinearMap.ker (s.Z - a n)) (x n))
    (hgap : ∀ i : Fin (finrank ℂ s.J.dualAnnihilator),
      ∀ᶠ n : ℕ in atTop,
        ((Module.finBasis ℂ s.J.dualAnnihilator i : s.J.dualAnnihilator) :
            Module.Dual ℂ (End ℂ V)) (x n) = 0 ∨
          Real.exp (-((n : ℝ) ^ γ)) ≤
            ‖((Module.finBasis ℂ s.J.dualAnnihilator i : s.J.dualAnnihilator) :
              Module.Dual ℂ (End ℂ V)) (x n)‖)
    (hsmall : ∀ i : Fin (finrank ℂ s.J.dualAnnihilator),
      ∀ᶠ n : ℕ in atTop,
        ‖((Module.finBasis ℂ s.J.dualAnnihilator i : s.J.dualAnnihilator) :
          Module.Dual ℂ (End ℂ V)) (x n)‖ < Real.exp (-(n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, a n ∈ s.J := by
  exact eventually_recovered_block_mem s
    (Module.finBasis ℂ s.J.dualAnnihilator) a x γ hγ ha solves hgap hsmall

end Periods.LastBlock
