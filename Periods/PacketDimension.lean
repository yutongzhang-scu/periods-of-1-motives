import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Asymptotics.Basic

/-!
# Polynomial jet growth versus subgroup dimension

The order argument in the proof of Theorem `transport` compares the number
of jets cut out by one nonzero equation with the dimension of the degree-`d`
coordinate algebra of a positive-dimensional subgroup.  This file proves
the numerical asymptotic at the end of that comparison, uniformly for a
bounded subgroup dimension and for all jet orders at most a fixed multiple
of `d`.

The geometric assertion that supplies the jet-codimension estimate remains
separate.  No algebraic-geometric or arithmetic input is assumed here.
-/

noncomputable section
open Filter

namespace Periods.PacketDimension

/-- A fixed-degree jet bound is negligible compared with the Hilbert function
of a positive-dimensional subgroup.  The estimate is uniform over
`1 ≤ m ≤ N` and over all `j ≤ L*d`.

This is the numerical `O(1/d)` step used after the local equation and jet
filtration in the proof of Theorem `transport` in §2. -/
theorem eventually_jet_bound_le_epsilon_hilbert
    (N L u₀ : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ N →
      ∀ j : ℕ, j ≤ L * d →
        (u₀ * Nat.choose (m + j - 2) (m - 1) : ℝ) ≤
          ε * Nat.choose (d + m) m := by
  let K : ℕ := N + L + 1
  let C : ℝ := (u₀ : ℝ) * (K : ℝ) ^ N * (N.factorial : ℝ)
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hKreal : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have hC : 0 ≤ C := by positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (C / ε)
  filter_upwards [Filter.eventually_ge_atTop D,
      Filter.eventually_ge_atTop 1] with d hdD hd1
  intro m hm₁ hmN j hj
  have hdreal : (D : ℝ) ≤ d := by exact_mod_cast hdD
  have hDlt : C / ε < (D : ℝ) := by exact_mod_cast hD
  have hlinear : C ≤ ε * ((d : ℝ) + 1) := by
    have hlt : C / ε < (d : ℝ) + 1 := by linarith
    have hle : C / ε ≤ (d : ℝ) + 1 := hlt.le
    have hmul := (div_le_iff₀ hε).mp hle
    nlinarith

  have hmexp : m - 1 ≤ N := by omega
  have hpowK : (K : ℝ) ^ (m - 1) ≤ (K : ℝ) ^ N :=
    pow_le_pow_right₀ hKreal hmexp
  have hfact : (m.factorial : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hmN
  have hcoef :
      (u₀ : ℝ) * (K : ℝ) ^ (m - 1) * (m.factorial : ℝ) ≤ C := by
    dsimp [C]
    calc
      _ ≤ (u₀ : ℝ) * (K : ℝ) ^ N * (m.factorial : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowK (by positivity)) (by positivity)
      _ ≤ (u₀ : ℝ) * (K : ℝ) ^ N * (N.factorial : ℝ) := by
        exact mul_le_mul_of_nonneg_left hfact (by positivity)

  have hjtop : m + j - 2 ≤ N + L * d := by omega
  have hjtopReal : (m + j - 2 : ℕ) ≤ N + L * d := hjtop
  have hjtopCast : ((m + j - 2 : ℕ) : ℝ) ≤ (N : ℝ) + (L : ℝ) * d := by
    exact_mod_cast hjtopReal
  have hlarge : (N : ℝ) + (L : ℝ) * d ≤ (K : ℝ) * ((d : ℝ) + 1) := by
    dsimp [K]
    push_cast
    have hNreal : (0 : ℝ) ≤ N := by positivity
    have hLreal : (0 : ℝ) ≤ L := by positivity
    have hdreal0 : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_nonneg hNreal hdreal0, mul_nonneg hLreal hdreal0]
  have hjtopBound : ((m + j - 2 : ℕ) : ℝ) ≤ (K : ℝ) * ((d : ℝ) + 1) :=
    hjtopCast.trans hlarge

  have hchoose :
      (Nat.choose (m + j - 2) (m - 1) : ℝ) ≤
        ((m + j - 2 : ℕ) : ℝ) ^ (m - 1) := by
    exact_mod_cast Nat.choose_le_pow (m + j - 2) (m - 1)
  have hpowTop :
      ((m + j - 2 : ℕ) : ℝ) ^ (m - 1) ≤
        ((K : ℝ) * ((d : ℝ) + 1)) ^ (m - 1) := by
    exact pow_le_pow_left₀ (by positivity) hjtopBound _
  have hnum :
      (u₀ : ℝ) * Nat.choose (m + j - 2) (m - 1) ≤
        (u₀ : ℝ) * (K : ℝ) ^ (m - 1) * ((d : ℝ) + 1) ^ (m - 1) := by
    calc
      _ ≤ (u₀ : ℝ) * ((m + j - 2 : ℕ) : ℝ) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left hchoose (by positivity)
      _ ≤ (u₀ : ℝ) * ((K : ℝ) * ((d : ℝ) + 1)) ^ (m - 1) :=
        mul_le_mul_of_nonneg_left hpowTop (by positivity)
      _ = _ := by rw [mul_pow]; ring

  have hden :
      ((d : ℝ) + 1) ^ m / (m.factorial : ℝ) ≤
        (Nat.choose (d + m) m : ℝ) := by
    have h := Nat.pow_le_choose (α := ℝ) m (d + m)
    have hbase : (d + m + 1 - m : ℕ) = d + 1 := by omega
    simpa [hbase] using h

  have hscaled :
      (u₀ : ℝ) * (K : ℝ) ^ (m - 1) * ((d : ℝ) + 1) ^ (m - 1) *
          (m.factorial : ℝ) ≤ ε * ((d : ℝ) + 1) ^ m := by
    have hmul : C * ((d : ℝ) + 1) ^ (m - 1) ≤
        (ε * ((d : ℝ) + 1)) * ((d : ℝ) + 1) ^ (m - 1) :=
      mul_le_mul_of_nonneg_right hlinear (by positivity)
    have hcoefMul :
        (u₀ : ℝ) * (K : ℝ) ^ (m - 1) * (m.factorial : ℝ) *
            ((d : ℝ) + 1) ^ (m - 1) ≤ C * ((d : ℝ) + 1) ^ (m - 1) := by
      exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    have hmPow : m = (m - 1) + 1 := by omega
    have hbasePow : ((d : ℝ) + 1) ^ m =
        ((d : ℝ) + 1) ^ (m - 1) * ((d : ℝ) + 1) := by
      calc
        ((d : ℝ) + 1) ^ m = ((d : ℝ) + 1) ^ ((m - 1) + 1) :=
          congrArg (fun e : ℕ => ((d : ℝ) + 1) ^ e) hmPow
        _ = _ := by rw [pow_succ]
    calc
      _ = ((u₀ : ℝ) * (K : ℝ) ^ (m - 1) * (m.factorial : ℝ)) *
            ((d : ℝ) + 1) ^ (m - 1) := by ring
      _ ≤ C * ((d : ℝ) + 1) ^ (m - 1) := hcoefMul
      _ ≤ (ε * ((d : ℝ) + 1)) * ((d : ℝ) + 1) ^ (m - 1) := hmul
      _ = ε * ((d : ℝ) + 1) ^ m := by
        calc
          _ = ε * (((d : ℝ) + 1) ^ (m - 1) * ((d : ℝ) + 1)) := by ring
          _ = _ := by rw [← hbasePow]

  have hnumScaled :
      (u₀ : ℝ) * Nat.choose (m + j - 2) (m - 1) *
          (m.factorial : ℝ) ≤ ε * ((d : ℝ) + 1) ^ m :=
    calc
      _ ≤ ((u₀ : ℝ) * (K : ℝ) ^ (m - 1) * ((d : ℝ) + 1) ^ (m - 1)) *
            (m.factorial : ℝ) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ ≤ ε * ((d : ℝ) + 1) ^ m := by
        calc
          _ = (u₀ : ℝ) * (K : ℝ) ^ (m - 1) *
                ((d : ℝ) + 1) ^ (m - 1) * (m.factorial : ℝ) := by ring
          _ ≤ ε * ((d : ℝ) + 1) ^ m := hscaled
  have hnumDiv :
      (u₀ : ℝ) * Nat.choose (m + j - 2) (m - 1) ≤
        ε * (((d : ℝ) + 1) ^ m / (m.factorial : ℝ)) := by
    calc
      _ ≤ (ε * ((d : ℝ) + 1) ^ m) / (m.factorial : ℝ) :=
        (le_div_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).2 hnumScaled
      _ = ε * (((d : ℝ) + 1) ^ m / (m.factorial : ℝ)) := by ring
  calc
    _ ≤ ε * (((d : ℝ) + 1) ^ m / (m.factorial : ℝ)) := hnumDiv
    _ ≤ ε * Nat.choose (d + m) m :=
      mul_le_mul_of_nonneg_left hden hε.le

end Periods.PacketDimension
