import Periods.PacketDimension
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Uniform order and the mean-order contradiction of §2 -/
noncomputable section
open Filter Module
namespace Periods.Transport

/-- Coefficients of orders at most u generate an increasing chain of ideals.
The specialization may vary, including its target field and all Lie basis entries. -/
theorem uniform_order {R : Type*} [CommRing R] [IsNoetherianRing R]
    (c : ℕ → Set R) :
    ∃ u : ℕ, ∀ I : Ideal R, (∃ j, ¬ c j ⊆ I) → ∃ j ≤ u, ¬ c j ⊆ I := by
  let A : ℕ →o Submodule R R :=
    ⟨fun n => Submodule.span R (⋃ j ≤ n, c j), by
      intro n m h
      exact Submodule.span_mono (Set.iUnion₂_mono' fun j hj =>
        ⟨j, le_trans hj h, le_rfl⟩)⟩
  obtain ⟨u, hu⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance A
  refine ⟨u, ?_⟩
  rintro I ⟨j, hj⟩
  by_contra! h
  apply hj
  have H : A u ≤ I := by
    apply Submodule.span_le.mpr
    exact Set.iUnion₂_subset h
  rw [hu (max u j) (le_max_left _ _)] at H
  intro a ha
  exact H (Submodule.subset_span (Set.mem_iUnion₂.mpr ⟨j, le_max_right u j, ha⟩))

/-- The missing jets lie in at most u homogeneous layers, including j ≤ u. -/
theorem layers (m j u : ℕ) (hm : 1 ≤ m) :
    (m+j-1).choose m ≤ (m+(j-u)-1).choose m + u * (m+j-2).choose (m-1) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul]
    by_cases h : u < j
    · have e : m + (j-u) - 1 = (m + (j-(u+1)) - 1) + 1 := by omega
      rw [e] at ih
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
      rw [Nat.choose_succ_succ] at ih
      have hh := Nat.choose_le_choose k
        (show k.succ + (j-(u+1)) - 1 ≤ k.succ+j-2 by omega)
      simp only [Nat.succ_sub_one]
      simp only [Nat.succ_sub_one] at ih
      omega
    · have he : j-(u+1) = j-u := by omega
      rw [he]
      omega

/-- Restricting to a target of bounded dimension gives a codimension bound
whenever the kernel consists of classes in the flag. -/
theorem codim_of_kernel {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]
    (f : V →ₗ[k] W) (F : Submodule k V) (h : f.ker ≤ F) :
    finrank k V ≤ finrank k F + finrank k W := by
  rw [← f.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add (Submodule.finrank_mono h) (Submodule.finrank_le _)

/-- For all sufficiently large fixed d, a point with mean order below Ld/2
must satisfy the germ inclusion. The dimension m and q may change at each point. -/
theorem mean_forces_germ (N L u : ℕ) (hN : 0 < N) :
    ∀ᶠ d : ℕ in atTop, ∀ m q : ℕ, m ≤ N → (d+m).choose m ≤ q →
    ∀ (flag : ℕ → ℕ) (G : Prop),
    (¬ G → 1 ≤ m ∧ ∀ j, 1 ≤ j → j ≤ L*d →
      q + (m+(j-u)-1).choose m ≤ flag j + (m+j-1).choose m) →
    2 * (∑ i ∈ Finset.range (L*d), flag (i+1)) < L*d*q → G := by
  filter_upwards [PacketDimension.eventually_jet_bound_le_epsilon_hilbert N L u hN
    (1/2) (by norm_num)] with d hd
  intro m q hm hq flag G bad low
  by_contra hn
  obtain ⟨hm₁, hb⟩ := bad hn
  have step (i : ℕ) (hi : i ∈ Finset.range (L*d)) : q ≤ 2 * flag (i+1) := by
    have hj := Finset.mem_range.mp hi
    have a := layers m (i+1) u hm₁
    have b := hb (i+1) (by omega) hj
    have c := hd m hm₁ hm (i+1) hj
    have t : 2 * (u * (m+(i+1)-2).choose (m-1)) ≤ (d+m).choose m := by
      have t' : (2 : ℝ) * (u * ((m+(i+1)-2).choose (m-1) : ℝ)) ≤
          ((d+m).choose m : ℝ) := by linarith
      exact_mod_cast t'
    omega
  have h := Finset.sum_le_sum step
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum] at h
  exact (not_lt_of_ge h) low

end Periods.Transport

