import Periods.PaperMain
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Analytic continuation from rational comparisons on the generic fibers

The Betti matrix is allowed to depend on the fiber. A countable set
of choices suffices. Baire and the identity theorem give one choice on
the whole connected branch. At the base point injectivity of the left
matrix identifies the choice. -/
noncomputable section
open Filter Topology Matrix
namespace Periods.Realization.Branch
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {U : Set B} {x : B} {J I σ : Type}

/-- Fiber conditions away from a countable family of proper analytic loci. -/
def Outside (U : Set B) (bad : σ → B → ℂ) (z : B) :=
  z ∈ U ∧ ∀ i, bad i z ≠ 0

theorem common_choice [BaireSpace B] [Countable J] [Countable σ]
    (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (bad : σ → B → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (bad i) U)
    (good : ∀ i, bad i x ≠ 0)
    (f : J → I → B → ℂ) (hf : ∀ j i, AnalyticOnNhd ℂ (f j i) U)
    (cover : ∀ z, Outside U bad z → ∃ j, ∀ i, f j i z = 0) :
    ∃ j, ∀ i, ∀ z ∈ U, f j i z = 0 := by
  classical
  let : BaireSpace U := ho.baireSpace
  let : Nonempty U := ⟨⟨x,hx⟩⟩
  let Z : σ ⊕ J → Set U :=
    Sum.elim (fun i => {z : U | bad i z.val = 0})
      (fun j => {z : U | ∀ i, f j i z.val = 0})
  have closed (s : σ ⊕ J) : IsClosed (Z s) := by
    cases s with
    | inl i =>
      exact isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (ha i).continuousOn)
        continuous_const
    | inr j =>
      change IsClosed {z : U | ∀ i, f j i z.val = 0}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (continuousOn_iff_continuous_domRestrict.mp (hf j i).continuousOn) continuous_const
  have allz : ⋃ s, Z s = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    by_cases h : ∀ i, bad i z.val ≠ 0
    · obtain ⟨j,hj⟩ := cover _ ⟨z.property,h⟩
      exact Set.mem_iUnion.mpr ⟨Sum.inr j,hj⟩
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Set.mem_iUnion.mpr ⟨Sum.inl i,hi⟩
  obtain ⟨s,z,hz⟩ := nonempty_interior_of_iUnion_of_closed closed allz
  have nb : ∀ᶠ a in 𝓝 z.val, ∃ p : U, p ∈ Z s ∧ p.val = a := by
    have h := ho.isOpenMap_subtype_val (interior (Z s)) isOpen_interior
    filter_upwards [h.mem_nhds (show z.val ∈ Subtype.val '' interior (Z s) from ⟨z,hz,rfl⟩)]
      with a ha'
    obtain ⟨p,hp,rfl⟩ := ha'
    exact ⟨p,interior_subset hp,rfl⟩
  cases s with
  | inl i =>
    have t : bad i =ᶠ[𝓝 z.val] fun _ => 0 := by
      filter_upwards [nb] with _ hw
      obtain ⟨p,hp,rfl⟩ := hw
      exact hp
    exact (good i ((ha i).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hc z.property t hx)).elim
  | inr j =>
    refine ⟨j,fun i => ?_⟩
    have t : f j i =ᶠ[𝓝 z.val] fun _ => 0 := by
      filter_upwards [nb] with _ hw
      obtain ⟨p,hp,rfl⟩ := hw
      exact hp i
    exact fun _ h => (hf j i).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hc z.property t h

variable {m n r : Type}

def Hol (U : Set B) (A : B → Matrix m n ℂ) : Prop :=
  ∀ i j, AnalyticOnNhd ℂ (fun z => A z i j) U

theorem Hol.const (U : Set B) (A : Matrix m n ℂ) :
    Hol U (fun _ => A) := fun _ _ => analyticOnNhd_const

theorem Hol.mul [Fintype n] {A : B → Matrix m n ℂ} {C : B → Matrix n r ℂ}
    (ha : Hol U A) (hc : Hol U C) : Hol U (fun z => A z * C z) := by
  classical
  intro i j
  simp only [Matrix.mul_apply]
  suffices ∀ s : Finset n, AnalyticOnNhd ℂ (fun z => ∑ k ∈ s, A z i k * C z k j) U
    from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticOnNhd_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((ha i k).mul (hc k j)).add ih

theorem rational_continuation [BaireSpace B] [Countable σ]
    [Fintype m] [DecidableEq m] [Fintype n]
    (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (bad : σ → B → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (bad i) U)
    (good : ∀ i, bad i x ≠ 0)
    {A : B → Sq m} {L : B → Matrix m n ℂ}
    (a : Hol U A) (l : Hol U L) (b : Matrix m n ℚ)
    (unit : IsUnit (A x).det) (base : A x * betti b = L x)
    (fiber : ∀ z, Outside U bad z → ∃ c : Matrix m n ℚ, A z * betti c = L z) :
    ∀ z ∈ U, A z * betti b = L z := by
  classical
  let : Countable (Matrix m n ℚ) := inferInstanceAs (Countable (m → n → ℚ))
  let f := fun (c : Matrix m n ℚ) (i : m × n) (z : B) =>
    (A z * betti c) i.1 i.2 - L z i.1 i.2
  have h (c : Matrix m n ℚ) (i : m × n) : AnalyticOnNhd ℂ (f c i) U :=
    (a.mul (Hol.const U (betti c)) i.1 i.2).sub (l _ _)
  obtain ⟨c,he⟩ := common_choice ho hc hx bad ha good f h (by
    intro z hz
    obtain ⟨c,he⟩ := fiber z hz
    exact ⟨c,fun i => by simp [f,he]⟩)
  have eq (z : B) (hz : z ∈ U) : A z * betti c = L z :=
    Matrix.ext fun i j => sub_eq_zero.mp (he (i,j) z hz)
  have hb := congrArg (fun M : Matrix m n ℂ => (A x)⁻¹ * M) ((eq x hx).trans base.symm)
  simp only [Matrix.nonsing_inv_mul_cancel_left _ _ unit] at hb
  exact fun z hz => by rw [← hb,eq z hz]

end Periods.Realization.Branch
