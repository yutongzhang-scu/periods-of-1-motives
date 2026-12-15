import Periods.TorusIdeal

/-! # Elimination for Laurent parametrizations of fixed degree -/
noncomputable section
open MvPolynomial
namespace Periods.Torus
open Elimination
variable {σ ι : Type} (u : σ → R ι)

def constraints : Set (MvPolynomial (σ ⊕ (ι × Bool)) ℂ) :=
  Set.range (eqn u) ∪ Set.range (rename Sum.inr ∘ (rel (ι := ι)))

theorem graph :
    Ideal.comap (rename (R := ℂ) (Sum.inl : σ → σ ⊕ (ι × Bool)))
      (Ideal.span (constraints u)) = Ideal.comap (aeval u) (ideal ι) := by
  let i := rename (R := ℂ) (Sum.inl : σ → σ ⊕ (ι × Bool))
  let j := rename (R := ℂ) (Sum.inr : (ι × Bool) → σ ⊕ (ι × Bool))
  let v := aeval (R := ℂ) (Sum.elim u (X : (ι × Bool) → R ι))
  have vi : v.comp i = aeval u := by ext; simp [i,v]
  have vj : v.comp j = AlgHom.id _ _ := by ext; simp [j,v]
  have sub : Ideal.span (constraints u) ≤ Ideal.comap v (ideal ι) := by
    apply Ideal.span_le.mpr
    rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · rw [SetLike.mem_coe,Ideal.mem_comap,eqn,map_sub]
      change v (X (Sum.inl a)) - (v.comp j) (u a) ∈ ideal ι
      rw [vj]
      simp [v]
    · change (v.comp j) (rel a) ∈ ideal ι
      rw [vj]
      exact Ideal.subset_span (Set.mem_range_self _)
  let Q := Ideal.Quotient.mkₐ ℂ (Ideal.span (constraints u))
  have id : Q.comp i = (Q.comp j).comp (aeval u) := by
    ext a
    simp only [AlgHom.comp_apply,i,j,rename_X,aeval_X]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Or.inl (Set.mem_range_self a)))
  have zero : ideal ι ≤ RingHom.ker (Q.comp j) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,AlgHom.comp_apply]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Or.inr (Set.mem_range_self a))
  ext f
  rw [Ideal.mem_comap,Ideal.mem_comap]
  constructor
  · intro h
    rw [← vi]
    exact sub h
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (Q.comp i) f = 0
    rw [id,AlgHom.comp_apply]
    exact zero h

theorem uniform (h : Uniform) (N d : ℕ) :
    ∃ D, ∀ (σ ι : Type) [Fintype σ] [Fintype ι], Fintype.card σ + Fintype.card ι * 2 ≤ N →
      ∀ u : σ → R ι, (∀ a, (u a).totalDegree ≤ d) →
        byDegree (Ideal.comap (aeval u) (ideal ι)) D := by
  obtain ⟨D,hd⟩ := h N (max 2 d)
  refine ⟨D,?_⟩
  intro σ ι _ _ hn u hu
  rw [← graph]
  apply hd σ (ι × Bool) (by simpa using hn) _
    ((Set.finite_range _).union (Set.finite_range _))
  rintro _ (⟨a,rfl⟩|⟨a,rfl⟩)
  · exact (totalDegree_sub _ _).trans
      (max_le_max (by simp) ((totalDegree_rename_le _ _).trans (hu a)))
  · apply (totalDegree_rename_le _ _).trans
    apply le_trans _ (le_max_left _ _)
    apply (totalDegree_sub _ _).trans
    exact max_le ((totalDegree_mul _ _).trans (by simp)) (by simp)

end Periods.Torus
