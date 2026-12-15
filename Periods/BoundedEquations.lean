import Periods.RationalEquations
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Bounded defining equations for the two-index Hodge closure

The sole external theorem parameter in this file is a uniform
elimination theorem for arbitrary polynomial ideals (Dubé's bound for a
lexicographic Gröbner basis and the elimination theorem). The graph
ideal, its contraction, size bounds and descent over ℚ are proved here.
-/
noncomputable section
namespace Periods.Elimination
open MvPolynomial

def byDegree {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) (d : ℕ) : Prop :=
  I = Ideal.span {p | p ∈ I ∧ p.totalDegree ≤ d}

/-- External commutative algebra result, independent of matrices, Lie
algebras, cocharacters or periods. See EXTERNAL_RESULTS.md. -/
def Uniform : Prop :=
  ∀ N d : ℕ, ∃ D : ℕ, ∀ (σ τ : Type) [Fintype σ] [Fintype τ],
    Fintype.card σ + Fintype.card τ ≤ N →
    ∀ S : Set (MvPolynomial (σ ⊕ τ) ℂ), S.Finite →
      (∀ f ∈ S, f.totalDegree ≤ d) →
      byDegree (Ideal.comap (rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)) (Ideal.span S)) D

variable {σ τ : Type} (u : σ → MvPolynomial τ ℂ)

def eqn (i : σ) : MvPolynomial (σ ⊕ τ) ℂ := X (Sum.inl i) - rename Sum.inr (u i)
def graph := Ideal.span (Set.range (eqn u))

theorem graph_kernel :
    Ideal.comap (rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)) (graph u) = RingHom.ker (aeval u) := by
  let i := rename (R := ℂ) (Sum.inl : σ → σ ⊕ τ)
  let j := rename (R := ℂ) (Sum.inr : τ → σ ⊕ τ)
  let v := aeval (R := ℂ) (Sum.elim u (X : τ → MvPolynomial τ ℂ))
  have vi : v.comp i = aeval u := by ext; simp [i,v]
  have vj : v.comp j = AlgHom.id _ _ := by ext; simp [j,v]
  have sub : graph u ≤ RingHom.ker v := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker,eqn,map_sub]
    change v (X (Sum.inl a)) - (v.comp j) (u a) = 0
    rw [vj]
    simp [v]
  let q := Ideal.Quotient.mkₐ ℂ (graph u)
  have id : q.comp i = (q.comp j).comp (aeval u) := by
    ext a
    simp only [AlgHom.comp_apply,i,j,rename_X,aeval_X]
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self a))
  ext f
  rw [Ideal.mem_comap,RingHom.mem_ker]
  constructor
  · intro h
    rw [← vi]
    exact sub h
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (q.comp i) f = 0
    rw [id,AlgHom.comp_apply,h,map_zero]

theorem polynomial_bound (h : Uniform) (N d : ℕ) :
    ∃ D, ∀ (σ τ : Type) [Fintype σ] [Fintype τ],
      Fintype.card σ + Fintype.card τ ≤ N →
      ∀ u : σ → MvPolynomial τ ℂ, (∀ a, (u a).totalDegree ≤ d) →
        byDegree (RingHom.ker (aeval u)) D := by
  obtain ⟨D,hd⟩ := h N (max 1 d)
  refine ⟨D,?_⟩
  intro σ τ _ _ hn u hu
  rw [← graph_kernel]
  apply hd σ τ hn _ (Set.finite_range _)
  rintro _ ⟨a,rfl⟩
  exact (totalDegree_sub _ _).trans
    (max_le_max (by simp) ((totalDegree_rename_le _ _).trans (hu a)))

end Periods.Elimination

namespace Periods.HodgeWords
open MatrixLocus MvPolynomial Elimination
variable {m ι : Type} [Fintype m] [DecidableEq m]

theorem rational_generators (Y : ι → Sq m) (D : ℕ) (h : byDegree (closureIdeal Y) D) :
    closureIdeal Y = Ideal.span (rationalPiece Y D) := by
  apply le_antisymm
  · calc
      closureIdeal Y = Ideal.span {f | f ∈ closureIdeal Y ∧ f.totalDegree ≤ D} := h
      _ ≤ _ := by
        apply Ideal.span_le.mpr
        intro f hf
        have e : f ∈ piece Y D := ⟨hf.1,(mem_restrictTotalDegree _ _ _).mpr hf.2⟩
        rw [← descent] at e
        exact (show Submodule.span ℂ (rationalPiece Y D) ≤
          (Ideal.span (rationalPiece Y D)).restrictScalars ℂ from
          Submodule.span_le.mpr (fun _ hk => Ideal.subset_span hk)) e
  · exact Ideal.span_le.mpr fun _ hf => hf.1.1

/-- Uniform over all Hodge markings and even infinite generating families.
The ideal is that of the affine closure. Restriction to GL simply localizes it. -/
theorem bounded (h : Uniform) (m : Type) [Fintype m] [DecidableEq m] :
    ∃ D : ℕ, ∀ (ι : Type) (Y : ι → Sq m), ∃ S : Finset (Pol m),
      closureIdeal Y = Ideal.span (↑S : Set (Pol m)) ∧
      ∀ f ∈ S, f.totalDegree ≤ D ∧ ∀ j, ∃ q : ℚ, algebraMap ℚ ℂ q = f.coeff j := by
  let n := Fintype.card m ^ 2
  obtain ⟨D,hd⟩ := polynomial_bound h (n+n) n
  refine ⟨D,fun ι Y => ?_⟩
  obtain ⟨w,hw,eq,hdeg⟩ := parametrization Y
  have bound : byDegree (closureIdeal Y) D := by
    rw [eq]
    exact hd (m × m) (Fin w.length) (by simpa [n,sq] using hw)
      (fun a => param (conjugates Y) w a.1 a.2) (fun a => hdeg _ _)
  obtain ⟨S,hs,he⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := Pol m)
    (rationalPiece Y D)).mp (IsNoetherian.noetherian _)
  exact ⟨S,(rational_generators Y D bound).trans he,fun f hf =>
    ⟨(mem_restrictTotalDegree _ _ _).mp (hs hf).1.2,(hs hf).2⟩⟩

end Periods.HodgeWords
