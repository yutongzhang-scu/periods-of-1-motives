import Periods.SmallKernel
import Periods.OrbitLattice
import Periods.OrderFlag

/-! # The orbit annihilator and its rational equations

The assertion about the connected dyadic closure is expressed only on
rational polynomials. Density is used for those polynomials, followed by
descent on the complex side. The orbit span theorem is expressed in
monomial coordinates. The output is an integer matrix generating every
bounded degree relation over the complex numbers.
-/
noncomputable section
open Module Matrix MvPolynomial
namespace Periods.Orbit
variable {m : Type} [Fintype m] [DecidableEq m] {d : ℕ}

def supports (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) : Finset ((m × m) →₀ ℕ) :=
  (Finset.range (d+1)).biUnion fun i => (Finset.univ : Finset (m × m)).finsuppAntidiag i

abbrev Exps (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) := ↥(supports m d)

theorem coord_iff (a : (m × m) →₀ ℕ) :
    a ∈ supports m d ↔ (a.sum fun _ e => e) ≤ d := by
  simp [supports,Finset.mem_finsuppAntidiag]
  rw [Finsupp.sum,Finset.sum_subset (Finset.subset_univ a.support) (fun i _ h => Finsupp.notMem_support_iff.mp h)]

variable {F : Type} [Field F]
def poly (d : ℕ) : (Exps m d → F) →ₗ[F] MvPolynomial (m × m) F where
  toFun v := ∑ a : Exps m d, monomial a.val (v a)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

theorem deg (v : Exps m d → F) : (poly d v).totalDegree ≤ d := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_monomial_le _ _).trans ((coord_iff i.val).mp i.property)

theorem coeff_read (v : Exps m d → F) (a : Exps m d) : (poly d v).coeff a.val = v a := by
  change (∑ b : Exps m d, monomial b.val (v b)).coeff a.val = _
  rw [coeff_sum,Finset.sum_eq_single a]
  · simp
  · intro b _ h
    exact (coeff_monomial _ _ _).trans (ite_eq_right (fun e => h (Subtype.ext e)))
  · simp

theorem unique (v w : Exps m d → F) (e : poly d v = poly d w) : v = w := by
  funext a
  rw [← coeff_read v a,e,coeff_read]

theorem reconstruct (f : MvPolynomial (m × m) F) (h : f.totalDegree ≤ d) :
    poly d (fun a : Exps m d => f.coeff a.val) = f := by
  ext j
  by_cases hj : j ∈ supports m d
  · exact coeff_read _ ⟨j,hj⟩
  have z (p : MvPolynomial (m × m) F) (hp : p.totalDegree ≤ d) : p.coeff j = 0 :=
    notMem_support_iff.mp (fun e => hj ((coord_iff j).mpr ((le_totalDegree e).trans hp)))
  exact (z _ (deg _)).trans (z _ h).symm

def values (d : ℕ) (A : Matrix m m F) (a : Exps m d) :=
  a.val.prod fun i k => (A i.1 i.2)^k

theorem eval_poly (A : Matrix m m F) (v : Exps m d → F) :
    eval (fun p => A p.1 p.2) (poly d v) = values d A ⬝ᵥ v := by
  simp [poly,eval_monomial,values,dotProduct,mul_comm]

variable {R S Γ : Type} [Fintype R] [Fintype S]
omit [Fintype R] in
theorem kernel_iff (M : Matrix R S F) (v : Γ → S → F)
    (span : Submodule.span F (Set.range M.row) = Submodule.span F (Set.range v))
    (a : S → F) : a ∈ M.mulVecLin.ker ↔ ∀ g, v g ⬝ᵥ a = 0 := by
  have test {ι : Type} (b : ι → S → F) :
      (∀ i, b i ⬝ᵥ a = 0) ↔ ∀ z ∈ Submodule.span F (Set.range b), z ⬝ᵥ a = 0 := by
    constructor
    · intro h z hz
      induction hz using Submodule.span_induction with
      | mem z hz => obtain ⟨i,rfl⟩ := hz; exact h _
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
      | smul t x _ hx => rw [smul_dotProduct,hx,smul_zero]
    · exact fun h i => h _ (Submodule.subset_span (Set.mem_range_self i))
  rw [test v,← span,← test M.row]
  exact LinearMap.mem_ker.trans funext_iff

open MatrixLocus HodgeWords
variable {ι : Type} (Y : ι → Sq m) (G : Γ → Matrix m m ℚ_[2])

/-- Rational equations seen after the two scalar extensions. -/
def Matching : Prop :=
  ∀ f : MvPolynomial (m × m) ℚ,
    (∀ g, eval₂ (algebraMap ℚ ℚ_[2]) (fun p => G g p.1 p.2) f = 0) ↔
      MvPolynomial.map (algebraMap ℚ ℂ) f ∈ closureIdeal Y

theorem poly_map {k K : Type} [Field k] [Field K] (i : k →+* K) (v : Exps m d → k) :
    MvPolynomial.map i (poly d v) = poly d (fun a => i (v a)) := by
  simp [poly,map_monomial]

omit [Fintype R] in
theorem rational_iff (h : Matching Y G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G))) (v : Exps m d → ℚ) :
    (fun a => algebraMap ℚ ℂ (v a)) ∈ (cast ℂ M).mulVecLin.ker ↔
      poly d (fun a => algebraMap ℚ ℂ (v a)) ∈ closureIdeal Y := by
  have changeField (K : Type) [Field K] [CharZero K] :
      (fun a => algebraMap ℚ K (v a)) ∈ (cast K M).mulVecLin.ker ↔
      v ∈ (cast ℚ M).mulVecLin.ker := by
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,funext_iff,Pi.zero_apply,
      Matrix.mulVec,dotProduct,cast,Matrix.map_apply]
    apply forall_congr'
    intro i
    conv_rhs => rw [← map_eq_zero_iff (algebraMap ℚ K) (algebraMap ℚ K).injective]
    simp [map_sum]
  rw [changeField,← changeField ℚ_[2],kernel_iff _ _ span,← poly_map,← h]
  apply forall_congr'
  intro a
  rw [← eval_map,poly_map,eval_poly]
  rfl

theorem equations (h : Matching Y G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G))) :
    Submodule.map (poly d) (cast ℂ M).mulVecLin.ker = piece Y d := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨?_,(mem_restrictTotalDegree _ _ _).mpr (deg v)⟩
    let b : ℝ := max 1 (∑ i, ∑ j, ‖M i j‖)
    have hb : ∀ i j, ‖M i j‖ ≤ b := by
      intro i j
      apply le_trans _ (le_max_right _ _)
      exact (Finset.single_le_sum (f := fun k => ‖M i k‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun a => ∑ k, ‖M a k‖)
          (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Finset.mem_univ i))
    obtain ⟨u,_,eq⟩ := small_kernel ℂ M (le_max_left _ _ : 1 ≤ b) hb
    rw [← eq] at hv
    change poly d v ∈ (closureIdeal Y).restrictScalars ℂ
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have z := rational_iff Y G h M span (fun j => (u i j : ℚ))
      simp only [map_intCast] at z
      exact z.mp (by rw [← eq]; exact Submodule.subset_span (Set.mem_range_self i))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · rw [← descent]
    apply Submodule.span_le.mpr
    intro f hf
    choose a ha using hf.2
    let v : Exps m d → ℚ := fun j => a j.val
    have e : poly d (fun i => algebraMap ℚ ℂ (v i)) = f := by
      simp only [v,ha]
      exact reconstruct f ((mem_restrictTotalDegree _ _ _).mp hf.1.2)
    exact ⟨_,(rational_iff Y G h M span v).mpr (by rw [e]; exact hf.1.1),e⟩

end Periods.Orbit
