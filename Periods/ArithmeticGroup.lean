import Periods.GeneralTransport

/-! # Small equations of the varying rational group

The first assertion of the transport theorem requires the rational
form of the component group and the arithmetic orbit. There is no
assumption here that this group is a Hodge group. -/
noncomputable section
open Module Matrix MvPolynomial Filter
namespace Periods.Orbit.Rational
open MatrixLocus HodgeWords Transport
variable {m Γ R : Type} [Fintype m] [DecidableEq m] [Fintype R]
    {d : ℕ} {b : ℝ} {I : Ideal (Pol m)} {G : Γ → Matrix m m ℚ_[2]}

def Defined (I : Ideal (Pol m)) : Prop :=
  ∀ f ∈ I, ∀ e : Aut, changeCoeffs e f ∈ I

def Dense (I : Ideal (Pol m)) (G : Γ → Matrix m m ℚ_[2]) : Prop :=
  ∀ f : MvPolynomial (m × m) ℚ,
    (∀ g, eval₂ (algebraMap ℚ ℚ_[2]) (fun p => G g p.1 p.2) f = 0) ↔
      MvPolynomial.map (algebraMap ℚ ℂ) f ∈ I

theorem change_tangent (h : Defined I) {V : Sq m} (hv : V ∈ tangent I) (e : Aut) : changeEntries e V ∈ tangent I := by
  intro f hf
  have g := h _ hf e.symm
  have eq : changeCoeffs e (changeCoeffs e.symm f) = f := by
    ext i
    simp [changeCoeffs,coeff_map]
  have t := change_eval (1 : Sq m) e (field V (changeCoeffs e.symm f))
  have one : (1 : Sq m).map e = 1 := map_one e.toRingEquiv.toRingHom.mapMatrix
  rwa [change_field,eq,one,hv _ g,map_zero] at t

theorem rational_lie (h : Defined I) :
    Transport.complexify (rationalPart (tangent I)) = tangent I :=
  matrix_descent _ (fun _ hv e => change_tangent h hv e)

def piece (I : Ideal (Pol m)) (d : ℕ) : Submodule ℂ (Pol m) :=
  (I).restrictScalars ℂ ⊓ restrictTotalDegree _ ℂ d

def rationalPiece (I : Ideal (Pol m)) (d : ℕ) : Set (Pol m) :=
  {f | f ∈ piece I d ∧ ∀ j, ∃ a : ℚ, algebraMap ℚ ℂ a = f.coeff j}

omit [Fintype m] [DecidableEq m] in
theorem descent (h : Defined I) (d : ℕ) :
    Submodule.span ℂ (rationalPiece I d) = piece I d := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ h => h.1
  intro f hf
  apply descend (piece I d) _ (lcoeff ℂ) _ _ f.support f hf
  · exact fun j hj => notMem_support_iff.mp hj
  · intro g hg e
    refine ⟨changeCoeffs e g,⟨h _ hg.1 e,?_⟩,fun j => coeff_map e.toRingEquiv.toRingHom g j⟩
    apply (mem_restrictTotalDegree _ _ _).mpr
    exact (totalDegree_le_of_support_subset (support_map_subset _ _)).trans
      ((mem_restrictTotalDegree _ _ _).mp hg.2)
  · exact fun g hg h => Submodule.subset_span ⟨hg,h⟩


omit [Fintype R] in
theorem rational_iff (h : Dense I G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G))) (v : Exps m d → ℚ) :
    (fun a => algebraMap ℚ ℂ (v a)) ∈ (cast ℂ M).mulVecLin.ker ↔
      poly d (fun a => algebraMap ℚ ℂ (v a)) ∈ I := by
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

theorem equations (defn : Defined I) (h : Dense I G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G))) :
    Submodule.map (poly d) (cast ℂ M).mulVecLin.ker = piece I d := by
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
    change poly d v ∈ (I).restrictScalars ℂ
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      have z := rational_iff h M span (fun j => (u i j : ℚ))
      simp only [map_intCast] at z
      exact z.mp (by rw [← eq]; exact Submodule.subset_span (Set.mem_range_self i))
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  · rw [← descent defn d]
    apply Submodule.span_le.mpr
    intro f hf
    choose a ha using hf.2
    let v : Exps m d → ℚ := fun j => a j.val
    have e : poly d (fun i => algebraMap ℚ ℂ (v i)) = f := by
      simp only [v,ha]
      exact reconstruct f ((mem_restrictTotalDegree _ _ _).mp hf.1.2)
    exact ⟨_,(rational_iff h M span v).mpr (by rw [e]; exact hf.1.1),e⟩


theorem equation_basis (defn : Defined I) (h : Dense I G) (M : Matrix R (Exps m d) ℤ)
    (span : Submodule.span ℚ_[2] (Set.range (cast ℚ_[2] M).row) =
      Submodule.span ℚ_[2] (Set.range (values d ∘ G)))
    (one : 1 ≤ b) (bound : ∀ i j, ‖M i j‖ ≤ b) :
    ∃ (n : ℕ) (v : Fin n → Exps m d → ℤ),
      (∀ i a, ‖v i a‖ ≤ cost (Fintype.card (Exps m d)) b) ∧
      LinearIndependent ℂ (fun i => integralPoly (v i)) ∧
      Submodule.span ℂ (Set.range (fun i => integralPoly (v i))) = piece I d := by
  obtain ⟨v,hv,li,he⟩ := small_basis ℂ M one bound
  refine ⟨_,v,hv,li.map' (poly d) (LinearMap.ker_eq_bot.mpr (fun _ _ => unique _ _)),?_⟩
  have hh := congrArg (Submodule.map (poly d)) he
  rw [Submodule.map_span,← Set.range_comp,equations defn h M span] at hh
  exact hh


def SmallBasis (I : Ideal (Pol m)) (d : ℕ) (b : ℝ) : Prop :=
  ∃ (n : ℕ) (v : Fin n → Exps m d → ℤ),
    (∀ i a, ‖v i a‖ ≤ b) ∧ LinearIndependent ℂ (fun i => integralPoly (v i)) ∧
    Submodule.span ℂ (Set.range (fun i => integralPoly (v i))) = piece I d

/-- Uniformity in the scale, for each fixed degree. -/
theorem transport_bases {K bits : ℕ → ℝ} (grow : Tendsto K atTop atTop)
    (ideals : ℕ → Ideal (Pol m)) (rat : ∀ i, Defined (ideals i))
    {Γ : ℕ → Type} (action : ∀ i, Γ i → Matrix m m ℚ_[2])
    (dense : ∀ i, Dense (ideals i) (action i))
    (one : ∀ i, 1 ≤ bits i) (small : Sheet.Subpower K bits)
    (orbit : ∀ᶠ i in atTop, Nonempty (Packet.OrbitRows (action i) d (bits i))) :
    ∃ u, Sheet.Subpower K u ∧ ∀ᶠ i in atTop, SmallBasis (ideals i) d (u i) := by
  refine ⟨_,Orbit.subpower grow (Fintype.card (Exps m d)) one small,?_⟩
  filter_upwards [orbit] with i hi
  obtain ⟨r⟩ := hi
  exact equation_basis (rat i) (dense i) r.M r.span (one i) r.small

end Periods.Orbit.Rational
