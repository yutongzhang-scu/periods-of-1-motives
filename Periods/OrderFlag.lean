import Periods.LocalIntersection
import Periods.PolynomialSpace
import Periods.GradedPolynomials

/-! # The quotient filtration in §2

The quotient is defined as an image. A linear splitting chooses
representatives. The flag is constructed by testing jets after adding
bounded-degree group equations with arbitrary truncated multipliers.
The resulting subspace is independent of this choice of splitting.
-/
noncomputable section
open Module MvPolynomial
namespace Periods.Transport.PolynomialSpace
open MatrixLocus Graded
variable {m : Type} {l n j d : ℕ} (I : Ideal (Pol m))

def restrict (d : ℕ) : Space m d →ₗ[ℂ] quotient I d :=
  ((Ideal.Quotient.mkₐ ℂ I).toLinearMap.domRestrict (restrictTotalDegree _ ℂ d)).rangeRestrict

theorem onto (d : ℕ) : Function.Surjective (restrict I d) :=
  by
    rintro ⟨y,⟨a,rfl⟩⟩
    exact ⟨a,rfl⟩

theorem eq_iff (a b : Space m d) :
    restrict I d a = restrict I d b ↔ a.val-b.val ∈ I :=
  Subtype.ext_iff.trans Ideal.Quotient.eq

def equations (d : ℕ) : Submodule ℂ (Space m d) := (restrict I d).ker

theorem mem_eq (a : Space m d) : a ∈ equations I d ↔ a.val ∈ I := by
  rw [equations,LinearMap.mem_ker,← map_zero (restrict I d),eq_iff]
  simp

theorem split (d : ℕ) :
    ∃ s : quotient I d →ₗ[ℂ] Space m d, (restrict I d).comp s = LinearMap.id :=
  (restrict I d).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (onto I d))

def lift (d : ℕ) := Classical.choose (split I d)

theorem rep (a : quotient I d) : restrict I d (lift I d a) = a :=
  DFunLike.congr_fun (Classical.choose_spec (split I d)) _

def poly (d : ℕ) : quotient I d →ₗ[ℂ] Pol m :=
  (restrictTotalDegree _ ℂ d).subtype.comp (lift I d)

def gen (d : ℕ) (a : equations I d) : Pol m := a.val.val

theorem range_gen (d : ℕ) :
    Set.range (gen I d) = {a : Pol m | a ∈ I ∧ a.totalDegree ≤ d} := by
  ext a
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(mem_eq I _).mp p.property,(mem_restrictTotalDegree _ _ _).mp p.val.property⟩
  · rintro ⟨h,k⟩
    exact ⟨⟨⟨a,(mem_restrictTotalDegree _ _ _).mpr k⟩,(mem_eq I _).mpr h⟩,rfl⟩

theorem generate (e : Elimination.byDegree I d) : Ideal.span (Set.range (gen I d)) = I := by
  rw [range_gen]
  exact e.symm

open Jets
variable (w : Pol m →ₐ[ℂ] Series l)

def flag (d j : ℕ) : Submodule ℂ (quotient I d) :=
  Jets.vanishing j w (gen I d) (poly I d)

theorem correction (a : Space m d) (j : ℕ) :
    read l j (w (a.val - poly I d (restrict I d a))) ∈ allowed j w (gen I d) := by
  have h : a - lift I d (restrict I d a) ∈ equations I d := by
    rw [equations,LinearMap.mem_ker,map_sub,rep,sub_self]
  apply multiples
  exact Ideal.subset_span ⟨⟨_,h⟩,rfl⟩

theorem representative (a : Space m d) :
    restrict I d a ∈ flag I w d j ↔ read l j (w a.val) ∈ allowed j w (gen I d) := by
  have c := correction I w a j
  rw [map_sub,map_sub] at c
  change read l j (w (poly I d (restrict I d a))) ∈ allowed j w (gen I d) ↔ _
  constructor
  · intro h
    simpa using (allowed j w (gen I d)).add_mem c h
  · intro h
    simpa using (allowed j w (gen I d)).sub_mem h c

theorem vanishes (a : Space m d) :
    restrict I d a ∈ flag I w d j ↔
    ∃ v ∈ allowed j w (gen I d), read l j (w a.val) + v = 0 := by
  rw [representative]
  constructor
  · intro h
    exact ⟨_,(allowed j w (gen I d)).neg_mem h,add_neg_cancel _⟩
  · rintro ⟨v,hv,e⟩
    rw [eq_neg_of_add_eq_zero_left e]
    exact Submodule.neg_mem _ hv

theorem mono_allowed (h : j ≤ n) {f : Series l} (hf : read l n f ∈ allowed n w (gen I d)) :
    read l j f ∈ allowed j w (gen I d) := by
  let cut := (read l j).comp (extend l n)
  have step (z : Series l) : cut (read l n z) = read l j z := by
    apply sub_eq_zero.mp
    change read l j (extend l n (read l n z)) - read l j z = 0
    rw [← map_sub]
    apply read_zero
    exact le_trans (by exact_mod_cast h : (j : ℕ∞) ≤ n) (order_ge _ (by rw [map_sub,read_extend,sub_self]))
  rw [← step f]
  generalize read l n f = v at hf ⊢
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,v,rfl⟩ := hx
    rw [step]
    apply Submodule.subset_span
    exact ⟨a,read l j (extend l n v),read_mul (read_extend _) _⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem decreasing (d : ℕ) : Antitone (flag I w d) := by
  intro j n hj a ha
  exact mono_allowed I w hj (f := w (poly I d a)) ha

theorem step_zero (d : ℕ) : flag I w d 0 = ⊤ := by
  apply top_unique
  intro a _
  change read l 0 (w (poly I d a)) ∈ allowed 0 w (gen I d)
  rw [read_zero (by simp)]
  exact Submodule.zero_mem _

end Periods.Transport.PolynomialSpace
