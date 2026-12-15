import Periods.BoundedEquations

/-! # Equations of the torus in paired coordinates

Use one inverse variable per factor. Clearing the negative exponents
proves the exact vanishing ideal and its primality, without taking
a radical after elimination. -/
noncomputable section
open MvPolynomial
namespace Periods.Torus
variable {ι : Type}

abbrev R (ι : Type) := MvPolynomial (ι × Bool) ℂ
def rel (i : ι) : R ι := X (i,false)*X (i,true) - 1
def ideal (ι : Type) := Ideal.span (Set.range (rel (ι := ι)))
def pair (t : ι → ℂ) : ι × Bool → ℂ := fun p => if p.2 then (t p.1)⁻¹ else t p.1
def pos : MvPolynomial ι ℂ →ₐ[ℂ] R ι := rename fun i => (i,false)
def q (ι : Type) := Ideal.Quotient.mk (ideal ι)

theorem eval_pos (t : ι → ℂ) (f : MvPolynomial ι ℂ) : eval (pair t) (pos f) = eval t f := by
  rw [pos,eval_rename]
  rfl

theorem vanishes {f : R ι} (h : f ∈ ideal ι) {t : ι → ℂ} (ht : ∀ i, t i ≠ 0) :
    eval (pair t) f = 0 := by
  have inc : ideal ι ≤ RingHom.ker (eval (pair t)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe,RingHom.mem_ker]
    simp [rel,pair,ht]
  exact inc h

theorem clear (f : R ι) :
    ∃ a b : MvPolynomial ι ℂ, IsUnit (q ι (pos a)) ∧
      q ι (pos a) * q ι f = q ι (pos b) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    exact ⟨1,C c,by simp,by simp [pos]⟩
  | add f g hf hg =>
    obtain ⟨a,b,ha,he⟩ := hf
    obtain ⟨c,d,hc,hh⟩ := hg
    refine ⟨a*c,c*b+a*d,by rw [map_mul,map_mul]; exact ha.mul hc,?_⟩
    rw [map_mul,map_mul,map_add,map_add,map_add,map_mul,map_mul,map_mul,map_mul,← he,← hh]
    ring
  | mul_X f i hf =>
    obtain ⟨a,b,ha,he⟩ := hf
    obtain ⟨i,_|_⟩ := i
    · refine ⟨a,b*X i,ha,?_⟩
      rw [map_mul,← mul_assoc,he,map_mul,map_mul]
      simp [pos]
    · have unit : q ι (pos (X i)) * q ι (X (i,true)) = 1 := by
        rw [← map_mul,← map_one (q ι)]
        apply Ideal.Quotient.eq.mpr
        simp only [pos,rename_X]
        exact Ideal.subset_span (Set.mem_range_self i)
      refine ⟨a*X i,b,?_,?_⟩
      · rw [map_mul,map_mul]
        exact ha.mul ⟨⟨_,_,unit,(mul_comm _ _).trans unit⟩,rfl⟩
      · rw [map_mul,map_mul,map_mul,← he]
        calc
          _ = q ι (pos a) * q ι f * (q ι (pos (X i)) * q ι (X (i,true))) := by ring
          _ = _ := by rw [unit,mul_one]

theorem reads {f : R ι} {a b : MvPolynomial ι ℂ}
    (he : q ι (pos a) * q ι f = q ι (pos b)) {t : ι → ℂ} (ht : ∀ i, t i ≠ 0) :
    eval t b = eval t a * eval (pair t) f := by
  rw [← map_mul] at he
  have h := vanishes (Ideal.Quotient.eq.mp he) ht
  rw [map_sub,map_mul,eval_pos,eval_pos,sub_eq_zero] at h
  exact h.symm

theorem nonzero {f : R ι} {a b : MvPolynomial ι ℂ}
    (h : f ∉ ideal ι) (ha : IsUnit (q ι (pos a))) (he : q ι (pos a) * q ι f = q ι (pos b)) :
    b ≠ 0 := by
  intro hz
  rw [hz,map_zero,map_zero] at he
  exact h (Ideal.Quotient.eq_zero_iff_mem.mp (ha.mul_right_eq_zero.mp he))

theorem ideal_iff (f : R ι) :
    f ∈ ideal ι ↔ ∀ t : ι → ℂ, (∀ i, t i ≠ 0) → eval (pair t) f = 0 := by
  refine ⟨fun h _ ht => vanishes h ht,fun ev => ?_⟩
  by_contra bad
  obtain ⟨a,b,ha,he⟩ := clear f
  apply nonzero bad ha he
  apply funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton _).infinite_compl)
  intro t ht
  have ne : ∀ i, t i ≠ 0 := fun i => ht i (Set.mem_univ _)
  rw [reads he ne,ev t ne,mul_zero,map_zero]

theorem prime (ι : Type) : (ideal ι).IsPrime := by
  constructor
  · intro e
    have h := vanishes (show (1 : R ι) ∈ ideal ι by rw [e]; trivial)
      (t := fun _ => 1) (fun _ => one_ne_zero)
    simp at h
  intro f g h
  by_contra! bad
  obtain ⟨a,b,ha,he⟩ := clear f
  obtain ⟨c,d,hc,hh⟩ := clear g
  apply mul_ne_zero (nonzero bad.1 ha he) (nonzero bad.2 hc hh)
  apply funext_set (fun _ => ({0}ᶜ : Set ℂ)) (fun _ => (Set.finite_singleton _).infinite_compl)
  intro t ht
  have ne : ∀ i, t i ≠ 0 := fun i => ht i (Set.mem_univ _)
  rw [map_mul,reads he ne,reads hh ne,mul_mul_mul_comm,← map_mul (eval (pair t)),vanishes h ne,mul_zero,map_zero]

end Periods.Torus
