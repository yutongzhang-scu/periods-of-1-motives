import Periods.LocalDefect
import Periods.HeightProfile
import Mathlib.Tactic.Abel

/-! # Local summation for integral relations, §4

Use the vector coordinates of the differences of sections. This formulation
does not put a norm on the whole nontrivial vector extension. -/
noncomputable section
open Real NumberField
namespace Periods.Heights

variable {A B V : Type} [AddCommGroup A] [AddCommGroup B] [NormedAddCommGroup V]

/-- A list of lifts given by their base points and the errors from a
section. The initial error is −s(0) = −c(0,0). -/
def sumError (c : B → B → V) : List (B × V) → V
  | [] => -c 0 0
  | (x,e)::xs => e + sumError c xs + c x (xs.map Prod.fst).sum

theorem sumError_arch (c : B → B → V) {E : ℝ}
    (hc : ∀ x y, ‖c x y‖ ≤ E) (xs : List (B × V)) (hx : ∀ t ∈ xs, ‖t.2‖ ≤ E) :
    ‖sumError c xs‖ ≤ (2 * (xs.length : ℝ) + 1) * E := by
  induction xs with
  | nil => simpa [sumError] using hc 0 0
  | cons t xs ih =>
    obtain ⟨x,e⟩ := t
    have he : ‖e‖ ≤ E := hx _ (List.mem_cons_self ..)
    have hh := ih fun a ha => hx a (List.mem_cons_of_mem _ ha)
    rw [sumError, List.length_cons, Nat.cast_succ]
    refine (norm_add_le _ _).trans ?_
    apply (add_le_add ((norm_add_le _ _).trans (add_le_add he hh)) (hc _ _)).trans
    linarith

theorem sumError_ultra (c : B → B → V) {E : ℝ}
    (ultra : ∀ x y : V, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hc : ∀ x y, ‖c x y‖ ≤ E) (xs : List (B × V)) (hx : ∀ t ∈ xs, ‖t.2‖ ≤ E) :
    ‖sumError c xs‖ ≤ E := by
  induction xs with
  | nil => simpa [sumError] using hc 0 0
  | cons t xs ih =>
    obtain ⟨x,e⟩ := t
    have he : ‖e‖ ≤ E := hx _ (List.mem_cons_self ..)
    have hh := ih fun a ha => hx a (List.mem_cons_of_mem _ ha)
    rw [sumError]
    exact (ultra _ _).trans (max_le ((ultra _ _).trans (max_le he hh)) (hc _ _))

/-- Reconstruct the actual sum in an extension from the vector errors. -/
theorem sumError_lifts {Y : Type} [AddCommGroup Y] (s : B → Y) (ι : V →+ Y)
    (c : B → B → V) (hc : ∀ x y, ι (c x y) = s x + s y - s (x+y))
    (xs : List (B × V)) :
    (xs.map (fun t => s t.1 + ι t.2)).sum =
      s (xs.map Prod.fst).sum + ι (sumError c xs) := by
  induction xs with
  | nil => simp [sumError, hc]
  | cons t xs ih =>
    obtain ⟨x,e⟩ := t
    simp only [List.map_cons, List.sum_cons, sumError, map_add, hc, ih]
    abel

/-- The two common section values cancel, including an empty side. -/
theorem cancel_section {Y : Type} [AddCommGroup Y] (s : B → Y) (ι : V →+ Y)
    (c : B → B → V) (hc : ∀ x y, ι (c x y) = s x + s y - s (x+y))
    (xs ys : List (B × V)) (hr : (xs.map Prod.fst).sum = (ys.map Prod.fst).sum) :
    (xs.map (fun t => s t.1 + ι t.2)).sum - (ys.map (fun t => s t.1 + ι t.2)).sum =
      ι (sumError c xs - sumError c ys) := by
  rw [sumError_lifts s ι c hc, sumError_lifts s ι c hc, hr, add_sub_add_left_eq_sub, map_sub]

/-- Splitting a column of the integer matrix into two lists. -/
theorem signed_column {Y : Type} [AddCommGroup Y] {ι : Type} [Fintype ι]
    (Q : ι → Y) (N : ι → ℤ) (P : Y) :
    (∑ i, N i • Q i) - P =
      (∑ i, (N i).toNat • Q i) - (P + ∑ i, (-N i).toNat • Q i) := by
  have e (i : ι) : N i • Q i = (N i).toNat • Q i - (-N i).toNat • Q i := by
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
    congr 1
    omega
  simp_rw [e]
  rw [Finset.sum_sub_distrib]
  abel

/-- Input at one place. E controls the two cocycles after applying
the vector-kernel map, and each individual marked-point error. -/
structure Relation (E : ℝ) (l : ℕ) where
  A : Type
  [baseA : AddCommGroup A]
  B : Type
  [baseB : AddCommGroup B]
  V : Type
  [normV : NormedAddCommGroup V]
  f : A →+ B
  x : A
  D : A → V
  C : B → B → V
  init : ∃ M : ℝ, ∀ t, ‖D t‖ ≤ M
  cocycle : ∀ u v, ‖D u + D v - D (u+v)‖ ≤ E
  addition : ∀ u v, ‖C u v‖ ≤ E
  correction : V
  bound : ‖correction‖ ≤ E
  pos : List (B × V)
  neg : List (B × V)
  length : pos.length + neg.length ≤ l
  marks : ∀ t ∈ pos ++ neg, ‖t.2‖ ≤ E
  equal : (pos.map Prod.fst).sum = f x + (neg.map Prod.fst).sum

attribute [instance] Relation.baseA Relation.baseB Relation.normV
namespace Relation
variable {E : ℝ} {l : ℕ} (r : Relation E l)

def right := (r.f r.x, r.D r.x + r.correction) :: r.neg

def delta := sumError r.C r.pos - sumError r.C r.right

theorem lifted {Y : Type} [AddCommGroup Y] (s : r.B → Y) (ι : r.V →+ Y)
    (hc : ∀ x y, ι (r.C x y) = s x + s y - s (x+y)) :
    (r.pos.map (fun t => s t.1 + ι t.2)).sum - (r.right.map (fun t => s t.1 + ι t.2)).sum =
      ι r.delta := by
  apply cancel_section s ι r.C hc
  simpa [right] using r.equal

theorem arch (hE : 0 ≤ E)
    (scale : ∀ n : ℕ, ∀ v : r.V, ‖n • v‖ = n * ‖v‖) :
    ‖r.delta‖ ≤ (4 * (l : ℝ) + 8) * E := by
  obtain ⟨M,hM⟩ := r.init
  have hD := arch_defect r.D hM r.cocycle scale r.x
  have b : ∀ t ∈ r.right, ‖t.2‖ ≤ 2*E := by
    intro t ht
    rcases List.mem_cons.mp ht with h|h
    · subst t
      exact (norm_add_le _ _).trans ((add_le_add hD r.bound).trans (by linarith))
    · exact (r.marks t (List.mem_append_right _ h)).trans (by linarith)
  have a : ∀ t ∈ r.pos, ‖t.2‖ ≤ 2*E := fun t ht =>
    (r.marks t (List.mem_append_left _ ht)).trans (by linarith)
  have c : ∀ u v, ‖r.C u v‖ ≤ 2*E := fun u v => (r.addition u v).trans (by linarith)
  have h := (norm_sub_le _ _).trans (add_le_add
    (sumError_arch _ c _ a) (sumError_arch _ c _ b))
  have len : (r.pos.length : ℝ) + r.neg.length ≤ l := by exact_mod_cast r.length
  simp only [right, List.length_cons, Nat.cast_succ] at h
  unfold delta right
  nlinarith [mul_le_mul_of_nonneg_right len hE]

theorem finite (hE : 0 ≤ E) (ultra : ∀ a b : r.V, ‖a+b‖ ≤ max ‖a‖ ‖b‖)
    (p : ℕ) (hp : 0 < p) (t : ℝ) (ht : 0 ≤ t) (ht' : t < 1)
    (scale : ∀ (a : ℕ) (v : r.V), ‖(p^a) • v‖ = t^a * ‖v‖)
    (divisible : ∀ (a : ℕ) (x : r.A), ∃ y, (p^a) • y = x) :
    ‖r.delta‖ ≤ E := by
  obtain ⟨M,hM⟩ := r.init
  have hD := finite_defect r.D ultra hM hE r.cocycle p hp t ht ht' scale divisible r.x
  have b : ∀ x ∈ r.right, ‖x.2‖ ≤ E := by
    intro x hx
    rcases List.mem_cons.mp hx with h|h
    · subst x
      exact (ultra _ _).trans (max_le hD r.bound)
    · exact r.marks x (List.mem_append_right _ h)
  have a : ∀ x ∈ r.pos, ‖x.2‖ ≤ E := fun x hx => r.marks x (List.mem_append_left _ hx)
  unfold delta
  rw [sub_eq_add_neg]
  exact (ultra _ _).trans (max_le (sumError_ultra _ ultra r.addition _ a)
    (by rw [norm_neg]; exact sumError_ultra _ ultra r.addition _ b))

end Relation
end Periods.Heights
