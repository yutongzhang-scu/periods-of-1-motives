import Periods.MovingLie
import Periods.HodgeWords

/-! # Lie subspaces over a larger field

Faithful base change, commutator closure and stability under the two-index
cocharacters. The latter uses the identity Y² = −Y and two brackets only.
-/
noncomputable section
namespace Periods.HodgeWords

variable {m k K : Type} [Fintype m] [DecidableEq m] [Field k] [Field K] [Algebra k K]

def Closed (A : Submodule k (Matrix m m k)) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a*b - b*a ∈ A

def extend (K : Type) [Field K] [Algebra k K] (A : Submodule k (Matrix m m k)) :
    Submodule K (Matrix m m K) :=
  Submodule.span K ((algebraMap k K).mapMatrix '' (A : Set (Matrix m m k)))

variable {A : Submodule k (Matrix m m k)}

theorem extend_mem {a : Matrix m m k} (ha : a ∈ A) :
    (algebraMap k K).mapMatrix a ∈ extend K A :=
  Submodule.subset_span (Set.mem_image_of_mem _ ha)

theorem reflect_mem {a : Matrix m m k} (h : (algebraMap k K).mapMatrix a ∈ extend K A) :
    a ∈ A := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  have e (x : k) : p (algebraMap k K x) = x := LinearMap.congr_fun hp x
  have general (b : Matrix m m K) (hb : b ∈ extend K A) : ∀ c : K, (c • b).map p ∈ A := by
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,rfl⟩ := hx
      intro c
      have he : (c • (algebraMap k K).mapMatrix z).map p = p c • z := by
        ext i j
        change p (c * algebraMap k K (z i j)) = p c * z i j
        rw [mul_comm,← Algebra.smul_def, map_smul,smul_eq_mul,mul_comm]
      rw [he]
      exact A.smul_mem _ hz
    | zero => intro c; simp
    | add x y _ _ hx hy =>
      intro c
      rw [smul_add,Matrix.map_add _ (map_add p)]
      exact A.add_mem (hx c) (hy c)
    | smul s x _ hx =>
      intro c
      rw [smul_smul]
      exact hx _
  have ha := general _ h 1
  rw [one_smul] at ha
  have eq : ((algebraMap k K).mapMatrix a).map p = a := Matrix.ext fun i j => e _
  rwa [eq] at ha

theorem Closed.baseChange (hA : Closed A) : Closed (extend K A) := by
  intro x hx y hy
  refine Submodule.span_induction₂ (p := fun x y _ _ => x*y-y*x ∈ extend K A)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    simpa only [map_sub,map_mul] using extend_mem (K := K) (hA a ha b hb)
  · intros; simp
  · intros; simp
  · intro x y z _ _ _ hx hy
    rw [add_mul,mul_add,add_sub_add_comm]
    exact (extend K A).add_mem hx hy
  · intro x y z _ _ _ hx hy
    rw [add_mul,mul_add,add_sub_add_comm]
    exact (extend K A).add_mem hx hy
  · intro r x y _ _ hx
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (extend K A).smul_mem _ hx
  · intro r x y _ _ hx
    rw [smul_mul_assoc,mul_smul_comm,← smul_sub]
    exact (extend K A).smul_mem _ hx

theorem conjugate [CharZero k] (h : Closed A) {Y B : Matrix m m k}
    (hy : Y ∈ A) (sq : Y*Y = -Y) (hb : B ∈ A) {t : k} (ht : t ≠ 0) :
    cochar Y t * B * cochar Y t⁻¹ ∈ A := by
  let D := Y * B - B * Y
  let E := Y * D - D * Y
  have hd : D ∈ A := h Y hy B hb
  have he : E ∈ A := h Y hy D hd
  have s : E = -(Y * B) - B * Y - (2 : k) • (Y * B * Y) := by
    unfold E D
    rw [mul_sub,sub_mul,← mul_assoc, mul_assoc B, sq, neg_mul, mul_neg, two_smul]
    noncomm_ring
  have eq : cochar Y t * B * cochar Y t⁻¹ =
      B + ((t⁻¹ - t)/2) • D + ((t+t⁻¹-2)/2) • E := by
    rw [s]
    unfold cochar D
    simp only [add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      smul_add,smul_sub,smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,smul_eq_mul]
    field_simp
    ring
  rw [eq]
  exact A.add_mem (A.add_mem hb (A.smul_mem _ hd)) (A.smul_mem _ he)

end Periods.HodgeWords
