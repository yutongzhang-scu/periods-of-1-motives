import Periods.TorusElimination

/-! # Products of cocharacters of arbitrary integral weights

Each integer weight selects a positive or inverse variable. The
length of a dense word is bounded independently of the number
of cocharacters, allowing all field conjugates. -/
noncomputable section
open MvPolynomial
namespace Periods.Torus
open MatrixLocus
variable {m ι : Type} [Fintype m] [DecidableEq m] {d n : ℕ}

structure Curve (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) where
  size : ℕ
  exponent : Fin size → ℤ
  bounded : ∀ i, (exponent i).natAbs ≤ d
  P : Fin size → Sq m
  full : ∑ i, P i = 1

namespace Curve
variable (p : Curve m d)

def atPoint (t : ℂ) : Sq m := ∑ i, (t ^ p.exponent i) • p.P i
def orbit : Set (Sq m) := {M | ∃ t : ℂ, t ≠ 0 ∧ M = p.atPoint t}

theorem identity : 1 ∈ p.orbit :=
  ⟨1,one_ne_zero,by simp [atPoint,p.full]⟩

def power {k : Type} (a : k) (w : ℤ) : R k :=
  X (a,decide (w < 0)) ^ w.natAbs

theorem power_eval {k : Type} (a : k) (w : ℤ) (t : k → ℂ) :
    eval (pair t) (power a w) = t a ^ w := by
  cases w with
  | ofNat n => simp [power,pair]
  | negSucc n => simp [power,pair,zpow_negSucc]

def formula {k : Type} (a : k) : Matrix m m (R k) :=
  Matrix.of fun i j => ∑ b, power a (p.exponent b) * C (p.P b i j)

theorem formula_eval {k : Type} (a : k) (t : k → ℂ) :
    (eval (pair t)).mapMatrix (p.formula a) = p.atPoint (t a) := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,formula,Matrix.of_apply,map_sum,
    map_mul,power_eval,eval_C,atPoint,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]

theorem formula_degree {k : Type} (a : k) (i j : m) :
    (p.formula a i j).totalDegree ≤ d := by
  rw [formula,Matrix.of_apply]
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,add_zero,power]
  exact (totalDegree_pow _ _).trans (by simpa using p.bounded b)

end Curve

variable (Y : ι → Curve m d)

def shift (a : Fin n × Bool) : Fin (n+1) × Bool := (a.1.succ,a.2)

def param : (w : List ι) → Matrix m m (R (Fin w.length))
  | [] => 1
  | i :: w => (Y i).formula (0 : Fin (w.length+1)) *
      (rename (R := ℂ) shift).toRingHom.mapMatrix (param w)

def value (w : List ι) (t : Fin w.length → ℂ) := (eval (pair t)).mapMatrix (param Y w)

theorem cons (i : ι) (w : List ι) (t : Fin (w.length+1) → ℂ) :
    value Y (i :: w) t = (Y i).atPoint (t 0) * value Y w (t ∘ Fin.succ) := by
  unfold value
  rw [param,map_mul,Curve.formula_eval]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom,eval_rename]
  rfl

theorem parameterization (w : List ι) (A : Sq m) :
    A ∈ word (Curve.orbit ∘ Y) w ↔
      ∃ t : Fin w.length → ℂ, (∀ j, t j ≠ 0) ∧ A = value Y w t := by
  induction w generalizing A with
  | nil =>
    constructor
    · intro h
      refine ⟨fun _ => 1,fun _ => one_ne_zero,?_⟩
      simpa [value,param,word] using h
    · rintro ⟨t,_,rfl⟩
      simp [word,value,param]
  | cons i w ih =>
    constructor
    · rintro ⟨_,⟨t,ht,rfl⟩,B,hB,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (ih B).mp hB
      refine ⟨Fin.cons t u, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa using ht
        · simpa using hu k
      · rw [cons]
        have eq : (Fin.cons t u : Fin (w.length+1) → ℂ) ∘ Fin.succ = u :=
          funext fun j => Fin.cons_succ _ _ _
        rw [eq,Fin.cons_zero]
    · rintro ⟨t,ht,rfl⟩
      rw [cons]
      exact ⟨_,⟨t 0,ht 0,rfl⟩,_,(ih _).mpr ⟨t ∘ Fin.succ, fun j => ht j.succ,rfl⟩,rfl⟩

def substitution (w : List ι) : Pol m →ₐ[ℂ] R (Fin w.length) :=
  aeval fun ij => param Y w ij.1 ij.2

theorem eval_substitution (w : List ι) (t : Fin w.length → ℂ) (f : Pol m) :
    eval (pair t) (substitution Y w f) = atMatrix (value Y w t) f := by
  simp only [substitution,aeval_eq_bind₁,← aeval_eq_eval (pair t),aeval_bind₁]
  rfl

theorem relations (w : List ι) :
    vanishing (word (Curve.orbit ∘ Y) w) =
      Ideal.comap (substitution Y w) (ideal (Fin w.length)) := by
  ext f
  rw [mem,Ideal.mem_comap,ideal_iff]
  constructor
  · intro h t ht
    rw [eval_substitution]
    exact h _ ((parameterization Y w _).mpr ⟨t,ht,rfl⟩)
  · intro h A ha
    obtain ⟨t,ht,rfl⟩ := (parameterization Y w A).mp ha
    rw [← eval_substitution]
    exact h t ht

theorem irreducible (i : ι) : (vanishing (Y i).orbit).IsPrime := by
  have e : word (Curve.orbit ∘ Y) [i] = (Y i).orbit := by
    ext A
    constructor
    · rintro ⟨B,hB,C,hC,rfl⟩
      have eq : C = 1 := hC
      change B * C ∈ (Y i).orbit
      rwa [eq,mul_one]
    · exact fun h => ⟨A,h,1,Set.mem_singleton _,mul_one A⟩
  rw [← e,relations]
  exact (prime _).comap _

def equations : Ideal (Pol m) := ⨅ v : List ι, vanishing (word (Curve.orbit ∘ Y) v)

theorem degree (w : List ι) (a b : m) : (param Y w a b).totalDegree ≤ w.length*d := by
  induction w generalizing a with
  | nil =>
    simp [param,Matrix.one_apply]
    split <;> simp
  | cons i w ih =>
    rw [param, Matrix.mul_apply]
    conv_rhs => rw [List.length_cons,Nat.succ_mul,add_comm]
    apply totalDegree_finsetSum_le
    intro k _
    exact (totalDegree_mul _ _).trans (Nat.add_le_add ((Y i).formula_degree _ _ _)
      ((totalDegree_rename_le _ _).trans (ih k)))

theorem bounded (h : Elimination.Uniform) (m : Type) [Fintype m] [DecidableEq m] (d : ℕ) :
    ∃ D, ∀ (ι : Type) (Y : ι → Curve m d), Elimination.byDegree (equations Y) D := by
  let n := Fintype.card m ^ 2
  obtain ⟨D,hd⟩ := uniform h (n+n*2) (n*d)
  refine ⟨D,fun ι Y => ?_⟩
  obtain ⟨w,hw,eq⟩ := bounded_dense_product (Curve.orbit ∘ Y)
    (fun i => (Y i).identity) (irreducible Y)
  unfold equations
  rw [← eq,relations]
  apply hd (m × m) (Fin w.length) _ (fun a => param Y w a.1 a.2)
  · intro a
    exact (degree Y w _ _).trans (Nat.mul_le_mul_right _ hw)
  · rw [Fintype.card_prod,Fintype.card_fin,← sq]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hw) _

end Periods.Torus
