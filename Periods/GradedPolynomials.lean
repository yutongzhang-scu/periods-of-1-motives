import Periods.MatrixGroup
import Periods.GradedAdjacent
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Semisimple

/-! # The degree-bounded tests for the graded group in §5

The space, action, evaluation and defining subrepresentation are constructed
from the marked cocharacters. Complete reducibility is used only for the
existence of an invariant complement. -/

noncomputable section
open Module MvPolynomial
namespace Periods.Packet

variable {G B : Type} [Group G] [AddCommGroup B] [Module ℂ B]

def commutant (ρ : Representation ℂ G B) : Submodule ℂ (End ℂ B) where
  carrier := {T | ∀ g, ρ g * T = T * ρ g}
  zero_mem' := by intro g; simp
  add_mem' := by
    intro x y hx hy g
    rw [mul_add,add_mul,hx g,hy g]
  smul_mem' := by
    intro a x hx g
    rw [mul_smul_comm,smul_mul_assoc,hx g]

theorem invariant_projection {ρ : Representation ℂ G B}
    (red : ρ.IsSemisimpleRepresentation) (I : Subrepresentation ρ) :
    ∃ P ∈ commutant ρ, LinearMap.range P = I.toSubmodule := by
  obtain ⟨J,h⟩ := exists_isCompl I
  have cp : IsCompl I.toSubmodule J.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.sup_eq_top)⟩
  let P := I.toSubmodule.projection J.toSubmodule cp
  refine ⟨P, ?_,Submodule.range_projection cp⟩
  intro g
  apply LinearMap.ext
  intro x
  have hx : x ∈ I.toSubmodule ⊔ J.toSubmodule := cp.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hx
  change ρ g (P (a+b)) = P (ρ g (a+b))
  simp only [P,map_add,Submodule.projection_apply_of_mem_left cp ha,
    Submodule.projection_apply_of_mem_right cp hb,
    Submodule.projection_apply_of_mem_left cp (I.apply_mem_toSubmodule g ha),
    Submodule.projection_apply_of_mem_right cp (J.apply_mem_toSubmodule g hb),add_zero]

end Periods.Packet

namespace Periods.Graded
open MatrixLocus HodgeWords Packet
variable {m ι : Type} [Fintype m] [DecidableEq m] (Y : ι → Sq m) (d : ℕ)

abbrev Space (m : Type) (d : ℕ) := ↥(restrictTotalDegree (m × m) ℂ d)

theorem left_degree (A : Sq m) (p : Pol m) :
    (left A p).totalDegree ≤ p.totalDegree := by
  apply linear_subst
  rintro ⟨i,j⟩
  have e : left A (X (i,j)) = (constant A * genericMatrix m) i j := by simp [left,translate]
  rw [e,Matrix.mul_apply]
  apply totalDegree_finsetSum_le
  intro k _
  change (C (A i k) * X (k,j) : Pol m).totalDegree ≤ 1
  exact (totalDegree_mul _ _).trans (by simp)

def shift (a : (Sq m)ˣ) : End ℂ (Space m d) :=
  (left (↑a⁻¹ : Sq m)).toLinearMap.restrict (fun _ h =>
   (mem_restrictTotalDegree _ _ _).mpr ((left_degree _ _).trans
     ((mem_restrictTotalDegree _ _ _).mp h)))

def action : Representation ℂ (Sq m)ˣ (Space m d) where
  toFun := shift d
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change left (↑(1 : (Sq m)ˣ)⁻¹ : Sq m) f.val = f.val
    apply MvPolynomial.funext
    intro x
    let A : Sq m := Matrix.of fun i j => x (i,j)
    have h : ⇑(atMatrix A) = ⇑(eval x) := aeval_eq_eval x
    rw [← h,eval_left,inv_one,Units.val_one,one_mul]
  map_mul' := by
    intro a b
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    change left (↑(a*b)⁻¹ : Sq m) f.val = left (↑a⁻¹ : Sq m) (left (↑b⁻¹ : Sq m) f.val)
    apply MvPolynomial.funext
    intro x
    let A : Sq m := Matrix.of fun i j => x (i,j)
    have h : ⇑(atMatrix A) = ⇑(eval x) := aeval_eq_eval x
    rw [← h,eval_left,eval_left,eval_left,mul_inv_rev,Units.val_mul,mul_assoc]

def ev (a : (Sq m)ˣ) : Dual ℂ (Space m d) :=
  (atMatrix a.val).toLinearMap.domRestrict _

theorem translate_one (a : (Sq m)ˣ) (f : Space m d) :
    ev d a⁻¹ f = ev d 1 (action d a f) := by
  change atMatrix _ _ = atMatrix 1 (left _ _)
  rw [eval_left,mul_one]

def restricted : Representation ℂ (group Y) (Space m d) :=
  (action d).comp (group Y).subtype

def equations : Subrepresentation (restricted Y d) where
  toSubmodule := ((closureIdeal Y).restrictScalars ℂ).comap (restrictTotalDegree _ ℂ d).subtype
  apply_mem_toSubmodule := by
    intro a f hf
    change left (↑a.val⁻¹ : Sq m) f.val ∈ closureIdeal Y
    apply relation_mem.mpr
    intro w M hw
    rw [eval_left]
    have hm : satisfies Y M := fun _ H => relation_mem.mp H w M hw
    exact mul_satisfies (show satisfies Y (↑a.val⁻¹) from (group Y).inv_mem a.property) hm _ hf

theorem cuts (gen : Elimination.byDegree (closureIdeal Y) d) (a : (Sq m)ˣ) :
    (∀ f ∈ (equations Y d).toSubmodule, ev d a f = 0) ↔ a ∈ group Y := by
  constructor
  · intro test
    have h : closureIdeal Y ≤ RingHom.ker (atMatrix a.val) := by
      conv_lhs => rw [gen]
      apply Ideal.span_le.mpr
      intro f hf
      exact RingHom.mem_ker.mpr (test ⟨f,(mem_restrictTotalDegree _ _ _).mpr hf.2⟩ hf.1)
    exact fun _ hf => RingHom.mem_ker.mp (h hf)
  · intro ha f hf
    exact (show satisfies Y a.val from ha) _ hf

theorem recover (gen : Elimination.byDegree (closureIdeal Y) d)
    (red : (restricted Y d).IsSemisimpleRepresentation)
    (S : Set (End ℂ (Space m d))) (sp : commutant (restricted Y d) ≤ Submodule.span ℂ S)
    (a : (Sq m)ˣ) (fixes : ∀ X ∈ S, action d a * X = X * action d a) :
    a ∈ group Y := by
  obtain ⟨P,hp,he⟩ := invariant_projection red (equations Y d)
  exact graded (group Y) a (action d) (ev d) _ (cuts Y d gen) (translate_one d a)
    P he S (sp hp) fixes

theorem uniform (h : Elimination.Uniform) (m : Type) [Fintype m] [DecidableEq m] :
    ∃ D, ∀ (ι : Type) (Y : ι → Sq m) (d : ℕ), D ≤ d →
      Elimination.byDegree (closureIdeal Y) d := by
  obtain ⟨D,hD⟩ := bounded h m
  refine ⟨D,?_⟩
  intro ι Y d hd
  obtain ⟨S,hS,deg⟩ := hD ι Y
  apply le_antisymm
  · conv_lhs => rw [hS]
    apply Ideal.span_mono
    intro f hf
    exact ⟨hS.symm ▸ Ideal.subset_span hf, (deg f hf).1.trans hd⟩
  · exact Ideal.span_le.mpr (fun _ hf => hf.1)

end Periods.Graded
