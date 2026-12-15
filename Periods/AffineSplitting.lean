import Periods.GradedPolynomials

/-! # Splitting the auxiliary extension

Projecting the translation cocycle to a complement of the adjacent image
kills the translations of the kernel. Thus the resulting affine
representation factors through the graded group. A semisimple affine
representation has a fixed point on the hyperplane of height one.
-/

noncomputable section
open Module
namespace Periods.Packet

variable {G U : Type} [Group G] [AddCommGroup U] [Module ℂ U]

theorem split_subspace (A : Representation ℂ G U) (red : A.IsSemisimpleRepresentation)
    (B : Submodule ℂ U) (stable : ∀ g, ∀ u ∈ B, A g u ∈ B) :
    ∃ R ∈ commutant A, (∀ u ∈ B, R u = 0) ∧ ∀ u, R u - u ∈ B := by
  let I : Subrepresentation A := ⟨B, fun g _ h => stable g _ h⟩
  obtain ⟨C,h⟩ := exists_isCompl I
  have cp : IsCompl C.toSubmodule B :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.symm.inf_eq_bot),
     codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule h.symm.sup_eq_top)⟩
  let R := C.toSubmodule.projection B cp
  have hz : ∀ u ∈ B, R u = 0 := fun u hu => Submodule.projection_apply_of_mem_right cp hu
  have decomp (x : U) : ∃ a ∈ C.toSubmodule, ∃ b ∈ B, a+b = x := by
    apply Submodule.mem_sup.mp
    rw [cp.sup_eq_top]
    trivial
  refine ⟨R,?_,hz,?_⟩
  · intro g
    apply LinearMap.ext
    intro x
    obtain ⟨a,ha,b,hb,rfl⟩ := decomp x
    change A g (R (a+b)) = R (A g (a+b))
    simp only [map_add,hz _ hb,hz _ (stable g b hb),add_zero]
    rw [show R a = a from Submodule.projection_apply_of_mem_left cp ha,
      show R (A g a) = A g a from Submodule.projection_apply_of_mem_left cp
        (C.apply_mem_toSubmodule g ha)]
  · intro x
    obtain ⟨a,ha,b,hb,rfl⟩ := decomp x
    rw [map_add,hz b hb,add_zero,show R a = a from Submodule.projection_apply_of_mem_left cp ha,
      show a - (a+b) = -b by abel]
    exact B.neg_mem hb

def affineMap (A : End ℂ U) (b : U) : End ℂ (U × ℂ) where
  toFun x := (A x.1 + x.2 • b,x.2)
  map_add' := by
    intro a c
    apply Prod.ext
    · simp only [Prod.fst_add,Prod.snd_add,map_add,add_smul]
      abel
    · rfl
  map_smul' := by
    intro t a
    simp [smul_add,mul_smul]

def affine (A : Representation ℂ G U) (b : G → U)
    (cocycle : ∀ g h, b (g*h) = A g (b h) + b g) : Representation ℂ G (U × ℂ) where
  toFun g := affineMap (A g) (b g)
  map_one' := by
    have e := cocycle 1 1
    simp only [one_mul,map_one,Module.End.one_apply] at e
    have h : b 1 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
    apply LinearMap.ext
    intro x
    simp [affineMap,h]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · simp only [affineMap,Module.End.mul_apply,LinearMap.coe_mk,AddHom.coe_mk,
        map_mul,cocycle,map_add,map_smul,smul_add]
      abel
    · rfl

theorem fixed_point (A : Representation ℂ G U) (b : G → U)
    (cocycle : ∀ g h, b (g*h) = A g (b h) + b g)
    (red : (affine A b cocycle).IsSemisimpleRepresentation) :
    ∃ c : U, ∀ g, A g c + b g = c := by
  let B := (LinearMap.snd ℂ U ℂ).ker
  have stable : ∀ g, ∀ x ∈ B, affine A b cocycle g x ∈ B := fun g _ h => h
  obtain ⟨P,hP,zero,eq⟩ := split_subspace _ red B stable
  have height : (P (0,1)).2 = 1 := sub_eq_zero.mp (eq (0,1))
  refine ⟨(P (0,1)).1,fun g => ?_⟩
  have h : affine A b cocycle g (P (0,1)) = P (affine A b cocycle g (0,1)) :=
    DFunLike.congr_fun (hP g) _
  have diff : affine A b cocycle g (0,1) - (0,1) ∈ B := by
    change (1:ℂ) - 1 = 0
    rw [sub_self]
  have e := zero _ diff
  rw [map_sub,sub_eq_zero] at e
  rw [e] at h
  have t := congrArg Prod.fst h
  change A g (P (0,1)).1 + (P (0,1)).2 • b g = _ at t
  rwa [height,one_smul] at t

theorem split_translation (A : Representation ℂ G U) (b : G → U)
    (B : Submodule ℂ U) (R : End ℂ U)
    (section_eq : ∀ u, R u - u ∈ B)
    (cocycle : ∀ g h, R (b (g*h)) = A g (R (b h)) + R (b g))
    (red : (affine A (R ∘ b) cocycle).IsSemisimpleRepresentation) :
    ∃ c : U, ∀ g, A g c + b g - c ∈ B := by
  obtain ⟨c,hc⟩ := fixed_point _ _ cocycle red
  refine ⟨c, fun g => ?_⟩
  have e : A g c + R (b g) = c := hc g
  rw [show A g c + b g - c = -(R (b g) - b g) by linear_combination (norm := module) e]
  exact B.neg_mem (section_eq _)

end Periods.Packet
