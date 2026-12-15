import Periods.SurfaceDescent

/-! # Differentiating the naturality squares of comparison

The analytic inputs are curves on the spread in the direction of
each parameter derivation. Both the inclusion and the quotient commute
with comparison in a neighborhood. The quotient and the inclusion
over the de Rham field can vary. -/
noncomputable section
open Module Matrix Filter Topology
namespace Periods.Realization

variable {m n r j : Type}
    {f f' : ℂ → Matrix m n ℂ} {g : ℂ → Matrix n r ℂ}
    {df df' : Matrix m n ℂ} {dg : Matrix n r ℂ}

def Velocity (f : ℂ → Matrix m n ℂ) (A : Matrix m n ℂ) : Prop :=
  ∀ i j, HasDerivAt (fun z => f z i j) (A i j) 0

theorem Velocity.unique (h : Velocity f df) (k : Velocity f' df') (e : f =ᶠ[𝓝 0] f') :
    df = df' := by
  apply Matrix.ext
  intro i j
  exact (h i j).unique ((k i j).congr_of_eventuallyEq (e.fun_comp (fun a => a i j)))

theorem Velocity.const (A : Matrix m n ℂ) : Velocity (fun _ => A) 0 :=
  fun _i _j => hasDerivAt_const _ _

theorem Velocity.mul [Fintype n] (h : Velocity f df) (k : Velocity g dg) :
    Velocity (fun z => f z * g z) (df * g 0 + f 0 * dg) := by
  intro i j
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun l _ => (h i l).mul (k l j))

variable [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n] {F : Ground}
  {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}
namespace Diagram
variable (p : Diagram F T L Q j)

/-- A one-parameter restriction of the two natural comparison squares
through the specified marked point. Velocities of C are read from the
connection; velocities of de Rham maps use algebraic derivations. -/
structure Germ (a : Differential F m) (b : Differential F n)
    (c : Differential F j) (D : AmbientDer) where
  large : ℂ → Sq r
  middle : ℂ → Sq j
  small : ℂ → Sq n
  incl : ℂ → Matrix r j ℂ
  proj : ℂ → Matrix n j ℂ
  baseMiddle : middle 0 = p.U
  baseIn : incl 0 = deRham p.a
  baseOut : proj 0 = deRham p.t
  dLarge : Velocity large (tensorChange T (a (restrictDer F D)))
  dMiddle : Velocity middle (c (restrictDer F D))
  dSmall : Velocity small (b (restrictDer F D))
  dIn : Velocity incl (δ (deRham p.a) D)
  dOut : Velocity proj (δ (deRham p.t) D)
  naturalIn : (fun z => large z * betti p.b) =ᶠ[𝓝 0] fun z => incl z * middle z
  naturalOut : (fun z => proj z * middle z) =ᶠ[𝓝 0] fun z => small z * betti p.q

variable {a : Differential F m} {b : Differential F n}
def horizontal_of_germs (c : Differential F j) (germs : ∀ D, p.Germ a b c D) :
    p.Horizontal a b where
  middle := c
  sub := by
    intro D
    let f := germs D
    have h := (f.dLarge.mul (Velocity.const (betti p.b))).unique
      (f.dIn.mul f.dMiddle) f.naturalIn
    rwa [Matrix.mul_zero,add_zero,f.baseIn,f.baseMiddle] at h
  quotient := by
    intro D
    let f := germs D
    have h := (f.dOut.mul f.dMiddle).unique
      (f.dSmall.mul (Velocity.const (betti p.q))) f.naturalOut
    rwa [Matrix.mul_zero,add_zero,f.baseOut,f.baseMiddle] at h

end Diagram

namespace Surfaces
variable {S : Surfaces F} {N : Object n} {q : Locus F N}

structure SpreadPair (S : Surfaces F) (q : Locus F N) extends S.Generates N where
  middle : Differential F (Fin rank)
  germs : ∀ D, maps.Germ (S.locus i).change q.change middle D

def SpreadPair.compatible (r : S.SpreadPair q) : S.GeneratesFamily q where
  toGenerates := r.toGenerates
  horizontal := r.maps.horizontal_of_germs r.middle r.germs

end Surfaces
end Periods.Realization
