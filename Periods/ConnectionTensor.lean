import Periods.PaperMain

/-! # Tensorial Gauss–Manin connections and maps of connections

The de Rham side has the convention ∇ = d + A. We compute its
tensor representation and then deduce the two horizontal identities
for comparison from the defining equations of morphisms of connections.
No local family of chosen splittings is used. -/
noncomputable section
open Matrix Module
open scoped Kronecker
namespace Periods
variable {m n r j : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype j] [DecidableEq j] {P : Sq m} {F : Ground}

namespace Tensor

def Natural (T : Tensor P r) : Prop :=
  ∀ X Y : Sq m, P*X = Y*P → T.matrix * T.lie X = T.lie Y * T.matrix

variable {T : Tensor P r} {U : Tensor P j}

omit [DecidableEq m] in
theorem Natural.dual (h : T.Natural) : T.dual.Natural := by
  intro X Y e
  have he := congrArg (fun A => T.matrix⁻¹ * A * T.matrix⁻¹) (h X Y e)
  simp only [nonsing_inv_mul_cancel_left _ _ T.unit, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ T.unit, Matrix.mul_one] at he
  change T.matrix⁻¹ᵀ * (-(T.lie X)ᵀ) = -(T.lie Y)ᵀ * T.matrix⁻¹ᵀ
  rw [Matrix.mul_neg,Matrix.neg_mul,← Matrix.transpose_mul,← Matrix.transpose_mul,he]

omit [DecidableEq m] in
theorem Natural.tensor (h : T.Natural) (g : U.Natural) : (T.tensor U).Natural := by
  intro X Y e
  change (T.matrix ⊗ₖ U.matrix) * (T.lie X ⊗ₖ (1 : Sq j) + (1 : Sq r) ⊗ₖ U.lie X) =
    (T.lie Y ⊗ₖ (1 : Sq j) + (1 : Sq r) ⊗ₖ U.lie Y) * (T.matrix ⊗ₖ U.matrix)
  simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.mul_one,h X Y e,g X Y e]

omit [DecidableEq m] in
theorem Natural.sum (h : T.Natural) (g : U.Natural) : (T.sum U).Natural := by
  intro X Y e
  change (diagSum T.matrix U.matrix) * diagSum (T.lie X) (U.lie X) =
    diagSum (T.lie Y) (U.lie Y) * diagSum T.matrix U.matrix
  simp [diagSum,Matrix.fromBlocks_multiply,h X Y e,g X Y e]

end Tensor

namespace Realization

theorem Word.natural (w : Word) (hp : IsUnit P.det) : (w.eval P hp).tensor.Natural := by
  induction w with
  | generator => exact fun _ _ h => h
  | copies k => intro X Y _; change (1 : Sq (Fin k)) * 0 = 0 * 1; simp
  | dual _ ih => exact ih.dual
  | tensor _ _ ih jh => exact ih.tensor jh
  | sum _ _ ih jh => exact ih.sum jh

def connectionAction (T : Tensor P r) (a : FlatConnection F m) : Differential F r :=
  T.lie.comp a.A

theorem tensorConnection (T : Tensor P r) (h : T.Natural) (hp : IsUnit P.det)
    (a : FlatConnection F m) (D : Derivation ℚ F ℂ) :
    tensorChange T (a.differential P D) = -(connectionAction T a D * T.matrix) := by
  unfold tensorChange
  rw [a.horizontal,Matrix.mul_neg,map_neg,Matrix.mul_neg,
    h _ (a.A D) (Matrix.mul_nonsing_inv_cancel_left _ _ hp)]
  rfl

/-- An F-linear matrix defines a morphism of connections. The equation
is evaluated on derivations of the field of definition. -/
def Parallel (A : Differential F r) (B : Differential F j) (a : Matrix r j F) : Prop :=
  ∀ D : Derivation ℚ F ℂ, a.map D + A D * deRham a = deRham a * B D

namespace Diagram
variable {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}
    (p : Diagram F T L Q j)

/-- The exact de Rham diagram in the category of connections. -/
structure Connected (a : FlatConnection F m) (b : FlatConnection F n) where
  c : FlatConnection F j
  inclusion : Parallel (connectionAction T a) c.A p.a
  projection : Parallel b.A c.A p.t

variable {p} {a : FlatConnection F m} {b : FlatConnection F n}

omit [DecidableEq r] [DecidableEq j] in
theorem parallel_square {A : Differential F r} {B : Differential F j}
    {d : Matrix r j F} (v : Parallel A B d) (U : Sq j) (D : AmbientDer) :
    δ (deRham d) D * U + deRham d * (-(B (restrictDer F D) * U)) =
      -(A (restrictDer F D) * (deRham d * U)) := by
  have e : δ (deRham d) D + A (restrictDer F D) * deRham d = deRham d * B (restrictDer F D) :=
    v (restrictDer F D)
  rw [Matrix.mul_neg,← Matrix.mul_assoc (deRham d),← e,Matrix.add_mul,
    ← Matrix.mul_assoc (A _),neg_add_rev]
  abel

def Connected.horizontal (h : p.Connected a b) (hp : IsUnit P.det) (nt : T.Natural) :
    p.Horizontal (a.differential P) (b.differential Q) where
  middle := h.c.differential p.U
  sub D := by
    rw [tensorConnection T nt hp,h.c.horizontal,parallel_square h.inclusion,
      Matrix.neg_mul,Matrix.mul_assoc,p.compIn]
  quotient D := by
    rw [h.c.horizontal,b.horizontal,parallel_square h.projection,
      Matrix.neg_mul,Matrix.mul_assoc,p.compOut]

end Diagram
end Realization
end Periods
