import Periods.LocalSubobject

/-! # Constructing the comparison marking of a subquotient

Let C be a marked comparison for the ambient word. Choose a rational
section s of the Betti quotient and a de Rham retraction e of the
inclusion. Then the product (t e) C (b s) is an analytic comparison
of the quotient. Its membership in the Betti orbit at each nearby
embedding is proved from the local subobject theorem.
-/
noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Affine
open Branch

variable {F : Ground} {m r j n : Type}
    [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r] [Fintype j] [DecidableEq j]
    [Fintype n] [DecidableEq n] {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)}
    {Q : Sq n} (f : Diagram F T L Q j) {large : Fibers F r}
    {target : (F →+* ℂ) → Sq n}
    (C : Marked F T.matrix large)

theorem open_units {ι : Type} [Fintype ι] {x : ι → ℂ} {A : (ι → ℂ) → Sq r}
    (an : At A x) (u : IsUnit (A x).det) : ∀ᶠ y in 𝓝 x, IsUnit (A y).det := by
  have t : ContinuousAt (fun y => (A y).det) x :=
    continuous_id.matrix_det.continuousAt.comp an.matrix.continuousAt
  exact (t.eventually_ne u.ne_zero).mono fun _ h => isUnit_iff_ne_zero.mpr h

variable {p : Parameters F}
    (w : C.I → p.index) (u : r → r → p.index) (v : n → r → p.index)
    {e : Matrix j r F} {s : Matrix j n ℚ} (he : e*f.a = 1) (hs : f.q*s = 1)
    (hw : ∀ i, p.b (w i) = C.coeff i)
    (hu : ∀ i k, p.b (u i k) = (f.a * e) i k)
    (hv : ∀ i k, p.b (v i k) = (f.t * e) i k)

omit [DecidableEq m] in
include C he hs hw hu hv in
theorem construct_at
    (nat : AtEmbeddings f large (fun ι => {B | Rebase (target ι) B})) :
    Nonempty (Marked F Q (fun ι => {B | Rebase (target ι) B})) := by
  let x := asComplex p.b
  let select : (p.index → ℂ) → C.I → ℂ := fun y i => y (w i)
  let A := C.C ∘ select
  let R := pick v
  let H := pick u
  let G := fun y => R y * A y * betti (f.b*s)
  have sx : select x = asComplex C.coeff := by
    funext i
    change (p.b (w i) : ℂ) = _
    rw [hw]; rfl
  have ax : A x = T.matrix := by rw [show A x = C.C (select x) from rfl,sx,C.base]
  have rx : R x = deRham (f.t*e) := pick_base hv
  have hx : H x = deRham (f.a*e) := pick_base hu
  have ext : f.t * e * f.a = f.t := by rw [Matrix.mul_assoc,he,Matrix.mul_one]
  have gx : G x = Q := by
    unfold G
    rw [ax,rx,bmul,← Matrix.mul_assoc,f.composite ext,Matrix.mul_assoc,← bmul,hs,bone,
      Matrix.mul_one]
  have an : AnalyticAt ℂ select x := AnalyticAt.pi (f := fun i (y : p.index → ℂ) => y (w i))
    fun i => (ContinuousLinearMap.proj (w i) : (p.index → ℂ) →L[ℂ] ℂ).analyticAt _
  have aa : At A x := by
    intro i k
    have h : AnalyticAt ℂ (fun y => C.C y i k) (select x) := by rw [sx]; exact C.analytic i k
    exact h.comp an
  have ga : At G x := product_entries (A := fun y => R y * A y)
    (G := fun _ => betti (f.b*s)) (product_entries (pick_analytic v x) aa)
      (fun _ _ => analyticAt_const)
  have au : IsUnit (A x).det := by rw [ax]; exact T.unit
  have gu : IsUnit (G x).det := by rw [gx]; exact f.iso
  have fib : ∀ᶠ y in 𝓝 x, ∀ ι, p.atField ι = y → ∃ c : Matrix r j ℚ,
      ∃ d : Matrix n j ℚ, Function.Injective c.mulVecLin ∧
        GraphAt (A y) (target ι) (H y) (R y) c d := by
    have t := an.continuousAt.tendsto
    rw [sx] at t
    filter_upwards [t.eventually C.recognized] with y hy ι hι
    have m : A y ∈ large ι := hy ι fun i => by
      rw [← hw]
      exact congrFun hι (w i)
    rw [show H y = _ from pick_emb hu hι,show R y = _ from pick_emb hv hι]
    exact graph_at f he nat ι _ _ m (Rebase.refl _)
  have sub : ∀ᶠ y in 𝓝 x, ∀ ι, p.atField ι = y →
      A y * betti f.b = H y * (A y * betti f.b) := by
    apply nearby_subobject (a := deRham f.a) (e := deRham e) aa (pick_analytic u x)
      au (hx.trans (dmul _ _))
    · rw [ax,pick_base hu,f.compIn,← Matrix.mul_assoc,← dmul,Matrix.mul_assoc,he,Matrix.mul_one]
    · filter_upwards [fib] with y hy ι hι
      obtain ⟨c,_,hc,g⟩ := hy ι hι
      exact ⟨c,hc,g.1⟩
  refine ⟨⟨p.index,p.b,G,gx,ga,?_⟩⟩
  filter_upwards [sub,fib,open_units aa au,open_units ga gu] with y h h' i j ι hι
  have hi : p.atField ι = y := funext hι
  obtain ⟨c,d,hc,g⟩ := h' ι hi
  have l := h ι hi
  have hy : H y = f.a.map ι * e.map ι := by
    rw [show H y = _ from pick_emb hu hi,Matrix.map_mul]
  have hsub := g.1
  rw [hy] at l hsub
  exact quotient_frame i hc hsub l g.2 s j

omit [DecidableEq m] in
include C in
theorem construct [FinTrdeg ℚ F] (nat : AtEmbeddings f large (fun ι => {B | Rebase (target ι) B})) :
    Nonempty (Marked F Q (fun ι => {B | Rebase (target ι) B})) := by
  obtain ⟨e,he⟩ := retract f.a f.mono
  obtain ⟨s,hs⟩ := lift f.q f.onto
  let z : C.I ⊕ (r × r) ⊕ (n × r) → F :=
    Sum.elim C.coeff (Sum.elim (fun x => (f.a * e) x.1 x.2) (fun x => (f.t * e) x.1 x.2))
  obtain ⟨p,i,h⟩ := parameters z
  exact construct_at f C (fun z => i (.inl z)) (fun x y => i (.inr (.inl (x,y))))
    (fun x y => i (.inr (.inr (x,y)))) he hs (fun _ => h _) (fun _ _ => h _)
      (fun _ _ => h _) nat

end Periods.Realization.Affine

namespace Periods.Realization.Geometric.Presentation
variable {F : Ground} {M N : Framed F}

theorem marking [FinTrdeg ℚ F] (p : Presentation M N) (h : p.Natural) (C : M.Marking) :
    Nonempty N.Marking :=
  Affine.construct p.maps (p.op.onMarked C) (target := N.comparisonAt) (p.at_embeddings h)

end Periods.Realization.Geometric.Presentation
