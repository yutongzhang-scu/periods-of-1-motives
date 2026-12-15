import Periods.MarkedPeriods

/-! # Analytic graph descent from single-fiber diagrams

This proof uses two separately marked comparisons with their own
tuples of definition. The intermediate comparison is used only as
a pointwise isomorphism. Its derivative and its variation do not
occur among the hypotheses.
-/
noncomputable section
open Matrix Filter Topology
namespace Periods.Realization.Affine
open Branch
variable {F : Ground} {m r j n : Type}
  [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]
  {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}
  (f : Diagram F T L Q j) {large : Fibers F r} {small : Fibers F n}

/-- Exactness and naturality at each embedding, with the two de Rham
matrices obtained by base change. The Betti bases are arbitrary. -/
def AtEmbeddings (large : Fibers F r) (small : Fibers F n) : Prop :=
  ∀ (e : F →+* ℂ) (A : Sq r) (G : Sq n), A ∈ large e → G ∈ small e →
    ∃ (H : Sq j) (c : Matrix r j ℚ) (d : Matrix n j ℚ),
      Function.Injective c.mulVecLin ∧ A * betti c = f.a.map e * H ∧ G * betti d = f.t.map e * H

variable (C : Marked F T.matrix large) (G : Marked F Q small)
  {e : Matrix j r F} (he : e * f.a = 1)
  {p : Parameters F} {D : AmbientDer} (a : Arc p D)
  (s : C.I → p.index) (t : G.I → p.index)
  (u : r → r → p.index) (v : n → r → p.index)
  (hs : ∀ i, p.b (s i) = C.coeff i)
  (ht : ∀ i, p.b (t i) = G.coeff i)
  (hu : ∀ i k, p.b (u i k) = (f.a * e) i k)
  (hv : ∀ i k, p.b (v i k) = (f.t * e) i k)

omit [DecidableEq m] in
include he in
theorem graph_at (functorial : AtEmbeddings f large small)
    (ι : F →+* ℂ) (A : Sq r) (B : Sq n) (ha : A ∈ large ι) (hb : B ∈ small ι) :
    ∃ (c : Matrix r j ℚ) (d : Matrix n j ℚ), Function.Injective c.mulVecLin ∧
      GraphAt A B ((f.a * e).map ι) ((f.t * e).map ι) c d := by
  obtain ⟨H,c,d,hc,h₁,h₂⟩ := functorial ι A B ha hb
  have eq : e.map ι * (A * betti c) = H := by
    rw [h₁,← Matrix.mul_assoc,← Matrix.map_mul,he,Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.one_mul]
  refine ⟨c,d,hc,?_,?_⟩
  · rw [Matrix.map_mul,Matrix.mul_assoc,eq,h₁]
  · rw [Matrix.map_mul,Matrix.mul_assoc,eq,h₂]

omit [DecidableEq m] in
include he hs ht hu hv in
theorem local_graph (functorial : AtEmbeddings f large small) :
    (fun z => a.read v z * C.onArc a s z * betti f.b) =ᶠ[𝓝 0]
      fun z => G.onArc a t z * betti f.q := by
  have an : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i k, AnalyticAt ℂ (fun y => C.onArc a s y i k) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      (C.arc_analytic a s hs i k).eventually_analyticAt
  have gn : ∀ᶠ z in 𝓝 (0:ℂ), ∀ i k, AnalyticAt ℂ (fun y => G.onArc a t y i k) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      (G.arc_analytic a t ht i k).eventually_analyticAt
  obtain ⟨U,op,conn,hx,w,locus,analytic⟩ := a.open_near
    ((an.and gn).and ((C.arc_recognized a s hs).and (G.arc_recognized a t ht)))
  have ac : Hol U (C.onArc a s) := fun i k z hz => (w z hz).1.1 i k
  have gc : Hol U (G.onArc a t) := fun i k z hz => (w z hz).1.2 i k
  have fib : ∀ z, Outside U a.bad z → ∃ (c : Matrix r j ℚ) (d : Matrix n j ℚ),
      Function.Injective c.mulVecLin ∧ GraphAt (C.onArc a s z) (G.onArc a t z)
        (a.read u z) (a.read v z) c d := by
    intro z hz
    obtain ⟨ι,hι⟩ := a.at_generic locus hz
    rw [a.read_fiber hu hι,a.read_fiber hv hι]
    exact graph_at f he functorial ι _ _ ((w z hz.1).2.1 ι hι) ((w z hz.1).2.2 ι hι)
  exact (op.eventually_mem hx).mono (fun z hz =>
    aligned_graph f op conn hx a.bad (a.hol analytic) a.good ac gc
      (a.read_hol analytic u) (a.read_hol analytic v) (C.arc_base a s hs)
      (G.arc_base a t ht) (a.read_base hu) (a.read_base hv) fib z hz)

omit [DecidableEq m] in
include a he hs ht hu hv in
theorem local_derivative (functorial : AtEmbeddings f large small) :
    (δ (deRham (f.t * e)) D * T.matrix + deRham (f.t * e) * C.change (restrictDer F D)) *
      betti f.b = G.change (restrictDer F D) * betti f.q := by
  have h := (((a.read_velocity hv).mul (C.arc_velocity a s hs)).mul
      (Velocity.const (betti f.b))).unique
      ((G.arc_velocity a t ht).mul (Velocity.const (betti f.q)))
      (local_graph f C G he a s t u v hs ht hu hv functorial)
  simpa only [C.arc_base a s hs,a.read_base hv,Matrix.mul_zero,add_zero] using h

def ArcsExist (F : Ground) : Prop := ∀ (p : Parameters F) (D : AmbientDer), Nonempty (Arc p D)

variable [FinTrdeg ℚ F]

omit [DecidableEq m] in
include he in
theorem common_derivative (arcs : ArcsExist F) (functorial : AtEmbeddings f large small)
    (D : AmbientDer) :
    (δ (deRham (f.t * e)) D * T.matrix + deRham (f.t * e) * C.change (restrictDer F D)) *
      betti f.b = G.change (restrictDer F D) * betti f.q := by
  let w : C.I ⊕ G.I ⊕ (r × r) ⊕ (n × r) → F :=
    Sum.elim C.coeff (Sum.elim G.coeff (Sum.elim (fun x => (f.a * e) x.1 x.2)
      (fun x => (f.t * e) x.1 x.2)))
  obtain ⟨p,i,h⟩ := parameters w
  obtain ⟨a⟩ := arcs p D
  exact local_derivative f C G he a (fun z => i (.inl z)) (fun z => i (.inr (.inl z)))
    (fun x y => i (.inr (.inr (.inl (x,y))))) (fun x y => i (.inr (.inr (.inr (x,y)))))
    (fun _ => h _) (fun _ => h _) (fun _ _ => h _) (fun _ _ => h _) functorial

theorem descend (arcs : ArcsExist F) (functorial : AtEmbeddings f large small)
    (hp : IsUnit P.det) (a : Differential F m)
    (tensor : ∀ D, C.change (restrictDer F D) = tensorChange T (a (restrictDer F D)))
    (inc : L ≤ (theta F P a).range) :
    f.onQuot.range ≤ (theta F Q G.change).range := by
  obtain ⟨e,he⟩ := retract f.a f.mono
  refine f.graph_descend (R := f.t * e) (by rw [Matrix.mul_assoc,he,Matrix.mul_one]) ?_ hp inc
  intro D
  rw [← tensor]
  exact common_derivative f C G he arcs functorial D

end Periods.Realization.Affine
