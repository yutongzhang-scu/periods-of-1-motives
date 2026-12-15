import Periods.GraphDescent

/-! # A countable family of graphs

At any one embedding a comparison of the intermediate object exists.
Only the large and small objects need a holomorphic variation. The
graph is first recovered using countability and then aligned with the
original marking by a single change of columns at the base point.
-/
noncomputable section
open Matrix Filter Topology
namespace Periods.Realization.Branch
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {x : B} {U : Set B} {m n r j : Type}
  [Fintype m] [DecidableEq m] [Fintype r] [DecidableEq r]
  [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]

def Choices (r j n : Type) [Fintype j] :=
  {p : Matrix r j ℚ × Matrix n j ℚ // Function.Injective p.1.mulVecLin}

omit [DecidableEq r] [DecidableEq j] [DecidableEq n] in
theorem choices_countable : Countable (Choices r j n) := by
  let : Countable (Matrix r j ℚ) := inferInstanceAs (Countable (r → j → ℚ))
  let : Countable (Matrix n j ℚ) := inferInstanceAs (Countable (n → j → ℚ))
  unfold Choices
  infer_instance

variable {A : B → Sq r} {G : B → Sq n} {E : B → Sq r} {R : B → Matrix n r ℂ}
  {σ : Type} [Countable σ] [BaireSpace B]

def GraphAt (A : Sq r) (G : Sq n) (E : Sq r) (R : Matrix n r ℂ)
    (c : Matrix r j ℚ) (d : Matrix n j ℚ) : Prop :=
  A * betti c = E * (A * betti c) ∧ G * betti d = R * (A * betti c)

omit [DecidableEq r] [DecidableEq n] [DecidableEq j] in
theorem shared_graph (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (bad : σ → B → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (bad i) U)
    (good : ∀ i, bad i x ≠ 0)
    (ac : Hol U A) (gc : Hol U G) (ec : Hol U E) (rc : Hol U R)
    (fibers : ∀ z, Outside U bad z → ∃ (c : Matrix r j ℚ) (d : Matrix n j ℚ),
      Function.Injective c.mulVecLin ∧ GraphAt (A z) (G z) (E z) (R z) c d) :
    ∃ (c : Matrix r j ℚ) (d : Matrix n j ℚ), Function.Injective c.mulVecLin ∧
      ∀ z ∈ U, GraphAt (A z) (G z) (E z) (R z) c d := by
  let : Countable (Choices r j n) := choices_countable
  let f (p : Choices r j n) (i : (r × j) ⊕ (n × j)) (z : B) : ℂ :=
    Sum.elim (fun ij : r × j =>
      (A z * betti p.val.1) ij.1 ij.2 - (E z * (A z * betti p.val.1)) ij.1 ij.2)
      (fun ij : n × j =>
      (G z * betti p.val.2) ij.1 ij.2 - (R z * (A z * betti p.val.1)) ij.1 ij.2) i
  have hol (p : Choices r j n) (i) : AnalyticOnNhd ℂ (f p i) U := by
    have u := ac.mul (Hol.const U (betti p.val.1))
    cases i with
    | inl a => exact (u a.1 a.2).sub (ec.mul u _ _)
    | inr a => exact (gc.mul (Hol.const U (betti p.val.2)) a.1 a.2).sub (rc.mul u _ _)
  obtain ⟨p,h⟩ := common_choice ho hc hx bad ha good f hol (by
    intro z hz
    obtain ⟨c,d,hi,h₁,h₂⟩ := fibers z hz
    refine ⟨⟨(c,d),hi⟩,fun i => ?_⟩
    cases i with
    | inl a => exact sub_eq_zero.mpr (congrArg (fun M : Matrix r j ℂ => M a.1 a.2) h₁)
    | inr a => exact sub_eq_zero.mpr (congrArg (fun M : Matrix n j ℂ => M a.1 a.2) h₂))
  exact ⟨p.val.1,p.val.2,p.property,fun z hz =>
    ⟨Matrix.ext (fun i l => sub_eq_zero.mp (h (.inl (i,l)) z hz)),
      Matrix.ext (fun i l => sub_eq_zero.mp (h (.inr (i,l)) z hz))⟩⟩

variable {F : Ground} {P : Sq m} {T : Tensor P r} {L : Submodule ℂ (Sq m)} {Q : Sq n}
  (p : Diagram F T L Q j)

omit [DecidableEq m] in
theorem aligned_graph {e : Matrix j r F}
    (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (bad : σ → B → ℂ) (ha : ∀ i, AnalyticOnNhd ℂ (bad i) U)
    (good : ∀ i, bad i x ≠ 0)
    (ac : Hol U A) (gc : Hol U G) (ec : Hol U E) (rc : Hol U R)
    (baseA : A x = T.matrix) (baseG : G x = Q)
    (baseE : E x = deRham (p.a * e)) (baseR : R x = deRham (p.t * e))
    (fibers : ∀ z, Outside U bad z → ∃ (c : Matrix r j ℚ) (d : Matrix n j ℚ),
      Function.Injective c.mulVecLin ∧ GraphAt (A z) (G z) (E z) (R z) c d) :
    ∀ z ∈ U, R z * A z * betti p.b = G z * betti p.q := by
  obtain ⟨c,d,mono,h⟩ := shared_graph ho hc hx bad ha good ac gc ec rc fibers
  have q := h x hx
  rw [baseA,baseG,baseE,baseR] at q
  obtain ⟨Y,hc,hd⟩ := p.columns mono q.1 q.2
  intro z hz
  rw [← hc,← hd,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (R z) (A z),← (h z hz).2]

end Periods.Realization.Branch
