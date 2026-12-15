import Periods.RationalColumns
import Periods.ParameterNeighborhood

/-! # Local rational Betti subspaces in a varying comparison

Only the comparison matrix of the large object is extended.
A de Rham projector need not preserve a Betti lattice. We prove
that its image is the comparison of the original rational columns
at every nearby embedding.
-/
noncomputable section
open Filter Topology Matrix
open scoped Matrix.Norms.Operator
namespace Periods.Realization.Affine
open Branch
variable {F : Ground} {r j n : Type}
  [Fintype r] [DecidableEq r] [Fintype j] [DecidableEq j] [Fintype n] [DecidableEq n]
  {p : Parameters F}

theorem nearby_subobject {A H : (p.index → ℂ) → Sq r}
    {a : Matrix r j ℂ} {e : Matrix j r ℂ} {b : Matrix r j ℚ}
    (ha : At A (asComplex p.b)) (hh : At H (asComplex p.b))
    (unit : IsUnit (A (asComplex p.b)).det) (base : H (asComplex p.b) = a*e)
    (incl : A (asComplex p.b) * betti b = H (asComplex p.b) * (A (asComplex p.b) * betti b))
    (fibers : ∀ᶠ y in 𝓝 (asComplex p.b), ∀ ι, p.atField ι = y → ∃ c : Matrix r j ℚ,
      Function.Injective c.mulVecLin ∧ A y * betti c = H y * (A y * betti c)) :
    ∀ᶠ y in 𝓝 (asComplex p.b), ∀ ι, p.atField ι = y →
      A y * betti b = H y * (A y * betti b) := by
  have a' : ∀ᶠ y in 𝓝 (asComplex p.b), At A y :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun k => (ha i k).eventually_analyticAt))
  have h' : ∀ᶠ y in 𝓝 (asComplex p.b), At H y :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun k => (hh i k).eventually_analyticAt))
  obtain ⟨E,t,U,bad,op,conn,hx,b0,w,an,hol,good,existsE,allE⟩ :=
    p.neighborhood ((a'.and h').and fibers)
  have ac : Hol U (A ∘ t) := fun i k z hz => ((w z hz).1.1 i k).comp (an z hz)
  have ec : Hol U (H ∘ t) := fun i k z hz => ((w z hz).1.2 i k).comp (an z hz)
  have h := common_subobject (b := b) (a := a) (e := e) op conn hx bad hol good ac ec
    (by rw [Function.comp_apply,b0]; exact unit) (by rw [Function.comp_apply,b0]; exact base)
    (by simp only [Function.comp_apply,b0]; exact incl)
    (fun z hz => by
      obtain ⟨ι,hι⟩ := existsE z hz
      exact (w z hz.1).2 ι hι)
  filter_upwards [allE] with y hy ι he
  obtain ⟨z,hz,rfl⟩ := hy ι he
  exact h z hz

/-- An array of regular coordinates evaluated on the finite tuple. -/
def pick {ι : Type} (u : n → r → ι) (y : ι → ℂ) : Matrix n r ℂ :=
  Matrix.of (fun i j => y (u i j))

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem pick_base {u : n → r → p.index} {M : Matrix n r F}
    (h : ∀ i j, p.b (u i j) = M i j) : pick u (asComplex p.b) = deRham M := by
  ext i j
  change (p.b (u i j) : ℂ) = _
  rw [h]; rfl

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem pick_emb {u : n → r → p.index} {M : Matrix n r F}
    (h : ∀ i j, p.b (u i j) = M i j) {y} {ι} (he : p.atField ι = y) :
    pick u y = M.map ι := by
  subst y
  ext i j
  change ι (p.b (u i j)) = _
  rw [h]; rfl

omit [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] in
theorem pick_analytic {ι : Type} [Fintype ι] (u : n → r → ι) (x : ι → ℂ) (i j) :
    AnalyticAt ℂ (fun y => pick u y i j) x :=
  (ContinuousLinearMap.proj (u i j) : (ι → ℂ) →L[ℂ] ℂ).analyticAt _

omit [Fintype n] [DecidableEq n] [DecidableEq r] [Fintype j] [DecidableEq j] in
theorem product_entries {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {A : B → Matrix n r ℂ} {G : B → Matrix r j ℂ} {x : B}
    (ha : ∀ i k, AnalyticAt ℂ (fun y => A y i k) x)
    (hg : ∀ k l, AnalyticAt ℂ (fun y => G y k l) x) (i l) :
    AnalyticAt ℂ (fun y => (A y * G y) i l) x := by
  classical
  simp only [Matrix.mul_apply]
  suffices ∀ s : Finset r, AnalyticAt ℂ (fun y => ∑ k ∈ s, A y i k * G y k l) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact analyticAt_const
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((ha i k).mul (hg k l)).add ih

end Periods.Realization.Affine
