import Periods.LocalDegree

/-! # Transport for a general connected algebraic subgroup

This part of the proof does not assume a Mumford–Tate identification.
The group can vary with the approximation. All the estimates use its
degree bound and the fixed image chart. -/
noncomputable section
open Filter Topology NormedSpace Module
open scoped Matrix.Norms.Operator
namespace Periods.Transport.LogChart
open MatrixLocus PolynomialSpace Jets

variable {m : Type} [Fintype m] [DecidableEq m]
  {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  {Φ : B → Sq m} {x : B} {D : B →L[ℂ] Sq m}
  {J : Subgroup (End ℂ (m → ℂ))ˣ} {g : (End ℂ (m → ℂ))ˣ}
  {c : Image Φ x} {graph : Equations} {d : ℕ}

local notation "AutV" => (End ℂ (m → ℂ))ˣ

theorem value_mul (g h : AutV) : value (g*h) = value g * value h :=
  LinearMap.toMatrix'_mul _ _

theorem value_mem (h : g ∈ J) : ∀ f ∈ groupRelations J, atMatrix (value g) f = 0 :=
  fun _ hf => MatrixLocus.mem.mp hf _ ⟨g,h,rfl⟩

theorem translation (h : g ∈ J) {A : Sq m}
    (hA : ∀ f ∈ groupRelations J, atMatrix A f = 0) :
    ∀ f ∈ groupRelations J, atMatrix (value g * A) f = 0 := by
  intro f hf
  rw [← eval_left]
  apply hA
  apply MatrixLocus.mem.mpr
  rintro _ ⟨b,hb,rfl⟩
  rw [eval_left]
  exact (value_mul g b) ▸ value_mem (J.mul_mem h hb) f hf

theorem stable_group {V : Sq m} (h : V ∈ tangent (groupRelations J))
    {f : Pol m} (hf : f ∈ groupRelations J) : field V f ∈ groupRelations J := by
  apply MatrixLocus.mem.mpr
  rintro _ ⟨a,ha,rfl⟩
  refine translate_tangent h ?_ hf
  intro p hp
  apply MatrixLocus.mem.mpr
  rintro _ ⟨b,hb,rfl⟩
  rw [eval_right]
  exact (value_mul b a) ▸ value_mem (J.mul_mem hb ha) p hp

theorem group_exp {A : Sq m} (h : A ∈ tangent (groupRelations J)) :
    ∀ f ∈ groupRelations J, atMatrix (exp A) f = 0 := by
  have van (n : ℕ) (f : Pol m) (hf : f ∈ groupRelations J) :
      iteratedDeriv n (curve A f) 0 = 0 := by
    induction n generalizing f with
    | zero =>
      rw [iteratedDeriv_zero]
      simp only [curve,zero_smul,exp_zero]
      simpa [value] using value_mem J.one_mem f hf
    | succ n ih =>
      rw [iteratedDeriv_succ',curve_deriv]
      exact ih _ (stable_group h hf)
  intro f hf
  have ha : ∀ z, AnalyticAt ℂ (curve A f) z := fun z => (entire A f).analyticAt z
  have hv : analyticOrderAt (curve A f) 0 = ⊤ := by
    have all (n : ℕ) : (n : ℕ∞) ≤ analyticOrderAt (curve A f) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha 0)).mpr
        (fun i _ => van i f hf)
    by_contra hd
    obtain ⟨n,hn⟩ := ENat.ne_top_iff_exists.mp hd
    have hh := all (n+1)
    rw [← hn] at hh
    exact (Nat.not_succ_le_self n) (by exact_mod_cast hh)
  have e := (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero _ ha).mp hv
  simpa [curve] using congrFun e 1

/-- Membership in the local left-translated image, in ambient
coordinates at the identity. -/
def Receives (c : Image Φ x) (J : Subgroup AutV) (g : AutV) : Prop :=
  ∀ᶠ A in 𝓝 (1 : Sq m), (∀ f ∈ groupRelations J, atMatrix A f = 0) →
    Φ (c.r (value g * A)) = value g * A

theorem AnalyticData.receives (p : AnalyticData c J g graph)
    (van : ∀ i, graph.specialized (dimension (groupRelations J)) p.equations.ev i = 0) :
    Receives c J g := by
  have cont : ContinuousAt (fun A => value g * A) (1 : Sq m) := by fun_prop
  have t := cont.tendsto
  rw [mul_one] at t
  filter_upwards [p.taylor,t.eventually p.image] with A ht hi hA
  apply hi
  intro i
  rw [← Matrix.mul_assoc,inverse,Matrix.one_mul]
  exact zero_of_taylor ((p.equations.restrict i).trans (van i)) (ht hA i)

/-- At the original point, as an inclusion on all sufficiently near
elements of the group, with its rank consequence. -/
def AtIdentity (c : Image Φ x) (J : Subgroup AutV) : Prop :=
  ∀ᶠ A in 𝓝 (1 : Sq m), A ∈ value '' (J : Set AutV) → Φ (c.r A) = A

theorem back (rec : Receives c J g) (car : Carlson) (hg : g ∈ J)
    (gen : LocalDegree (groupRelations J) d)
    (small : c.Short d (value g)) (dΦ : HasFDerivAt Φ D x) :
    AtIdentity c J ∧ tangent (groupRelations J) ≤ D.toLinearMap.range := by
  obtain ⟨Z,he,hZ,hb⟩ := small
  let L := tangent (groupRelations J)
  let a := c.chart L
  have hz : Z ∈ L := LocalDegree.logarithm car gen he hb hg
  have inside : Z ∈ a.U := by
    change Image.proj L Z ∈ Metric.ball (0 : Sq m) c.radius
    rw [Image.fixed hz,Metric.mem_ball,dist_zero_right]
    exact hZ
  have atZ : Image.ψ L Z = value g := by
    unfold Image.ψ
    rw [Function.comp_apply, Image.fixed hz,he]
  have t := (Image.analytic L Z).continuousAt.tendsto
  rw [atZ] at t
  have cont : ContinuousAt (fun A => value g⁻¹ * A) (value g) := by fun_prop
  have u := cont.tendsto
  rw [inverse] at u
  have germ : Φ ∘ a.lift =ᶠ[𝓝 Z] a.ψ := by
    filter_upwards [(u.comp t).eventually rec] with w hw
    have h := hw (translation (J.inv_mem hg) (group_exp
      (J := J) (Image.proj_mem L w)))
    have e : value g * value g⁻¹ = 1 := by
      simpa using inverse g⁻¹
    simp only [Function.comp_apply,← Matrix.mul_assoc,e,Matrix.one_mul] at h
    exact h
  obtain ⟨eq,inc⟩ := return_to_identity Φ a.ψ a.lift a.U a.connected a.neighborhood
    inside a.residual germ (by rw [a.base]; exact dΦ) a.dr a.dψ
  change (Image.proj L).toLinearMap.range ≤ D.toLinearMap.range at inc
  rw [Image.proj_range] at inc
  refine ⟨?_,inc⟩
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp eq
  filter_upwards [short d r hr] with A hA ha
  obtain ⟨b,hb,rfl⟩ := ha
  obtain ⟨W,ew,hw,hsmall⟩ := hA
  have mem : W ∈ L := LocalDegree.logarithm car gen ew hsmall hb
  have e : Φ (c.r (Image.ψ L W)) = Image.ψ L W :=
    h (show W ∈ Metric.ball (0 : Sq m) r by simpa using hw)
  simpa only [Image.ψ,Function.comp_apply,Image.fixed mem,ew] using e

end Periods.Transport.LogChart
