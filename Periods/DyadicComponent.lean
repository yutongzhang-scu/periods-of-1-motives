import Periods.OrbitFrame

/-! # Rational matching at generic points of one component

After passing to connected level, (A3) in Betti coordinates says that
the rational polynomial equations of the arithmetic orbit and of the
generic Mumford–Tate group agree. This determines the complex group
independently of the chosen generic fiber. -/
noncomputable section
open Filter Topology Module
namespace Periods.Orbit
open HodgeWords MatrixLocus Transport
variable {m Γ ι : Type} [Fintype m] [DecidableEq m]
  {G : Γ → Matrix m m ℚ_[2]} {Y Z : ι → Sq m}

theorem Matching.le (h : Matching Y G) (k : Matching Z G) :
    closureIdeal Y ≤ closureIdeal Z := by
  intro f hf
  let d := f.totalDegree
  have inc : piece Y d ≤ (closureIdeal Z).restrictScalars ℂ := by
    rw [← descent]
    apply Submodule.span_le.mpr
    intro v hv
    choose a ha using hv.2
    let u := poly d (fun i : Exps m d => a i.val)
    have eq : MvPolynomial.map (algebraMap ℚ ℂ) u = v := by
      simp only [u,poly_map,ha]
      exact reconstruct v ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp hv.1.2)
    have hy : MvPolynomial.map (algebraMap ℚ ℂ) u ∈ closureIdeal Y := eq.symm ▸
      (show v ∈ closureIdeal Y from hv.1.1)
    have hz := (k u).mp ((h u).mpr hy)
    rw [eq] at hz
    exact hz
  exact inc (show f ∈ piece Y d from ⟨hf,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr le_rfl⟩)

theorem Matching.group_eq (h : Matching Y G) (k : Matching Z G) :
    markedGroup Y = markedGroup Z := by
  have e := le_antisymm (h.le k) (k.le h)
  ext g
  rw [marked_mem,marked_mem]
  unfold satisfies
  rw [e]

/-- No chosen complex algebraic group is part of a component. -/
structure Component (B : Type) (Y : B → ι → Sq m) where
  Γ : Type
  G : Γ → Matrix m m ℚ_[2]
  generic : Set B
  fiber : B
  origin : fiber ∈ generic
  indices : ∀ z ∈ generic, ∀ a, Y z a * Y z a = -Y z a

namespace Component
variable {B : Type} {A : B → ι → Sq m} (p : Component B A)

def A3 : Prop := ∀ z ∈ p.generic, Matching (A z) p.G

def J := markedGroup (A p.fiber)

theorem marked : IsMarked p.J (A p.fiber) :=
  ⟨rfl,p.indices p.fiber p.origin⟩

theorem generic_marking (mt : p.A3) {z : B} (hz : z ∈ p.generic) :
    IsMarked p.J (A z) :=
  ⟨(mt _ p.origin).group_eq (mt z hz),p.indices z hz⟩

theorem frequently [TopologicalSpace B] (mt : p.A3) (y : B)
    (dense : ∃ᶠ z in 𝓝 y, z ∈ p.generic) :
    ∃ᶠ z in 𝓝 y, IsMarked p.J (A z) :=
  dense.mono fun _ hz => p.generic_marking mt hz

theorem small_equations (mt : p.A3) {b : ℝ} (hb : 1 ≤ b) {d : ℕ}
    (rows : Packet.OrbitRows p.G d b) :
    ∃ (n : ℕ) (v : Fin n → Exps m d → ℤ),
      (∀ i a, ‖v i a‖ ≤ cost (Fintype.card (Exps m d)) b) ∧
      LinearIndependent ℂ (fun i => integralPoly (v i)) ∧
      Submodule.span ℂ (Set.range (fun i => integralPoly (v i))) =
        (groupRelations p.J).restrictScalars ℂ ⊓ MvPolynomial.restrictTotalDegree _ ℂ d := by
  rw [p.marked.relations]
  exact equation_basis (mt _ p.origin) rows.M rows.span hb rows.small

end Component
end Periods.Orbit
