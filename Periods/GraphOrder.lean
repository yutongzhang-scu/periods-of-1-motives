import Periods.IntersectionJets

/-! # Specialization of a common system of graph equations
A Noetherian coefficient ring controls every specialisation at once.
The uniform bound may then be used at every scale and auxiliary degree. -/
noncomputable section
open Module MvPowerSeries
namespace Periods.Transport.Jets

structure Equations where
  R : Type
  [ring : CommRing R]
  [noetherian : IsNoetherianRing R]
  ι : Type
  system : ∀ m : ℕ, ι → MvPowerSeries (Fin m) R

attribute [instance] Equations.ring Equations.noetherian

namespace Equations
variable (g : Equations)
def specialized (m : ℕ) (ev : g.R →+* ℂ) (i : g.ι) : Series m :=
  MvPowerSeries.map ev (g.system m i)

def layer (m k : ℕ) : Set g.R :=
  {a | ∃ (i : g.ι) (d : Multi m), d.degree = k ∧ coeff d (g.system m i) = a}

theorem uniform_dim (m : ℕ) :
    ∃ u : ℕ, ∀ ev : g.R →+* ℂ, (∃ i, g.specialized m ev i ≠ 0) →
      ∃ i, (g.specialized m ev i).order ≤ (u : ℕ∞) := by
  obtain ⟨u,hu⟩ := uniform_order (g.layer m)
  refine ⟨u, ?_⟩
  rintro ev ⟨i,hi⟩
  have e : ∃ j, ¬g.layer m j ⊆ RingHom.ker ev := by
    obtain ⟨d, hd⟩ := Function.ne_iff.mp hi
    refine ⟨d.degree, fun h => hd ?_⟩
    exact h ⟨i,d,rfl,rfl⟩
  obtain ⟨j,hj,h⟩ := hu _ e
  obtain ⟨a,⟨l,d,rfl,rfl⟩,bad⟩ := Set.not_subset.mp h
  have hd : coeff d (g.specialized m ev l) ≠ 0 := bad
  exact ⟨l, (order_le hd).trans (by exact_mod_cast hj)⟩

def bound (N : ℕ) : ℕ :=
  (Finset.range (N+1)).sup fun m => (g.uniform_dim m).choose

theorem uniform {N m : ℕ} (hm : m ≤ N) (ev : g.R →+* ℂ)
    (h : ∃ i, g.specialized m ev i ≠ 0) :
    ∃ i, (g.specialized m ev i).order ≤ (g.bound N : ℕ∞) := by
  obtain ⟨i,hi⟩ := (g.uniform_dim m).choose_spec ev h
  have le : (g.uniform_dim m).choose ≤ g.bound N :=
    Finset.le_sup (f := fun k => (g.uniform_dim k).choose) (Finset.mem_range.mpr (by omega))
  exact ⟨i, hi.trans (by exact_mod_cast le)⟩

end Equations

/-- In dimension zero all series are constants. -/
theorem positive_dim {m : ℕ} (f : Series m) (zero : coeff 0 f = 0) (h : f ≠ 0) : 1 ≤ m := by
  by_contra hm
  have e : m = 0 := by omega
  subst m
  apply h
  ext a
  have eq : a = 0 := by ext i; exact Fin.elim0 i
  rw [eq, zero, map_zero]

/-- A compatible local representation of the ideal of intersection. -/
structure Restricted (g : Equations) (Q : Type) [AddCommGroup Q] [Module ℂ Q]
    (F : ℕ → Submodule ℂ Q) (m n : ℕ) where
  ev : g.R →+* ℂ
  base : ∀ i, coeff 0 (g.specialized m ev i) = 0
  nonzero : ∃ i, g.specialized m ev i ≠ 0
  jet : ∀ j, Q →ₗ[ℂ] Jet m j
  pullback : ∀ j, 1 ≤ j → j ≤ n → ∀ a : Q,
    ∀ b ∈ Ideal.span (Set.range (g.specialized m ev)), jet j a + read m j b = 0 → a ∈ F j

theorem Restricted.truncations {g : Equations} {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {F : ℕ → Submodule ℂ Q} {m n N : ℕ} (t : Restricted g Q F m n) (hm : m ≤ N) :
    1 ≤ m ∧ ∀ j, 1 ≤ j → j ≤ n → Nonempty (Truncation Q (F j) m j (g.bound N)) := by
  obtain ⟨i,hi⟩ := t.nonzero
  have pos := positive_dim _ (t.base i) hi
  refine ⟨pos, ?_⟩
  intro j hj hn
  obtain ⟨l,hl⟩ := g.uniform hm t.ev t.nonzero
  let data : Intersection Q (F j) m j (g.specialized m t.ev l) :=
    ⟨t.jet j, Ideal.span (Set.range (g.specialized m t.ev)), Ideal.subset_span ⟨l,rfl⟩,
      t.pullback j hj hn⟩
  exact ⟨truncate data pos hl⟩

end Periods.Transport.Jets
