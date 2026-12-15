import Periods.JetMultipliers
import Mathlib.RingTheory.Ideal.Maps

/-! # Pullback of local equations of J to the source

The ambient formal local algebra maps to the smooth group chart and to
the source chart. The equations for J generate the kernel of the former
map. A graph equation lifted to the ambient algebra vanishes on the
image of the latter. Both maps are centered at the identity.
-/
noncomputable section
open Module MvPowerSeries
namespace Periods.Transport.Jets

structure LocalChart (g : Equations) (Q : Type) [AddCommGroup Q] [Module ℂ Q]
    (F : ℕ → Submodule ℂ Q) (m n : ℕ) where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℂ R]
  l : ℕ
  ι : Type
  group : R →ₐ[ℂ] Series m
  source : R →ₐ[ℂ] Series l
  representative : Q →ₗ[ℂ] R
  gen : ι → R
  ideal : RingHom.ker group = Ideal.span (Set.range gen)
  retract : Series m →ₐ[ℂ] R
  right : ∀ f, group (retract f) = f
  centered : ∀ j, ∀ f : Series m, (j : ℕ∞) ≤ f.order →
    (j : ℕ∞) ≤ (source (retract f)).order
  ev : g.R →+* ℂ
  base : ∀ i, coeff 0 (g.specialized m ev i) = 0
  graph : g.ι → R
  image : ∀ i, source (graph i) = 0
  restrict : ∀ i, group (graph i) = g.specialized m ev i
  detects : ∃ i, g.specialized m ev i ≠ 0
  flag : ∀ j, 1 ≤ j → j ≤ n → F j = vanishing j source gen representative

attribute [instance] LocalChart.ring LocalChart.alg
namespace LocalChart
variable {g : Equations} {Q : Type} [AddCommGroup Q] [Module ℂ Q]
    {F : ℕ → Submodule ℂ Q} {m n : ℕ} (p : LocalChart g Q F m n)

theorem lift {b : Series m}
    (hb : b ∈ Ideal.span (Set.range (g.specialized m p.ev))) :
    ∃ c, p.group c = b ∧ p.source c = 0 := by
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨p.graph i, p.restrict i, p.image i⟩
  | zero => exact ⟨0,map_zero _,map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨u,hu,hu'⟩ := ha
    obtain ⟨v,hv,hv'⟩ := hb
    exact ⟨u+v, by rw [map_add,hu,hv], by rw [map_add,hu',hv',add_zero]⟩
  | smul a b _ ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    exact ⟨p.retract a * c, by rw [map_mul,p.right,hc,smul_eq_mul],
      by rw [map_mul,hc',mul_zero]⟩

theorem pullback (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) (a : Q)
    (b : Series m) (hb : b ∈ Ideal.span (Set.range (g.specialized m p.ev)))
    (h : read m j (p.group (p.representative a)) + read m j b = 0) :
    a ∈ F j := by
  obtain ⟨c,hc,hc'⟩ := p.lift hb
  let z := p.representative a + c
  have high : (j : ℕ∞) ≤ (p.group z).order := by
    apply order_ge
    simpa only [z, map_add, hc] using h
  have e := read_zero (p.centered j _ high)
  let u := z - p.retract (p.group z)
  have hu : u ∈ Ideal.span (Set.range p.gen) := by
    rw [← p.ideal, RingHom.mem_ker, show u = z - p.retract (p.group z) from rfl,
      map_sub,p.right,sub_self]
  have hu' := multiples (j := j) p.source p.gen hu
  have : read p.l j (p.source u) = read p.l j (p.source (p.representative a)) := by
    unfold u
    rw [map_sub,map_sub,e,sub_zero]
    simp [z,hc']
  rw [this] at hu'
  rw [p.flag j hj hn]
  exact hu'

def restricted : Restricted g Q F m n where
  ev := p.ev
  base := p.base
  nonzero := p.detects
  jet j := (read m j).comp (p.group.toLinearMap.comp p.representative)
  pullback := p.pullback

end LocalChart
end Periods.Transport.Jets
