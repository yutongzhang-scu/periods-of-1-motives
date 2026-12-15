import Periods.HeightCircuit
import Periods.DyadicComponent

/-! # Packet return and arithmetic invariance

The marking has depth floor(ε log₂ K). Its cardinality, the allowance
for a cover, and the packet mass are combined before using a height
estimate. Invariance is checked by the rational equations of the
stabilizer under the same dyadic comparison as for the Lie frame. -/

noncomputable section
open Real MvPolynomial
namespace Periods.Packet
open Arithmetic Orbit

structure Return (K α : ℝ) where
  F : Type
  [base : Field F]
  [number : NumberField F]
  P : Finset (Emb F)
  δ : ℝ
  massBound : δ ≤ mass P
  pos : 0 < δ
  H : ℝ
  hh : 1 ≤ H
  hK : 1 ≤ K
  α₀ : ℝ
  ε : ℝ
  he : 0 ≤ ε
  rank : ℕ
  exponent : ε*(rank:ℝ)^2 < α-α₀
  lifts : Type
  mark : lifts → Matrix (Fin rank) (Fin rank) (ZMod (2^⌊ε * logb 2 K⌋₊))
  degree : ℕ
  orbit : degree ≤ Nat.card (Set.range mark)
  heightMass : H/δ ≤ degree * K^α₀

attribute [instance] Return.base Return.number
variable {K α : ℝ}

theorem Return.degreeBound (p : Return K α) : (p.degree : ℝ) ≤ K ^ (α-p.α₀) := by
  have h := p.orbit.trans (depth_card _ _ p.mark)
  apply le_trans (b := (2:ℝ)^(⌊p.ε * logb 2 K⌋₊ * p.rank^2)) (by exact_mod_cast h)
  exact (depth_bound _ p.he p.hK).trans (Real.rpow_le_rpow_of_exponent_le p.hK p.exponent.le)

theorem Return.packet (p : Return K α) : p.H ≤ p.δ * K^α :=
  Sheet.packet_budget p.hK p.pos p.degreeBound p.heightMass

variable {m Γ ι : Type} [Fintype m] [DecidableEq m] {Y : ι → Sq m}
  {G : Γ → Matrix m m ℚ_[2]}

structure Stabilizer (G : Γ → Matrix m m ℚ_[2]) (Y : ι → Sq m)
    (T W : Type) [Group Γ] [MulAction Γ W] (r : T → W) (v : T) where
  relations : Set (MvPolynomial (m × m) ℚ)
  fixed : ∀ f ∈ relations, MvPolynomial.map (algebraMap ℚ ℂ) f ∈ HodgeWords.closureIdeal Y
  detects : ∀ g : Γ, (∀ f ∈ relations,
    eval₂ (algebraMap ℚ ℚ_[2]) (fun p => G g p.1 p.2) f = 0) → g • r v = r v

theorem Stabilizer.arithmetic {T W : Type} [Group Γ] [MulAction Γ W] {r : T → W} {v : T}
    (s : Stabilizer G Y T W r v) (mt : Matching Y G) (g : Γ) : g • r v = r v :=
  s.detects g (fun f hf => (mt f).mpr (s.fixed f hf) g)

end Periods.Packet
