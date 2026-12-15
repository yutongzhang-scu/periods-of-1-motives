import Periods.PaperMain

/-! # The semi-abelian consequence of Corollary 6.1

This is BPSS, Conjecture 4.5. The external data are the description
of the periods in (3.2), the group dimension in Lemma 3.5 and
the dimension computations (4.1) and (4.2). The field of definition,
the periods of the semi-abelian variety and the generalized logarithms
all occur in the field on the left. -/
noncomputable section
namespace Periods.Realization.Paper
variable {F : Ground} {R : Realizations (closedBase F)}
    {s t n : Type}

def semiField (F : Ground) (Ω : Matrix s t ℂ) (logs : Matrix s n ℂ) : Ground :=
  periodField (periodField F Ω) logs

theorem semi_le (F : Ground) (Ω : Matrix s t ℂ) (logs : Matrix s n ℂ) {K : Ground}
    (base : F ≤ K) (periods : ∀ i j, Ω i j ∈ K) (points : ∀ i j, logs i j ∈ K) :
    semiField F Ω logs ≤ K :=
  periodField_le (periodField_le base periods) points

theorem semi_entries (F : Ground) (Ω : Matrix s t ℂ) (logs : Matrix s n ℂ) :
    F ≤ semiField F Ω logs ∧ (∀ i j, Ω i j ∈ semiField F Ω logs) ∧
      ∀ i j, logs i j ∈ semiField F Ω logs :=
  ⟨(base_le_periodField _ _).trans (base_le_periodField _ _),
    fun i j => base_le_periodField _ _ (entry_mem _ _ i j),entry_mem _ _⟩

/-- The Betti/de Rham bases can be the block bases of BPSS (3.2).
Constant entries and entries of the field of definition are allowed. -/
structure BPSS {F : Ground} (R : Realizations (closedBase F)) (M : R.Objects)
    (Ω : Matrix s t ℂ) (logs : Matrix s n ℂ) (m : ℕ) where
  abelian : R.Objects
  mult : Fin m → ℕ
  genus : Fin m → ℕ
  toric : ℕ
  Bdim : ℕ
  dimension_B : Bdim = ∑ i, mult i * genus i
  group : dimension (R.obj M).Gal = 2 * Bdim + toric + dimension (R.obj abelian).Gal
  periods : ∀ i j, (R.obj M).comparison i j ∈ F ∨
    (∃ a b, (R.obj M).comparison i j = Ω a b) ∨
    (∃ a b, (R.obj M).comparison i j = logs a b)
  hasPeriods : ∀ a b, ∃ i j, Ω a b = (R.obj M).comparison i j
  hasLogs : ∀ a b, ∃ i j, logs a b = (R.obj M).comparison i j

variable {M : R.Objects} {Ω : Matrix s t ℂ} {logs : Matrix s n ℂ} {m : ℕ}

theorem BPSS.field_eq (p : BPSS R M Ω logs m) :
    periodField F (R.obj M).comparison = semiField F Ω logs := by
  apply le_antisymm
  · obtain ⟨hF,hΩ,hl⟩ := semi_entries F Ω logs
    apply periodField_le hF
    intro i j
    rcases p.periods i j with hf|⟨a,b,h⟩|⟨a,b,h⟩
    · exact hF hf
    · rw [h]; exact hΩ _ _
    · rw [h]; exact hl _ _
  · apply semi_le _ _ _ (base_le_periodField _ _)
    · intro a b
      obtain ⟨i,j,h⟩ := p.hasPeriods a b
      rw [h]; exact entry_mem _ _ _ _
    · intro a b
      obtain ⟨i,j,h⟩ := p.hasLogs a b
      rw [h]; exact entry_mem _ _ _ _

theorem semi_abelian (p : BPSS R M Ω logs m) (main : Prediction R) :
    ((2 * (∑ i, p.mult i * p.genus i) + p.toric + dimension (R.obj p.abelian).Gal : ℕ) :
      Cardinal) ≤ Algebra.trdeg ℚ (semiField F Ω logs) := by
  rw [← p.field_eq,← p.dimension_B,← p.group,← (main M).2]
  exact lower_bound_descends_from_closedBase F _ _ (main M).1

theorem allone_semi (p : BPSS R M Ω logs m)
    (andre : R.Andre) (tann : R.Tannakian)
    (q : FinTrdeg ℚ (closedBase F) → Charts R)
    (surfaces : FinTrdeg ℚ (closedBase F) → Surfaces (closedBase F))
    (pairs : ∀ h i, Nonempty ((surfaces h).SpreadPair (q h i)))
    (inc : ∀ h, (surfaces h).Pointwise) :
    ((2 * (∑ i, p.mult i * p.genus i) + p.toric + dimension (R.obj p.abelian).Gal : ℕ) :
      Cardinal) ≤ Algebra.trdeg ℚ (semiField F Ω logs) :=
  semi_abelian p (main andre tann q surfaces pairs inc).1

end Periods.Realization.Paper
