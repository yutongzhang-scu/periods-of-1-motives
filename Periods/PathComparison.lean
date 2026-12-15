import Periods.PathTorsion

/-! # Independence of path lifts, transition maps and finite comparison -/
namespace Periods.Path
variable {G : Type} [AddCommGroup G] {R : G} {m : ℕ}

/-- Descent along the torsor relation [Q+t,c] = [Q,c+ι(t)]. -/
theorem endpoint_independent {T : Type} (push : G → D R m → T)
    (descent : ∀ (Q : G) (t : torsion G m) (c : D R m),
      push (Q+t.val) c = push Q (c+iota R m t))
    {Q Q' : G} (h : m • Q = R) (h' : m • Q' = R) :
    push Q' (-endpoint R m Q' h') = push Q (-endpoint R m Q h) := by
  let t : torsion G m := ⟨Q'-Q, by
    change m • (Q'-Q) = 0
    rw [smul_sub,h,h',sub_self]⟩
  have eq : Q+t.val = Q' := by change Q + (Q'-Q) = Q'; abel
  have e : m • (Q+t.val) = R := eq.symm ▸ h'
  have v : endpoint R m Q' h' = endpoint R m Q h + iota R m t := by
    have d := endpoint_translate h t e
    have same : endpoint R m Q' h' = endpoint R m (Q+t.val) e := by
      apply congrArg (cls R m)
      exact Subtype.ext (Prod.ext rfl eq.symm)
    exact same.trans d
  rw [v,← eq,descent]
  congr 1
  abel

/-- The transition law on representatives. -/
def double (R : G) (m : ℕ) : pairs R (2*m) →+ pairs R m where
  toFun v := ⟨(v.val.1,2 • v.val.2),by
    change m • ((2 : ℕ) • v.val.2) = v.val.1 • R
    rw [← mul_smul,mul_comm]
    exact v.property⟩
  map_zero' := by apply Subtype.ext; exact Prod.ext rfl (smul_zero _)
  map_add' x y := by apply Subtype.ext; exact Prod.ext rfl (smul_add _ _ _)

theorem double_gen (R : G) (m : ℕ) :
    double R m (generator R (2*m)) = (2 : ℤ) • generator R m := by
  apply Subtype.ext
  apply Prod.ext
  · change ((2*m : ℕ) : ℤ) = (2 : ℤ) • (m : ℤ)
    simp
  · change (2 : ℕ) • R = (2 : ℤ) • R
    exact (natCast_zsmul R 2).symm

def transition (R : G) (m : ℕ) : D R (2*m) →+ D R m :=
  QuotientAddGroup.map _ _ (double R m) (by
    intro x hx
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change double R m (k • generator R (2*m)) ∈ relation R m
    rw [map_zsmul,double_gen,← mul_smul]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨_,rfl⟩)

theorem transition_endpoint {Q : G} (h : (2*m) • Q = R) (e : m • ((2 : ℕ) • Q) = R) :
    transition R m (endpoint R (2*m) Q h) = endpoint R m (2 • Q) e := rfl

theorem transition_iota (t : torsion G (2*m)) (u : torsion G m) (e : u.val = 2 • t.val) :
    transition R m (iota R (2*m) t) = iota R m u := by
  change cls R m (double R m (pairT R (2*m) t)) = cls R m (pairT R m u)
  apply congrArg
  exact Subtype.ext (Prod.ext rfl e.symm)

/-- The finite-coefficient comparison is an isomorphism when it restricts
to the usual torsion identification and gives the identity on the boundary. -/
theorem comparison_bijective {H : Type} [AddCommGroup H]
    (hm : 0 < m) (i : torsion G m →+ H) (π : H →+ Residues m)
    (onto : Function.Surjective π) (ker : ∀ v, π v = 0 ↔ ∃ t, i t = v)
    (f : H →+ D R m) (left : ∀ t, f (i t) = iota R m t)
    (right : ∀ v, boundary R m (f v) = π v) : Function.Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h : π v = 0 := by rw [← right,hv,map_zero]
    obtain ⟨t,rfl⟩ := (ker v).mp h
    rw [left] at hv
    have e : t = 0 := injective R hm (hv.trans (map_zero _).symm)
    rw [e,map_zero]
  · intro x
    obtain ⟨v,hv⟩ := onto (boundary R m x)
    have h : boundary R m (x - f v) = 0 := by rw [map_sub,right,hv,sub_self]
    obtain ⟨t,ht⟩ := (Periods.Path.exact _).mp h
    exact ⟨i t + v,by rw [map_add,left,ht,sub_add_cancel]⟩

end Periods.Path
