import LocalGramGlue
import PrimeDistanceTable

namespace Erdos132.AnchoredLocalTable

open PrimeDistanceTable

variable {K V : Type*} [Field K]

def anchoredLocal (D : V → V → K) (a b : V) : Prop :=
  ∀ t i j : V, ∃ P : V → Fin 2 → K,
    P a 0 = 0 ∧ P a 1 = 0 ∧ P b 0 = 1 ∧ P b 1 = 0 ∧
    ∀ u v : V,
      (u = a ∨ u = b ∨ u = t ∨ u = i ∨ u = j) →
      (v = a ∨ v = b ∨ v = t ∨ v = i ∨ v = j) →
      sq P u v = D u v

/-- A normalized table is globally realizable exactly when all restrictions
to the fixed two anchors and at most three further sites are realizable.
Every local placement may be chosen independently; no compatibility of
those choices is assumed. This reduces an arbitrary-size obstruction to
one anchored table on at most five distinct vertices. -/
theorem global_iff_anchored_local (D : V → V → K) (a b : V)
    (h2 : (2 : K) ≠ 0) (hdiag : ∀ i, D i i = 0)
    (hab : D a b = 1) (hba : D b a = 1) :
    (∃ P : V → Fin 2 → K, P a 0 = 0 ∧ P a 1 = 0 ∧
      P b 0 = 1 ∧ P b 1 = 0 ∧ ∀ i j, sq P i j = D i j) ↔
    anchoredLocal D a b := by
  constructor
  · rintro ⟨P, ha0, ha1, hb0, hb1, ht⟩ t i j
    exact ⟨P, ha0, ha1, hb0, hb1, fun u v _ _ => ht u v⟩
  · intro h
    have localFactor : LocalGramGlue.tripleLocal (residual D a b) := by
      intro t i j
      obtain ⟨P, ha0, ha1, hb0, hb1, htab⟩ := h t i j
      have hx (u : V) (hu : u = a ∨ u = b ∨ u = t ∨ u = i ∨ u = j) :
          xmark D a b u = P u 0 := by
        unfold xmark
        rw [← htab a u (Or.inl rfl) hu, ← htab b u (Or.inr (Or.inl rfl)) hu]
        apply (div_eq_iff h2).mpr
        simp [sq, ha0, ha1, hb0, hb1] <;> ring
      refine ⟨fun u => P u 1, ?_⟩
      intro u v hu hv
      have hU : u = a ∨ u = b ∨ u = t ∨ u = i ∨ u = j := Or.inr (Or.inr hu)
      have hV : v = a ∨ v = b ∨ v = t ∨ v = i ∨ v = j := Or.inr (Or.inr hv)
      unfold residual
      rw [hx u hU, hx v hV, ← htab a u (Or.inl rfl) hU,
        ← htab a v (Or.inl rfl) hV, ← htab u v hU hV]
      apply (sub_eq_iff_eq_add).mpr
      apply (div_eq_iff h2).mpr
      simp [sq, ha0, ha1] <;> ring
    have globalFactor := (LocalGramGlue.global_iff_triples _).mpr localFactor
    exact (anchored_table_iff D a b h2 hdiag hab hba).mpr
      ((outer_factor_iff (residual D a b)).mp globalFactor)

/-- Two normalized realizations of a given table differ by at most one
reflection across the anchor line. -/
theorem anchored_realizations_unique (D : V → V → K) (a b : V)
    (h2 : (2 : K) ≠ 0) (P Q : V → Fin 2 → K)
    (ha0 : P a 0 = 0) (ha1 : P a 1 = 0)
    (hb0 : P b 0 = 1) (hb1 : P b 1 = 0)
    (qa0 : Q a 0 = 0) (qa1 : Q a 1 = 0)
    (qb0 : Q b 0 = 1) (qb1 : Q b 1 = 0)
    (hP : ∀ i j, sq P i j = D i j) (hQ : ∀ i j, sq Q i j = D i j) :
    (∀ i, P i 0 = Q i 0) ∧
      ((∀ i, Q i 1 = P i 1) ∨ (∀ i, Q i 1 = -P i 1)) := by
  have hx (U : V → Fin 2 → K) (u0 : U a 0 = 0) (u1 : U a 1 = 0)
      (v0 : U b 0 = 1) (v1 : U b 1 = 0)
      (hU : ∀ i j, sq U i j = D i j) (i : V) : xmark D a b i = U i 0 := by
    unfold xmark
    rw [← hU a i, ← hU b i]
    apply (div_eq_iff h2).mpr
    simp [sq, u0, u1, v0, v1] <;> ring
  refine ⟨fun i => (hx P ha0 ha1 hb0 hb1 hP i).symm.trans
    (hx Q qa0 qa1 qb0 qb1 hQ i), ?_⟩
  apply LocalGramGlue.factors_unique_sign (fun i => P i 1) (fun i => Q i 1)
  intro i j
  exact (factor_from_anchored_table D a b h2 P ha0 ha1 hb0 hb1 hP i j).symm.trans
    (factor_from_anchored_table D a b h2 Q qa0 qa1 qb0 qb1 hQ i j)

end Erdos132.AnchoredLocalTable

#print axioms Erdos132.AnchoredLocalTable.global_iff_anchored_local
#print axioms Erdos132.AnchoredLocalTable.anchored_realizations_unique
