import Mathlib.Data.Fintype.Card
import RamseyPaleyPerfectHash

namespace Erdos77PaleyPerfectHash

/-- Each of t types supplies at most one previously assigned neighbor and hence
one excluded color per vertex. A missing edge is represented by p i r ≥ i. -/
theorem avoid_four_families (t d : ℕ) (ht : t ≤ 4) (p : ℕ → Fin t → ℕ)
    (forbid : ℕ → Fin t → Fin 5 → Fin 5) :
    ∃ a : ℕ → Fin 5, ∀ i < d, ∀ r, p i r < i → a i ≠ forbid i r (a (p i r)) := by
  classical
  induction d with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := ih
    let banned := (Finset.univ : Finset (Fin t)).image (fun r => forbid n r (x (p n r)))
    have hc : banned.card < (Finset.univ : Finset (Fin 5)).card := by
      have h : banned.card ≤ t := by simpa [banned] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin t))) (f := fun r => forbid n r (x (p n r))))
      simpa using (show banned.card < 5 by omega)
    obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    let y (j : ℕ) := if j = n then a else x j
    refine ⟨y, ?_⟩
    intro i hi r prev
    by_cases eq : i=n
    · subst i
      have hv : a ≠ forbid n r (x (p n r)) := by
        intro he
        apply ha
        exact he.symm ▸ (Finset.mem_image_of_mem (fun r => forbid n r (x (p n r))) (Finset.mem_univ r))
      simpa [y, Nat.ne_of_lt prev] using hv
    · have earlier : i<n := by omega
      simpa [y,eq,Nat.ne_of_lt (prev.trans earlier)] using hx i earlier r prev

def edgeBox (u v z x : Fin 5) : Prop :=
  (x=u ∨ x=u+1) ∧ (2*x+z=v ∨ 2*x+z=v+1)

instance edgeBoxDecidable (u v z x : Fin 5) : Decidable (edgeBox u v z x) := by
  unfold edgeBox
  infer_instance

/-- Each paired-coordinate maximum code misses exactly one later edge start,
whether the earlier endpoint is the first or the second coordinate of its pair. -/
theorem later_bad_edge :
    (∀ u v z : Fin 5, (∃ x, edgeBox u v z x) ↔ v ≠ z + 2*u - 2) ∧
    (∀ u v z : Fin 5, (∃ x, edgeBox u v z x) ↔ u ≠ 3*(v+2-z)) := by
  decide +kernel

/-- A single choice of pentagon edges meets every paired-coordinate constraint
of four types simultaneously. With disjoint pairs in each type, the local
witnesses assemble independently into one word for that type. -/
theorem joint_box_for_four (t d : ℕ) (ht : t ≤ 4) (p : ℕ → Fin t → ℕ)
    (z : ℕ → Fin t → Fin 5) (reverse : ℕ → Fin t → Bool) :
    ∃ a : ℕ → Fin 5, ∀ i < d, ∀ r, p i r < i →
      if reverse i r then ∃ x, edgeBox (a i) (a (p i r)) (z i r) x
      else ∃ x, edgeBox (a (p i r)) (a i) (z i r) x := by
  let f (i : ℕ) (r : Fin t) (a : Fin 5) := if reverse i r then
    3*(a+2-z i r) else z i r+2*a-2
  obtain ⟨a,ha⟩ := avoid_four_families t d ht p f
  refine ⟨a, ?_⟩
  intro i hi r hr
  have h := ha i hi r hr
  split
  · rename_i hrev
    apply (later_bad_edge.2 _ _ _).mpr
    simpa [f,hrev] using h
  · rename_i hrev
    apply (later_bad_edge.1 _ _ _).mpr
    simpa [f,hrev] using h

end Erdos77PaleyPerfectHash

#print axioms Erdos77PaleyPerfectHash.avoid_four_families
#print axioms Erdos77PaleyPerfectHash.later_bad_edge
#print axioms Erdos77PaleyPerfectHash.joint_box_for_four
