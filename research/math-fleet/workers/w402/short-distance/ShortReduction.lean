import ShortQuota
import DirectGrowth

namespace Erdos64BoundedCycles

open SimpleGraph

private theorem card_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) : Nat.card (G.neighborSet x) = G.degree x := by
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]

/-- A direct distance-two, three or four search may use independent high vertices.
It only needs reachability of the two marks in its chosen spanning subgraph. -/
theorem original_short_case {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} {d : ℕ} (connected : G.Connected) (distance : G.dist a b = d)
    (short : d ≤ 4)
    (floor : ∀ x, 2 ≤ G.degree x) (ordinary : ∀ x, x ≠ a → x ≠ b → 3 ≤ G.degree x)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ x, G.Adj a x ∨ G.Adj b x → G.degree x = 3)
    (hard : ∀ (K : SimpleGraph V) [DecidableRel K.Adj],
      K.Reachable a b → K.dist a b = d → (∀ x, 2 ≤ K.degree x) →
      (∀ x, x ≠ a → x ≠ b → 3 ≤ K.degree x) → K.degree a ≤ 2 → K.degree b ≤ 2 →
      (∀ x, K.Adj a x ∨ K.Adj b x → K.degree x = 3) →
      (∀ x y, K.Adj x y → 4 ≤ K.degree x → 4 ≤ K.degree y → False) → Dyadic K) :
    Dyadic G := by
  classical
  let quota (x : V) := if x = a ∨ x = b then 2 else 3
  have bounded (x : V) : quota x ≤ 3 := by dsimp [quota]; split <;> decide
  have feasible (x : V) : quota x ≤ Nat.card (G.neighborSet x) := by
    rw [card_degree]
    by_cases mark : x = a ∨ x = b
    · simpa only [quota, if_pos mark] using floor x
    · have ha : x ≠ a := fun eq => mark (Or.inl eq)
      have hb : x ≠ b := fun eq => mark (Or.inr eq)
      simpa only [quota, if_neg mark] using ordinary x ha hb
  have shell (x : V) (around : x = a ∨ x = b ∨ G.Adj a x ∨ G.Adj b x) :
      Nat.card (G.neighborSet x) = quota x := by
    rw [card_degree]
    by_cases mark : x = a ∨ x = b
    · rw [show quota x = 2 by exact if_pos mark]
      rcases mark with rfl | rfl
      · exact le_antisymm atA (floor a)
      · exact le_antisymm atB (floor b)
    · rw [show quota x = 3 by exact if_neg mark]
      rcases around with ha | hb | edge
      · exact (mark (Or.inl ha)).elim
      · exact (mark (Or.inr hb)).elim
      · exact near x edge
  obtain ⟨K, sub, keeps, joined, same, independent⟩ :=
    W402.EdgeMinimal.independent_high_at_short_distance G quota a b bounded feasible shell
      (connected a b) (distance.le.trans short)
  have minK (x : V) : quota x ≤ K.degree x := by simpa only [card_degree] using keeps x
  have lowK (x : V) : 2 ≤ K.degree x := by
    apply le_trans _ (minK x)
    dsimp [quota]
    split <;> decide
  have outsideK (x : V) (ha : x ≠ a) (hb : x ≠ b) : 3 ≤ K.degree x := by
    simpa only [quota, if_neg (not_or.mpr ⟨ha,hb⟩)] using minK x
  have smallerDegree (x : V) : K.degree x ≤ G.degree x := degree_le_of_le sub
  have nearK (x : V) (edge : K.Adj a x ∨ K.Adj b x) : K.degree x = 3 := by
    have upper := near x (edge.imp (fun e => sub e) (fun e => sub e))
    have ha : x ≠ a := by
      intro eq
      rw [eq] at upper
      omega
    have hb : x ≠ b := by
      intro eq
      rw [eq] at upper
      omega
    exact le_antisymm ((smallerDegree x).trans_eq upper) (outsideK x ha hb)
  obtain ⟨k, hk, ring⟩ := hard K joined (same.trans distance) lowK outsideK
    ((smallerDegree a).trans atA) ((smallerDegree b).trans atB) nearK
    (by simpa only [card_degree] using independent)
  exact ⟨k, hk, ring.mono_right sub⟩

#print axioms original_short_case

end Erdos64BoundedCycles
