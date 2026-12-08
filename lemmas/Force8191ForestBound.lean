import Force8191ForestSupport
import Force8191BaseBudget

namespace Force8191ForestBound

open Force8191ForestSupport

def caps : List Nat :=
  [1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]

private theorem anchor_index {C : Nat} (hc : C ∈ caps) :
    ∃ j : Fin 8, C = Force8191Seeds.anchorProduct j := by
  have cert : caps.all (fun t => decide (∃ j : Fin 8, t = Force8191Seeds.anchorProduct j)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp cert C hc)

/-- The unrestricted finite residual support has total reciprocal weight at
most 175 parts per million. The hypotheses are precisely the simple-prime
and unique-supply data available for points outside the nine-prime core. -/
theorem mass_bound (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 5641<p)
    (absent : 8191 ∉ V) (prime : ∀ p ∈ V, ∀ a, 1<a → a<p → p%a≠0)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r)
    (edge : ∀ p ∈ V, ∀ q ∈ V, q ∣ p+1 → 2*q ≤ p+1)
    (represent : ∀ p ∈ V, (∀ q ∈ V, ¬q ∣ p+1) →
      ∃ b c C : Nat, 1≤b ∧ C ∈ caps ∧ p+1 = 2^b*41^c*C) :
    1000000*(V.map (fun p => denominator V/(p-1))).sum ≤ 175*denominator V := by
  have tree := support_bound V nd (fun p hp => by have := large p hp; omega) unique
    (fun p hp q hq hd => by have := edge p hp q hq hd; omega)
    (fun p hp q _ hd hh => strong_edge (by have := large p hp; omega) (prime p hp) hd hh)
  have base := Force8191BaseBudget.budget_bound (leaves V) (denominator V) (leaves_nodup nd)
    (by
      intro p hp
      obtain ⟨hV,leaf⟩ := mem_leaves.mp hp
      obtain ⟨b,c,C,hb,hC,he⟩ := represent p hV leaf
      obtain ⟨j, hj⟩ := anchor_index hC
      exact ⟨j,b,c,j.isLt,hb,hj ▸ he⟩)
    (fun p hp => large p (mem_leaves.mp hp).1)
    (fun hp => absent (mem_leaves.mp hp).1)
    (fun p hp => prime p (mem_leaves.mp hp).1)
  change 1000000000000*((leaves V).map
    (fun p => coefficient p*(denominator V/(p-1)))).sum ≤ 525000000*denominator V at base
  omega

end Force8191ForestBound
