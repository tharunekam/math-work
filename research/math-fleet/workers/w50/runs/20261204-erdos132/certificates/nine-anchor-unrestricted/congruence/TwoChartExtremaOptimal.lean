prelude
import TwoChartExtremaBank
import Init.Data.Nat.Lemmas

namespace Erdos132.MinimalNineCover

private def priceAt (a : Nat) (e : Nat × Nat) := if a.testBit e.1 then e.2 else 0

private theorem dual_two (a b : Nat) (L : List (Nat × Nat))
    (covers : ∀ t∈L,a.testBit t.1=true ∨ b.testBit t.1=true) :
    (L.map Prod.snd).sum≤(L.map (priceAt a)).sum+(L.map (priceAt b)).sum := by
  induction L with
  | nil => simp
  | cons e es ih =>
    have head : e.2≤priceAt a e+priceAt b e := by
      rcases covers e (by simp) with h | h
      · simp [priceAt,h]
      · simp [priceAt,h]
    have tail := ih (fun v hv=>covers v (by simp [hv]))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem partner_if (a b : Nat × Nat) (ha : a∈bank) (hb : b∈bank) (first : a.1=489)
    (covers : ∀ x∈extrema,a.2.testBit x=true ∨ b.2.testBit x=true) :
    b.1∈partners := by
  have okA := List.all_eq_true.mp bank_extrema a ha
  have okB := List.all_eq_true.mp bank_extrema b hb
  have missed : (absent489.all fun j=> !(a.2.testBit j))=true := by
    have last := (Bool.and_eq_true_iff.mp okA).2
    simpa [first] using last
  have takes : absent489.all b.2.testBit=true := by
    apply List.all_eq_true.mpr
    intro x hx
    have wanted : x∈extrema := by simpa using List.all_eq_true.mp missing_subset x hx
    have cannot := List.all_eq_true.mp missed x hx
    rcases covers x wanted with left | right
    · simp [left] at cannot
    · exact right
  have eq := eq_of_beq (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp okB).1).2
  simpa using eq.symm.trans takes

/-- The complete list of extremal pairs follows from the two small dual
weights and the nine orbits absent from the mandatory word 489. -/
theorem permitted_pairs (a b : Nat × Nat) (ha : a∈bank) (hb : b∈bank)
    (covers : ∀ x∈extrema,a.2.testBit x=true ∨ b.2.testBit x=true) :
    (a.1=489 ∧ b.1∈partners) ∨ (b.1=489 ∧ a.1∈partners) := by
  by_cases left : a.1=489
  · exact Or.inl ⟨left,partner_if a b ha hb left covers⟩
  by_cases right : b.1=489
  · exact Or.inr ⟨right,partner_if b a hb ha right (fun x hx=>(covers x hx).symm)⟩
  have cost (r : Nat × Nat) (member : r∈bank) (ne : r.1≠489) : weightWithout489 r.2≤19 := by
    have info := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp bank_extrema r member)).1).1
    simpa [ne] using info
  have total := dual_two a.2 b.2 weightsWithout489 (by
    intro t ht
    have wanted : t.1∈extrema := by simpa using List.all_eq_true.mp weighted_extrema t ht
    exact covers t.1 wanted)
  change (weightsWithout489.map Prod.snd).sum≤weightWithout489 a.2+weightWithout489 b.2 at total
  rw [extremal_mass] at total
  have one := cost a ha left
  have two := cost b hb right
  omega

end Erdos132.MinimalNineCover
#print axioms Erdos132.MinimalNineCover.permitted_pairs
