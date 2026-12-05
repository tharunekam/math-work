import RamseyTwinFive
import Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators

namespace Erdos77AdaptiveTwins

private instance wordFintype : (m : ℕ) → Fintype (Word m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => letI := wordFintype m
           inferInstanceAs (Fintype (Fin 5 × Word m))

private theorem five_sum (f : Fin 5→ℕ) : sumFive f=∑ i : Fin 5,f i := by
  simp [sumFive,Fin.sum_univ_succ,Nat.add_assoc]

private theorem count_native (m : ℕ) (s : Word m→Bool) :
    wordCount m s=∑x : Word m,if s x then 1 else 0 := by
  induction m with
  | zero =>
    change (if s () then 1 else 0) = ∑x : Unit,if s x then 1 else 0
    exact (Fintype.sum_unique (fun x : Unit => if s x then (1:ℕ) else 0)).symm
  | succ m ih =>
    change sumFive (fun a => wordCount m (fun v => s (a,v))) =
      ∑x : Fin 5 × Word m,if s x then 1 else 0
    rw [five_sum,Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => ih (fun v => s (i,v)))

private theorem word_symmetric (m : ℕ) (x y : Word m) : wordEdge m x y=wordEdge m y x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    obtain ⟨a,u⟩:=x
    obtain ⟨b,v⟩:=y
    by_cases h:a=b
    · subst b
      simp only [wordEdge]
      exact ih u v
    · simp only [wordEdge,if_neg h,if_neg (Ne.symm h)]
      unfold fiveEdge
      rw [max_comm a.val b.val,min_comm a.val b.val]

def wordGraph (m : ℕ) : SimpleGraph (Word m) where
  Adj x y := x≠y ∧ wordEdge m x y=true
  symm := ⟨fun x y h => ⟨h.1.symm,(word_symmetric m y x).trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem native_avoids (m : ℕ) (c : Bool) :
    (if c then wordGraph m else (wordGraph m)ᶜ).CliqueFree (2^m+1) := by
  classical
  intro S hit
  let s : Word m→Bool := fun x => decide (x∈S)
  have mc : Clique (wordEdge m) c s := by
    intro x y ne sx sy
    have xs:x∈S:=of_decide_eq_true sx
    have ys:y∈S:=of_decide_eq_true sy
    have adj:=hit.isClique xs ys ne
    cases c with
    | true => exact adj.2
    | false =>
      change x≠y ∧ ¬(wordGraph m).Adj x y at adj
      cases h:wordEdge m x y with
      | false => rfl
      | true => exact (adj.2 ⟨ne,h⟩).elim
  have bound:=word_clique_cap m c s mc
  have card:wordCount m s=S.card := by
    rw [count_native]
    simp [s]
  rw [card,hit.card_eq] at bound
  omega

/-- The lexicographic powers of C5 give actual two-color avoiders
for every m at order 5^m and both forbidden sizes 2^m+1. -/
theorem five_pow_lt_classicalRamsey (m : ℕ) :
    5^m<SimpleGraph.classicalRamsey (2^m+1) (2^m+1) := by
  classical
  have card : 5^m=Fintype.card (Word m) := by
    calc
      5^m=wordCount m (fun _ => true) := (word_order m).symm
      _ = Fintype.card (Word m) := by rw [count_native];simp
  apply Nat.lt_of_not_ge
  intro ge
  rw [card] at ge
  have large : SimpleGraph.classicalRamsey (2^m+1) (2^m+1)≤(Finset.univ : Finset (Word m)).card :=
    by simpa only [Finset.card_univ] using ge
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card
      (wordGraph m) (2^m+1) (2^m+1) Finset.univ large with ⟨S,_,h⟩|⟨S,_,h⟩
  · exact native_avoids m true S h
  · exact native_avoids m false S h

/-- Every fixed-seed twin-only construction misses the true critical
order at all ranks 2^m+1 with m≥4n, using an explicit larger avoider. -/
theorem fixed_seed_below_Ramsey_critical (n m : ℕ) (large : 4*n≤m) (T : ℕ→Tree)
    (G : ℕ→ℕ→Bool) (red : GlobalCap n T G true (2^m)) (blue : GlobalCap n T G false (2^m)) :
    sumN n (fun i => leaves (T i))+1<SimpleGraph.classicalRamsey (2^m+1) (2^m+1) := by
  have small:=fixed_seed_separation n m large T G red blue
  rw [word_order] at small
  have lower:=five_pow_lt_classicalRamsey m
  omega

end Erdos77AdaptiveTwins

#print axioms Erdos77AdaptiveTwins.five_pow_lt_classicalRamsey
#print axioms Erdos77AdaptiveTwins.fixed_seed_below_Ramsey_critical
