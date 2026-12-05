import CyclicRingLift
import ProjectiveFieldBarrier

/-! On arbitrarily large scheduled bands neither prime-power fields in the
widened interval nor complete affine lifts of dense class graphs over any
cyclic ring in that same interval can supply a quadrilateral-free graph. -/
namespace Ramsey552.CyclicScheduledBarrier
open CyclicRingLift

private theorem factor {m : Nat} (two : 2≤m) (composite : ¬FieldWindowCore.Prime m) :
    ∃ a b, 2≤a ∧ 2≤b ∧ m=a*b := by
  apply Classical.byContradiction
  intro none
  apply composite
  refine ⟨two,?_⟩
  rintro a ⟨b,prod⟩
  by_cases a0 : a=0
  · simp [a0] at prod; omega
  by_cases a1 : a=1
  · exact Or.inl a1
  by_cases b0 : b=0
  · simp [b0] at prod; omega
  by_cases b1 : b=1
  · exact Or.inr (by simpa [b1] using prod.symm)
  exact (none ⟨a,b,by omega,by omega,prod⟩).elim

/-- For each fixed widening and every degree threshold there is an even
degree for which every complete cyclic-ring lift in the scheduled band has
a pair of distinct common neighbors. Neither class symmetry nor a particular
labelling is needed for the obstruction. -/
theorem uncovered (a b c K : Nat) :
    ∃ k : Nat, K≤k ∧ 2≤k ∧ k%2=0 ∧ ∀ n m t,
      (k+c+1)^2≤n → n<(k+c+3)^2 → (k+1-a)*m≤n → n≤(m+b)^2 →
      k≤t → t≤m →
      ∀ (L : Fin t→Fin m) (E : Fin t→Fin t→Prop) [DecidableRel E],
      (∀ i, k≤(List.finRange t).countP (fun j => decide (E i j))) →
      ¬ (∀ {x y z w : Vertex t m}, x≠y → Adj L E x z → Adj L E y z →
        Adj L E x w → Adj L E y w → z=w) := by
  let threshold := K+a+(a+c+2)^2+3*(a+2*c+5)+1
  obtain ⟨k,large,two,even,none⟩ := ProjectiveFieldBarrier.uncovered a b c threshold
  dsimp only [threshold] at large
  refine ⟨k,by omega,two,even,?_⟩
  intro n m t lo hi start stop size classes L E inst degree unique
  have noPrime : ¬FieldWindowCore.Prime m := by
    intro prime
    exact none n m lo hi start stop m 1 prime (Nat.pow_one m).symm
  obtain ⟨r,s,hr,hs,prod⟩ := factor (by omega) noPrime
  have bounds := ProjectiveFieldBarrier.field_range (by omega : a≤k) (by omega) lo hi start stop
  exact dense_obstruction hr hs prod size classes (by omega) L E degree unique

#print axioms uncovered
end Ramsey552.CyclicScheduledBarrier
