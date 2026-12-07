import W51SparseFourBanks

namespace W51.SparseFour
open W51.ForcedSparseSeed (check place Ordered sound)
open W51.ForcedWordReduction (digit)
open W51.ForcedWordTree (tail tail_iff WitnessAt)
open W51.ForcedPacked (rows)
set_option maxHeartbeats 0
set_option maxRecDepth 400000

/-- Every nonzero repeating driver through period nine has an R2 witness
by this period’s exact deadline on any row with at most four occupied
sites. There is no upper bound on any of the four site positions. -/
theorem physical (p : Nat) (xs : List Nat) (order : Ordered 0 xs) (few : xs.length≤4)
    (positive : 0<p) (bound : p≤9) (w : Nat → Bool) (period : ∀ t,w (t+p)=w t)
    (black : ∃ t,w t=true) (X : Nat → Nat → Bool) (physicalRule : W51.ForcedHalf.Evolves w X)
    (initial : ∀ j,X 0 j=(place 0 xs).testBit j) :
    ∃ t,t≤deadline p ∧ w t=true ∧ X t 0=w (t+1) := by
  have done : band (roots p (deadline p+1)) 1 (2^p-1)=true := by
    have casesP : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
    rcases casesP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact period1
    · exact period2
    · exact period3
    · exact period4
    · exact period5
    · exact period6
    · exact period7
    · exact period8
    · exact period9
  obtain ⟨t,before,hit⟩ := physical_of_band p (deadline p+1) positive done xs order few w period black X physicalRule initial
  exact ⟨t,by omega,hit⟩

def example : Nat → Nat × List Nat
  | 1 => (1,[1,3,5,7])
  | 2 => (2,[0,7,14,20])
  | 3 => (2,[1,10,16,19])
  | 4 => (1,[0,12,14,60])
  | 5 => (4,[2,13,21,94])
  | 6 => (2,[1,25,43,59])
  | 7 => (4,[2,20,44,105])
  | 8 => (8,[0,14,42,110])
  | 9 => (32,[4,63,84,148])
  | _ => (0,[])

private theorem audit : ∀ p : Fin 10,0<p.val →
    tail p.val (example p.val).1 1 (deadline p.val)
      (rows (digit p.val (example p.val).1) (place 0 (example p.val).2) (deadline p.val))=true ∧
    tail p.val (example p.val).1 (deadline p.val) 0 (place 0 (example p.val).2)=false := by
  decide +kernel

/-- The stated maxima are attained by the explicit word and four positions
at each period, and those experiments have no earlier witness. -/
theorem sharp (p : Nat) (positive : 0<p) (bound : p≤9) :
    let z := (example p).1
    let xs := (example p).2
    WitnessAt p z (place 0 xs) (deadline p) ∧
      (∀ t,t<deadline p → ¬ WitnessAt p z (place 0 xs) t) ∧ Ordered 0 xs ∧ xs.length=4 := by
  let z := (example p).1
  let xs := (example p).2
  let seed := place 0 xs
  obtain ⟨yes,no⟩ := audit ⟨p,by omega⟩ positive
  obtain ⟨t,lo,hi,found⟩ := (tail_iff p z seed 1 (deadline p)).mp yes
  have same : t=deadline p := by omega
  subst t
  refine ⟨found,?_,?_⟩
  · intro t early hit
    have falsehood := (tail_iff p z seed (deadline p) 0).mpr ⟨t,Nat.zero_le _,by omega,hit⟩
    change tail p z (deadline p) 0 seed=false at no
    rw [no] at falsehood
    contradiction
  · have choices : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 ∨ p=6 ∨ p=7 ∨ p=8 ∨ p=9 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms physical
#print axioms sharp
end W51.SparseFour
