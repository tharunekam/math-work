prelude
import WesternPair

namespace Rule30WestPair

abbrev Orbit := Nat → Int → Bool

def Law (x : Orbit) : Prop :=
  ∀ t z, x (t+1) z=(x t (z-1) ^^ (x t z || x t (z+1)))

def viewed (x : Orbit) (a : Nat) (z : Int) : RowTrace :=
  fun t j=>x (a+t) (z+1-(j:Int))

private theorem xor_back (l b r : Bool) :
    l=((l ^^ (b || r)) ^^ (b || r)) := by cases l <;> cases b <;> cases r <;> rfl

theorem viewed_back {x : Orbit} (law : Law x) (a : Nat) (z : Int) :
    Back (viewed x a z) := by
  intro t j
  dsimp only [viewed]
  rw [show a+(t+1)=a+t+1 by omega,law]
  rw [show z+1-((j+1:Nat):Int)-1=z+1-((j+2:Nat):Int) by omega,
    show z+1-((j+1:Nat):Int)+1=z+1-(j:Int) by omega]
  exact xor_back _ _ _

theorem viewed_monotone {x : Orbit} {a N : Nat} {z : Int} (law : Law x)
    (zero : ∀ t, t≤N → x (a+t) z=false) (t : Nat) (ht : t<N) :
    viewed x a z t 0=true → viewed x a z (t+1) 0=true := by
  intro seen
  change x (a+t) (z+1-0)=true at seen
  change x (a+(t+1)) (z+1-0)=true
  simp only [Int.sub_zero] at seen ⊢
  rw [show a+(t+1)=a+t+1 by omega,law,show z+1-1=z by omega,zero t (by omega),seen] <;> rfl

/-- Two black cells at the indicated odd-even western pair force a temporal
flip at z during its next 2j+2 updates, in every Rule 30 orbit. -/
theorem pair_forces_flip (x : Orbit) (law : Law x) (a j : Nat) (z : Int)
    (odd : x a (z-((2*j+1:Nat):Int))=true) (even : x a (z-((2*j+2:Nat):Int))=true) :
    ∃ i : Nat, i<2*j+2 ∧ x (a+i) z≠x (a+i+1) z := by
  apply Classical.byContradiction
  intro no
  have fixed (t : Nat) (ht : t≤2*j+2) : x (a+t) z=x a z := by
    induction t with
    | zero => rfl
    | succ i ih =>
      have same : x (a+i) z=x (a+i+1) z := by
        apply Classical.byContradiction
        exact fun diff=>no ⟨i,by omega,diff⟩
      exact same.symm.trans (ih (by omega))
  let w:=viewed x a z
  have start_odd : w 0 (2*j+2)=true := by
    change x a (z+1-((2*j+2:Nat):Int))=true
    rwa [show z+1-((2*j+2:Nat):Int)=z-((2*j+1:Nat):Int) by omega]
  have start_even : w 0 (2*j+3)=true := by
    change x a (z+1-((2*j+3:Nat):Int))=true
    rwa [show z+1-((2*j+3:Nat):Int)=z-((2*j+2:Nat):Int) by omega]
  have same (t : Nat) : w t 1=x (a+t) z := by
    change x (a+t) (z+1-1)=x (a+t) z
    rw [show z+1-1=z by omega]
  cases h : x a z with
  | false =>
    have zero (t : Nat) (ht : t≤2*j+2) := (fixed t ht).trans h
    have p:=white_pairs (viewed_back law a z) (fun t ht=>(same t).trans (zero t ht))
      (viewed_monotone law zero) j 0 (by omega)
    have seen : w (2*j+0) 0=true := p.1.symm.trans start_odd
    have absent := p.2
    change w 0 (2*j+3)=rise (w (2*j+0) 0) (w (2*j+0+1) 0) at absent
    rw [seen] at absent
    have wrong:=start_even.symm.trans absent
    simp [rise] at wrong
  | true =>
    have one (t : Nat) (ht : t≤2*j+2) := (same t).trans ((fixed t ht).trans h)
    have bad:=black_pairs (viewed_back law a z) one j 0 (by omega)
    exact Bool.noConfusion (start_odd.symm.trans bad.1)

end Rule30WestPair
#print axioms Rule30WestPair.viewed_back
#print axioms Rule30WestPair.viewed_monotone
#print axioms Rule30WestPair.pair_forces_flip
