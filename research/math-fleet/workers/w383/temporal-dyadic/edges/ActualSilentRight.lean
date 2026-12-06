import NewtonPhysical
import ConcreteStrips

namespace Rule30TrueRight
open Rule30DyadicAnd (Orbit Seed Law)
open Rule30NewtonPhysical (diag)
open Rule30SilentStrips (word)

def rowWord (j : Nat) :=
  match j with
  | 0 => 65535
  | 1 => 43690
  | 2 => 43690
  | 3 => 52428
  | 4 => 46260
  | _ => 0

def expected (j s : Nat) := word (rowWord j) s

private theorem table : ∀ u : Fin 16,
    expected 0 u.val=true ∧
    expected 1 (u.val+1)= !expected 1 u.val ∧
    (∀ j : Fin 3, expected (j.val+2) (u.val+1)=
      (expected (j.val+2) u.val ^^ (expected (j.val+1) u.val || expected j.val u.val))) := by
  decide +kernel

private theorem zero (s : Nat) : expected 0 s=true := by
  have h:=(table ⟨s%16,Nat.mod_lt _ (by decide)⟩).1
  simpa only [expected,word,Nat.mod_mod] using h

private theorem first (s : Nat) : expected 1 (s+1)= !expected 1 s := by
  have h:=(table ⟨s%16,Nat.mod_lt _ (by decide)⟩).2.1
  simpa only [expected,word,Nat.mod_mod,Nat.mod_add_mod] using h

private theorem next (j s : Nat) (hj : j<3) : expected (j+2) (s+1)=
    (expected (j+2) s ^^ (expected (j+1) s || expected j s)) := by
  have h:=(table ⟨s%16,Nat.mod_lt _ (by decide)⟩).2.2 ⟨j,hj⟩
  simpa only [expected,word,Nat.mod_mod,Nat.mod_add_mod] using h

private theorem expected_seed : ∀ j : Fin 5, expected j.val 0=decide (j.val=0) := by decide +kernel

theorem trace (x : Orbit) (seed : Seed x) (law : Law x) (s j : Nat) (hj : j≤4) :
    diag x j s=expected j s := by
  induction s generalizing j with
  | zero =>
    have h:=expected_seed ⟨j,by omega⟩
    unfold diag
    rw [seed,h]
    have e : ((0:Nat):Int)-(j:Int)=0 ↔ j=0 := by omega
    simp only [e]
  | succ s ih =>
    cases j with
    | zero =>
      rw [zero]
      simpa [diag] using (Rule30InteriorCenter.endpoints x seed law (s+1)).2
    | succ j =>
      cases j with
      | zero =>
        rw [first,←ih 1 (by decide)]
        unfold diag
        rw [law,show ((s+1:Nat):Int)-((1:Nat):Int)=(s:Int) by omega,
          (Rule30InteriorCenter.endpoints x seed law s).2]
        simp
      | succ j =>
        rw [Rule30NewtonPhysical.step x law,next j s (by omega),
          ih (j+2) hj,ih (j+1) (by omega),ih j (by omega)]

theorem actual_right (x : Orbit) (seed : Seed x) (law : Law x) (t : Nat) :
    Rule30PairFlux.total (fun j => Rule30Flux16.mask (2+j)
      (Rule30PairFlux.pair (diag x j) (diag x (j+1))) t) 3=false := by
  have explicit : Rule30PairFlux.total (fun j => Rule30Flux16.mask (2+j)
      (Rule30PairFlux.pair (expected j) (expected (j+1))) t) 3=false := by
    apply Rule30SilentStrips.right
    · intro j s; simp only [expected,word,Nat.mod_mod]
    · intro j hj s
      simpa only [expected,word,Nat.mod_mod] using next j s hj
    · rfl
    · rfl
    · rfl
    · rfl
  calc
    _=Rule30PairFlux.total (fun j => Rule30Flux16.mask (2+j)
      (Rule30PairFlux.pair (expected j) (expected (j+1))) t) 3 := by
        apply Rule30PairFlux.total_congr_before
        intro j hj
        rw [show diag x j=expected j from funext fun s => trace x seed law s j (by omega),
          show diag x (j+1)=expected (j+1) from funext fun s => trace x seed law s (j+1) (by omega)]
    _=false := explicit

end Rule30TrueRight
#print axioms Rule30TrueRight.trace
#print axioms Rule30TrueRight.actual_right
