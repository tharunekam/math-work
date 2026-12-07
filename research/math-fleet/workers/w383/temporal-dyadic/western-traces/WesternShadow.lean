prelude
import WesternPairOrbit

namespace Rule30WesternShadow
open Rule30WestPair (Orbit Law viewed Back viewed_back viewed_monotone white_pairs black_pairs rise)

private theorem monotone_over {f : Nat → Bool} {N : Nat}
    (step : ∀ t, t<N → f t=true → f (t+1)=true)
    {s u : Nat} (su : s≤u) (un : u≤N) (start : f s=true) : f u=true := by
  induction u with
  | zero => have eq : s=0 := by omega
            exact eq ▸ start
  | succ u ih =>
    by_cases eq : s=u+1
    · exact eq ▸ start
    · exact step u (by omega) (ih (by omega) (by omega))

private theorem recorded {x : Orbit} {a N : Nat} {z : Int} {b : Bool}
    (h : ∀ t, t≤N → x (a+t) z=b) (t : Nat) (ht : t≤N) :
    viewed x a z t 1=b := by
  change x (a+t) (z+1-1)=b
  rw [show z+1-1=z by omega]
  exact h t ht

private theorem near_odd (x : Orbit) (a j : Nat) (z : Int) :
    viewed x a z 0 (2*j+2)=x a (z-((2*j+1:Nat):Int)) := by
  change x a (z+1-((2*j+2:Nat):Int))=_
  rw [show z+1-((2*j+2:Nat):Int)=z-((2*j+1:Nat):Int) by omega]

private theorem near_even (x : Orbit) (a j : Nat) (z : Int) :
    viewed x a z 0 (2*j+3)=x a (z-((2*j+2:Nat):Int)) := by
  change x a (z+1-((2*j+3:Nat):Int))=_
  rw [show z+1-((2*j+3:Nat):Int)=z-((2*j+2:Nat):Int) by omega]

/-- If the center stays constant, black bits on western odd sites form an
outer interval in the observed cone. -/
theorem odd_monotone (x : Orbit) (law : Law x) (a i j : Nat) (z : Int)
    (ij : i≤j) (fixed : ∀ t, t≤2*j+2 → x (a+t) z=x a z)
    (near : x a (z-((2*i+1:Nat):Int))=true) :
    x a (z-((2*j+1:Nat):Int))=true := by
  cases h : x a z with
  | false =>
    have f (t : Nat) (ht : t≤2*j+2) := (fixed t ht).trans h
    have mon := viewed_monotone law f
    have p:=white_pairs (viewed_back law a z) (recorded f) mon i 0 (by omega)
    have q:=white_pairs (viewed_back law a z) (recorded f) mon j 0 (by omega)
    have first:=p.1.symm.trans ((near_odd x a i z).trans near)
    exact (near_odd x a j z).symm.trans (q.1.trans (monotone_over mon (by omega) (by omega) first))
  | true =>
    have f (t : Nat) (ht : t≤2*j+2) := (fixed t ht).trans h
    have p:=black_pairs (viewed_back law a z) (recorded f) i 0 (by omega)
    have bad:=near.symm.trans ((near_odd x a i z).symm.trans p.1)
    contradiction

/-- In a constant center cone, at most one even western site can disagree with
the center. In a white cone the one possible disagreement is the unique rise
of the monotone time trace immediately east of the center. -/
theorem even_disagreement_unique (x : Orbit) (law : Law x) (a i j : Nat) (z : Int)
    (ij : i<j) (fixed : ∀ t, t≤2*j+2 → x (a+t) z=x a z)
    (near : x a (z-((2*i+2:Nat):Int))≠x a z) :
    x a (z-((2*j+2:Nat):Int))=x a z := by
  cases h : x a z with
  | false =>
    have f (t : Nat) (ht : t≤2*j+2) := (fixed t ht).trans h
    have mon:=viewed_monotone law f
    have p:=white_pairs (viewed_back law a z) (recorded f) mon i 0 (by omega)
    have q:=white_pairs (viewed_back law a z) (recorded f) mon j 0 (by omega)
    have nearSeen : viewed x a z 0 (2*i+3)=true := by
      rw [near_even]
      cases w : x a (z-((2*i+2:Nat):Int)) with
      | true => rfl
      | false => exact False.elim (near (w.trans h.symm))
    have jumped:=p.2.symm.trans nearSeen
    obtain ⟨after,_⟩ : viewed x a z (2*i+0+1) 0=true ∧ _ := by
      simpa only [rise,Bool.and_eq_true] using jumped
    have late : viewed x a z (2*j+0) 0=true := monotone_over mon (by omega) (by omega) after
    have e:=q.2
    rw [late] at e
    exact (near_even x a j z).symm.trans (by simpa [rise] using e)
  | true =>
    have f (t : Nat) (ht : t≤2*j+2) := (fixed t ht).trans h
    have q:=black_pairs (viewed_back law a z) (recorded f) j 0 (by omega)
    exact (near_even x a j z).symm.trans q.2

end Rule30WesternShadow
#print axioms Rule30WesternShadow.odd_monotone
#print axioms Rule30WesternShadow.even_disagreement_unique
