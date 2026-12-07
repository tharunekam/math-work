prelude
import WindowCover
import WesternPairOrbit

namespace Rule30EvenPopulation
open Rule30WestPair (Orbit Law viewed viewed_back viewed_monotone white_pairs black_pairs rise)
open Rule30WindowSum (total)

def count (P : Nat → Bool) (n : Nat) := total (fun i=>if P i then 1 else 0) n

def up (b : Nat → Bool) (t : Nat) := (!b t) && b (t+1)
def down (b : Nat → Bool) (t : Nat) := b t && !(b (t+1))
def whiteEast (c e : Nat → Bool) (t : Nat) := (!c t) && e t
def pulse (c e : Nat → Bool) (t : Nat) :=
  (!c t) && (!c (t+1)) && (!e t) && e (t+1)

private theorem local_pulse : ∀ c d e f : Bool,
    (c=false → e=true → f=true) →
    (if (!c && !d && !e && f) then 1 else 0) + (if (!c && e) then 1 else 0) ≤
    (if (!d && f) then 1 else 0) + (if (!c && d) then 1 else 0) := by decide

/-- The eastern neighbor can rise at most once per central white run. -/
theorem pulse_count (c e : Nat → Bool)
    (law : ∀ t, c t=false → e t=true → e (t+1)=true) (n : Nat) :
    count (pulse c e) n≤count (up c) n+1 := by
  have mass (i : Nat) : count (pulse c e) i + (if whiteEast c e 0 then 1 else 0) ≤
      count (up c) i + (if whiteEast c e i then 1 else 0) := by
    induction i with
    | zero => simp [count,total]
    | succ i ih =>
      have b:=local_pulse (c i) (c (i+1)) (e i) (e (i+1)) (law i)
      change (if pulse c e i then 1 else 0)+(if whiteEast c e i then 1 else 0) ≤
        (if whiteEast c e (i+1) then 1 else 0)+(if up c i then 1 else 0) at b
      change count (pulse c e) i+(if pulse c e i then 1 else 0)+(if whiteEast c e 0 then 1 else 0) ≤
        count (up c) i+(if up c i then 1 else 0)+(if whiteEast c e (i+1) then 1 else 0)
      omega
  have endBound : (if whiteEast c e n then 1 else 0)≤1 := by split <;> decide
  have actual:=mass n
  omega

private theorem same_without {b : Nat → Bool} {v : Bool} (n : Nat) (seed : b 0=v)
    (hold : ∀ t, t<n → b t=v → b (t+1)=v) (t : Nat) (ht : t≤n) : b t=v := by
  induction t with
  | zero => exact seed
  | succ t ih => exact hold t (by omega) (ih (by omega))

/-- A black center and a white even-western cell force a *downward* center flip. -/
theorem black_white_forces_fall (x : Orbit) (law : Law x) (a j : Nat) (z : Int)
    (black : x a z=true) (white : x a (z-((2*j+2:Nat):Int))=false) :
    ∃ i, i<2*j+2 ∧ x (a+i) z=true ∧ x (a+i+1) z=false := by
  apply Classical.byContradiction
  intro no
  have step (t : Nat) (lt : t<2*j+2) (p : x (a+t) z=true) : x (a+(t+1)) z=true := by
    cases h : x (a+t+1) z with
    | false => exact False.elim (no ⟨t,lt,p,h⟩)
    | true => simpa only [Nat.add_assoc] using h
  have stayed:=same_without (b:=fun t=>x (a+t) z) (2*j+2) black step
  have rec (t : Nat) (ht : t≤2*j+2) : viewed x a z t 1=true := by
    change x (a+t) (z+1-1)=true
    rw [show z+1-1=z by omega]
    exact stayed t ht
  have q:=black_pairs (viewed_back law a z) rec j 0 (by omega)
  have opp:=q.2
  change x a (z+1-((2*j+3:Nat):Int))=true at opp
  rw [show z+1-((2*j+3:Nat):Int)=z-((2*j+2:Nat):Int) by omega,white] at opp
  contradiction

/-- The number of lost black observations at even distance 2j+2 is at most
that distance times the number of center falls in the extended interval. -/
theorem lost_even_black (x : Orbit) (law : Law x) (a n j : Nat) (z : Int) :
    count (fun t=>x (a+t) z && !(x (a+t) (z-((2*j+2:Nat):Int)))) n ≤
      (2*j+2)*count (down (fun t=>x (a+t) z)) (n+2*j+1) := by
  apply Rule30WindowSum.forward
  intro t ht e
  obtain ⟨c,w⟩ : x (a+t) z=true ∧ x (a+t) (z-((2*j+2:Nat):Int))=false := by simpa using e
  obtain ⟨i,hi,one,zero⟩:=black_white_forces_fall x law (a+t) j z c w
  refine ⟨t+i,by omega,?_,by omega,by omega⟩
  simp only [down,←Nat.add_assoc,one,zero]
  rfl

private theorem forward_mono (P Q : Nat → Bool) (n : Nat)
    (h : ∀ t, t<n → P t=true → Q t=true) : count P n≤count Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have prev:=ih (fun i hi=>h i (by omega))
    have next:=h n (by omega)
    change count P n + (if P n then 1 else 0) ≤ count Q n + (if Q n then 1 else 0)
    cases p : P n <;> cases q : Q n <;> simp_all

private theorem remainder (P Q : Nat → Bool) (n : Nat) :
    count P n≤count (fun t=>P t && !(Q t)) n+count Q n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    change count P n + (if P n then 1 else 0) ≤
      (count (fun t=>P t && !(Q t)) n + (if P n && !(Q n) then 1 else 0))+
      (count Q n + (if Q n then 1 else 0))
    cases p : P n <;> cases q : Q n <;> simp only [p,q,Bool.not_false,Bool.not_true,
      Bool.false_and,Bool.true_and,↓reduceIte] <;> omega

private theorem extend_count (f : Nat → Bool) (a n : Nat) :
    count f (a+n)=count f a+count (fun t=>f (a+t)) n := by
  induction n with
  | zero => simp [count,total]
  | succ n ih =>
    change count f (a+n)+(if f (a+n) then 1 else 0)=
      count f a+(count (fun t=>f (a+t)) n+(if f (a+n) then 1 else 0))
    rw [ih]
    exact Nat.add_assoc _ _ _

private theorem longer (f : Nat → Bool) (i j : Nat) (h : i≤j) : count f i≤count f j := by
  have eq : j=i+(j-i) := by omega
  rw [eq,extend_count]
  omega

/-- When no center rise occurs in the forcing horizon, a white center and
black even-western cell prescribe a rise of its immediate eastern neighbor. -/
theorem white_black_alternative (x : Orbit) (law : Law x) (a j : Nat) (z : Int)
    (white : x a z=false) (black : x a (z-((2*j+2:Nat):Int))=true) :
    (∃ i, i<2*j+2 ∧ x (a+i) z=false ∧ x (a+i+1) z=true) ∨
    (x (a+2*j) z=false ∧ x (a+2*j+1) z=false ∧
     x (a+2*j) (z+1)=false ∧ x (a+2*j+1) (z+1)=true) := by
  by_cases yes : ∃ i, i<2*j+2 ∧ x (a+i) z=false ∧ x (a+i+1) z=true
  · exact Or.inl yes
  right
  have no:=yes
  have step (t : Nat) (lt : t<2*j+2) (p : x (a+t) z=false) : x (a+(t+1)) z=false := by
    cases h : x (a+t+1) z with
    | false => simpa only [Nat.add_assoc] using h
    | true => exact False.elim (no ⟨t,lt,p,h⟩)
  have stayed:=same_without (b:=fun t=>x (a+t) z) (2*j+2) white step
  have rec (t : Nat) (ht : t≤2*j+2) : viewed x a z t 1=false := by
    change x (a+t) (z+1-1)=false
    rw [show z+1-1=z by omega]
    exact stayed t ht
  have q:=white_pairs (viewed_back law a z) rec (viewed_monotone law stayed) j 0 (by omega)
  have h:=q.2
  change x a (z+1-((2*j+3:Nat):Int))=rise (x (a+2*j) (z+1)) (x (a+(2*j+1)) (z+1)) at h
  rw [show z+1-((2*j+3:Nat):Int)=z-((2*j+2:Nat):Int) by omega,black] at h
  obtain ⟨after,before⟩ : x (a+(2*j+1)) (z+1)=true ∧ x (a+2*j) (z+1)=false := by
    simpa [rise] using h.symm
  exact ⟨stayed (2*j) (by omega),stayed (2*j+1) (by omega),before,after⟩

/-- Number of gained black observations at the even western site. -/
theorem gained_even_black (x : Orbit) (law : Law x) (a n j : Nat) (z : Int) :
    count (fun t=>!(x (a+t) z) && x (a+t) (z-((2*j+2:Nat):Int))) n ≤
      (2*j+3)*count (up (fun t=>x (a+t) z)) (n+2*j+1)+1 := by
  let c (t : Nat):=x (a+t) z
  let c' (t : Nat):=x ((a+2*j)+t) z
  let e' (t : Nat):=x ((a+2*j)+t) (z+1)
  let P (t : Nat):=!(c t) && x (a+t) (z-((2*j+2:Nat):Int))
  let Q:=pulse c' e'
  let width:=n+2*j+1
  have first (t : Nat) (ht : t<n) (mk : (P t && !(Q t))=true) :
      ∃ s, s<width ∧ up c s=true ∧ t≤s ∧ s<t+(2*j+2) := by
    obtain ⟨p,q⟩ : P t=true ∧ Q t=false := by simpa using mk
    obtain ⟨cz,wz⟩ : x (a+t) z=false ∧ x (a+t) (z-((2*j+2:Nat):Int))=true := by
      simpa [P,c] using p
    rcases white_black_alternative x law (a+t) j z cz wz with ⟨i,hi,p0,p1⟩|⟨w,w1,e,e1⟩
    · refine ⟨t+i,by dsimp [width]; omega,?_,by omega,by omega⟩
      change (!(x (a+(t+i)) z) && x (a+(t+i+1)) z)=true
      rw [show a+(t+i)=a+t+i by omega,show a+(t+i+1)=a+t+i+1 by omega,p0,p1]
      rfl
    · have good : Q t=true := by
        change (!(x ((a+2*j)+t) z) && !(x ((a+2*j)+(t+1)) z) &&
          !(x ((a+2*j)+t) (z+1)) && x ((a+2*j)+(t+1)) (z+1))=true
        rw [show (a+2*j)+t=(a+t)+2*j by omega,show (a+2*j)+(t+1)=(a+t)+2*j+1 by omega,w,w1,e,e1]
        rfl
      contradiction
  have h:=Rule30WindowSum.forward (fun t=>P t && !(Q t)) (up c) n width (2*j+2) first
  change count (fun t=>P t && !(Q t)) n≤(2*j+2)*count (up c) width at h
  have eastLaw (t : Nat) (cw : c' t=false) (eb : e' t=true) : e' (t+1)=true := by
    change x ((a+2*j)+(t+1)) (z+1)=true
    rw [show a+2*j+(t+1)=a+2*j+t+1 by omega,law,show z+1-1=z by omega,cw,eb]
    rfl
  have pulses:=pulse_count c' e' eastLaw n
  change count Q n≤count (up c') n+1 at pulses
  have shifted : up c'=(fun t=>up c (2*j+t)) := by
    funext t; unfold up c c'
    rw [show a+2*j+t=a+(2*j+t) by omega,show a+2*j+(t+1)=a+(2*j+t+1) by omega]
  rw [shifted] at pulses
  have add:=extend_count (up c) (2*j) n
  have bigger:=longer (up c) (2*j+n) width (by dsimp [width]; omega)
  have rest:=remainder P Q n
  change count P n≤(2*j+3)*count (up c) width+1
  rw [show 2*j+3=(2*j+2)+1 by omega,Nat.add_mul,Nat.one_mul]
  omega

end Rule30EvenPopulation
#print axioms Rule30EvenPopulation.pulse_count
#print axioms Rule30EvenPopulation.black_white_forces_fall
#print axioms Rule30EvenPopulation.lost_even_black
#print axioms Rule30EvenPopulation.white_black_alternative
#print axioms Rule30EvenPopulation.gained_even_black
