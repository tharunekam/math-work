prelude
import BlackWitness

namespace Rule30HorizontalCaps
open Rule30BlackWitness (Orbit Law)

def White (x : Orbit) (t : Nat) (z : Int) (r : Nat) : Prop :=
  ∀i,z-(r:Int)≤i → i≤z+(r:Int) → x t i=false

/-- The mathematical height is r+1. The core has 2*r+1 black cells. -/
def Cap (x : Orbit) (t : Nat) (z : Int) (r : Nat) : Prop :=
  (∀i,z-(r:Int)-1≤i → i≤z+(r:Int)-1 → x t i=true) ∧
  (x t (z+(r:Int)) || x t (z+(r:Int)+1))=true

private theorem eq_of_xor_zero (b c : Bool) (h:(b ^^ c)=false) : b=c := by
  cases b <;> cases c <;> first | rfl | exact Bool.noConfusion h

private theorem absorb (b c : Bool) : ((b || c) || b)=(b || c) := by
  cases b <;> cases c <;> rfl

private theorem fringe_off (b c : Bool) (h:(b || c)=false) : b=false ∧ c=false := by
  cases b <;> cases c <;> first | exact ⟨rfl,rfl⟩ | exact Bool.noConfusion h

/-- A white interval has exactly two possible forms of one-step predecessor. -/
theorem one_step (x : Orbit) (law : Law x) (t : Nat) (z : Int) (r : Nat) :
    White x (t+1) z r ↔ White x t z (r+1) ∨ Cap x t z r := by
  constructor
  · intro h
    let u:=z+(r:Int)
    let b:=x t u || x t (u+1)
    have recur (i : Int) (lo:z-(r:Int)≤i) (hi:i≤u) :
        x t (i-1)=(x t i || x t (i+1)) :=
      eq_of_xor_zero _ _ ((law t i).symm.trans (h i lo hi))
    have uniform (k : Nat) (bound:k≤2*r) :
        x t (u-1-(k:Int))=b ∧
        (x t (u-1-(k:Int)) || x t (u-(k:Int)))=b := by
      induction k with
      | zero =>
        have first : x t (u-1)=b:=recur u (by dsimp [u]; omega) (Int.le_refl _)
        simpa using And.intro first (show (x t (u-1) || x t u)=b by
          rw [first]
          exact absorb _ _)
      | succ k ih =>
        obtain ⟨_,prev⟩:=ih (by omega)
        let j:=u-1-(k:Int)
        have pos : z-(r:Int)≤j:=by dsimp [j,u]; omega
        have same : j+1=u-(k:Int):=by dsimp [j]; omega
        have first:=recur j pos (by dsimp [j]; omega)
        rw [same] at first
        have bv : x t (j-1)=b:=first.trans prev
        have old:=ih (by omega)
        change x t (u-1-((k+1:Nat):Int))=b ∧ _
        rw [show u-1-((k+1:Nat):Int)=j-1 by dsimp [j]; omega,
            show u-((k+1:Nat):Int)=j by dsimp [j]; omega]
        change x t (j-1)=b ∧ (x t (j-1) || x t j)=b
        rw [bv,show x t j=b from old.1]
        cases b <;> exact ⟨rfl,rfl⟩
    have core (i : Int) (lo:z-(r:Int)-1≤i) (hi:i≤u-1) : x t i=b := by
      let k:=(u-1-i).toNat
      have bound:k≤2*r:=by dsimp [k,u]; omega
      have result:=(uniform k bound).1
      rwa [show u-1-(k:Int)=i by dsimp [k]; omega] at result
    cases hb:b with
    | false =>
      left
      have fringe:=fringe_off (x t u) (x t (u+1)) hb
      intro i lo hi
      by_cases small:i≤u-1
      · exact (core i (by omega) small).trans hb
      · have e:i=u ∨ i=u+1:=by dsimp [u] at *; omega
        rcases e with e|e
        · rw [e]
          exact fringe.1
        · rw [e]
          exact fringe.2
    | true =>
      right
      exact ⟨fun i lo hi=>(core i lo hi).trans hb,hb⟩
  · intro h i lo hi
    rcases h with whites|⟨core,fringe⟩
    · rw [law,whites (i-1) (by omega) (by omega),whites i (by omega) (by omega),
        whites (i+1) (by omega) (by omega)]
      rfl
    · rw [law,core (i-1) (by omega) (by omega)]
      by_cases e:i=z+(r:Int)
      · subst i
        rw [fringe]
        rfl
      · rw [core i (by omega) (by omega)]
        rfl

/-- Expansion stops at a unique cap or reaches the initial white interval. -/
theorem alternatives (x : Orbit) (law : Law x) (t : Nat) (z : Int) (r : Nat) :
    White x t z r ↔ White x 0 z (r+t) ∨
      ∃a h,a+h+1=t ∧ Cap x a z (r+h) := by
  induction t generalizing r with
  | zero =>
    constructor
    · intro h
      exact Or.inl (by simpa using h)
    · intro h
      rcases h with h|⟨a,k,impossible,_⟩
      · simpa using h
      · omega
  | succ t ih =>
    rw [one_step,ih]
    constructor
    · intro h
      rcases h with (white|⟨a,k,eq,cap⟩)|last
      · left
        rwa [show r+(t+1)=(r+1)+t by omega]
      · right
        exact ⟨a,k+1,by omega,by rwa [show r+(k+1)=(r+1)+k by omega]⟩
      · right
        exact ⟨t,0,by omega,by simpa using last⟩
    · intro h
      rcases h with white|⟨a,k,eq,cap⟩
      · left
        left
        rwa [show (r+1)+t=r+(t+1) by omega]
      · cases k with
        | zero =>
          right
          have age:a=t:=by omega
          simpa [age] using cap
        | succ k =>
          left
          right
          exact ⟨a,k,by omega,by rwa [show (r+1)+k=r+(k+1) by omega]⟩

private theorem move_white (x : Orbit) (law : Law x) (a n : Nat) (z : Int) (r : Nat)
    (h : White x a z (r+n)) : White x (a+n) z r := by
  induction n generalizing r with
  | zero => simpa using h
  | succ n ih =>
    rw [Nat.add_succ]
    apply (one_step x law _ z r).2
    left
    apply ih
    rwa [show (r+1)+n=r+(n+1) by omega]

private theorem caps_conflict (x : Orbit) (law : Law x) (a b h k : Nat) (z : Int)
    (lt:a<b) (same:a+h=b+k) (old:Cap x a z h) (later:Cap x b z k) : False := by
  have white := (one_step x law a z h).2 (Or.inr old)
  let n:=b-(a+1)
  have size:k+1+n=h:=by dsimp [n]; omega
  have next:=move_white x law (a+1) n z (k+1) (by rwa [size])
  have atB : a+1+n=b:=by dsimp [n]; omega
  rw [atB] at next
  have off:=next (z-(k:Int)-1) (by omega) (by omega)
  have on:=later.1 (z-(k:Int)-1) (by omega) (by omega)
  exact Bool.noConfusion (off.symm.trans on)

theorem unique_source (x : Orbit) (law : Law x) (z : Int) (initial:x 0 z=true) (t : Nat) :
    x t z=false ↔ ∃a, a<t ∧ Cap x a z (t-a-1) ∧
      ∀b,b<t → Cap x b z (t-b-1) → b=a := by
  have point : White x t z 0 ↔ x t z=false := by
    constructor
    · intro h
      exact h z (by omega) (by omega)
    · intro h w lo hi
      have eq:w=z:=by omega
      rwa [eq]
  rw [←point,alternatives]
  constructor
  · intro h
    rcases h with empty|⟨a,k,eq,cap⟩
    · exact False.elim (Bool.noConfusion (initial.symm.trans (empty z (by omega) (by omega))))
    · have age:a<t:=by omega
      have atA:Cap x a z (t-a-1):=by simpa [show t-a-1=k by omega] using cap
      refine ⟨a,age,atA,?_⟩
      intro b earlier other
      apply Classical.byContradiction
      intro ne
      by_cases lt:a<b
      · exact caps_conflict x law a b _ _ z lt (by omega) atA other
      · exact caps_conflict x law b a _ _ z (by omega) (by omega) other atA
  · rintro ⟨a,age,cap,_⟩
    right
    exact ⟨a,t-a-1,by omega,by simpa using cap⟩

end Rule30HorizontalCaps
#print axioms Rule30HorizontalCaps.one_step
#print axioms Rule30HorizontalCaps.alternatives
#print axioms Rule30HorizontalCaps.unique_source
