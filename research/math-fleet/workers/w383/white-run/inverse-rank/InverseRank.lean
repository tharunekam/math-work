import Init

/-! Two inverse steps of Rule 30 leave at most three boundary states after
seven black outputs. The 49 mask/fuel entries are verified exhaustively
against the rule. Every theorem below quantifies over arbitrary word lengths. -/
namespace Rule30InverseRank

abbrev State := Fin 16
abbrev Index := Fin 49
def raw (a b c : Bool) := a ^^ (b || c)
def forward (a b c d e : Bool) := raw (raw a b c) (raw b c d) (raw c d e)
theorem inverse (a b c d e y : Bool) :
    forward a b c d e=y ↔ a=(y ^^ forward false b c d e) := by
  revert a b c d e y
  decide

def step (y : Bool) (s : State) : State :=
  let z:=forward false (s.val.testBit 0) (s.val.testBit 1) (s.val.testBit 2) (s.val.testBit 3)
  ⟨(2*s.val+(if y ^^ z then 1 else 0))%16,Nat.mod_lt _ (by decide)⟩

def masks : Array Nat := #[65535,38615,27115,37397,24874,38087,26827,33301,16682,5190,10377,38085,26826,4628,8488,33985,18626,37393,24866,38084,26824,36881,24610,36996,24648,33285,16650,5126,10249,37392,24864,38080,26816,32789,16426,4166,8329,1217,2242,38016,26688,33297,16674,5188,10376,33857,18562,33984,18624]
def fuels : Array Nat := #[6,4,5,4,3,4,4,4,3,1,2,4,3,0,0,1,1,4,3,1,2,0,0,0,0,4,3,0,2,0,0,1,1,4,2,1,2,1,1,0,0,4,3,0,1,1,1,0,0]
def child0 : Array Nat := #[1,3,5,7,9,3,11,7,9,13,15,17,19,49,49,21,23,25,27,29,31,49,49,49,49,33,35,49,37,49,49,29,39,41,43,13,45,21,23,49,49,25,27,49,47,21,23,49,49]
def witness00 : Array Nat := #[0,0,0,0,1,0,0,0,1,2,0,0,2,2,1,0,2,0,1,4,6,0,2,4,6,0,1,2,0,2,1,4,7,0,2,2,0,0,2,4,7,0,1,4,6,0,2,4,7]
def witness01 : Array Nat := #[1,2,1,2,2,2,2,2,2,4,6,4,6,4,6,4,7,2,2,9,7,9,10,9,10,2,2,4,6,9,10,9,10,4,6,4,6,4,7,9,10,2,2,9,7,4,7,12,12]
def witness02 : Array Nat := #[2,4,2,4,6,4,6,4,6,9,7,9,7,9,10,12,12,9,10,12,10,15,12,15,12,4,6,9,7,15,12,12,12,9,10,9,10,12,12,15,12,9,10,12,10,12,12,15,15]
def child1 : Array Nat := #[2,4,6,8,10,4,12,8,10,14,16,18,20,49,49,22,24,26,28,30,32,49,49,49,49,34,36,49,38,49,49,30,40,42,44,14,46,22,24,49,49,26,28,49,48,22,24,49,49]
def witness10 : Array Nat := #[0,1,0,1,0,1,1,1,0,3,1,1,3,3,0,1,3,1,0,5,6,1,3,5,7,1,0,3,1,3,0,5,6,1,3,3,1,1,3,5,6,1,0,5,6,1,3,5,6]
def witness11 : Array Nat := #[1,3,1,3,3,3,3,3,3,5,6,5,6,5,7,5,6,3,3,8,7,8,11,8,11,3,3,5,6,8,11,8,11,5,7,5,7,5,6,8,11,3,3,8,7,5,6,13,13]
def witness12 : Array Nat := #[3,5,3,5,7,5,6,5,7,8,7,8,7,8,11,13,13,8,11,13,11,14,13,14,13,5,7,8,7,14,13,13,13,8,11,8,11,13,13,14,13,8,11,13,11,13,13,14,14]

def allowed (i : Index) (s : State) : Bool := (masks.getD i.val 0).testBit s.val
def fuel (i : Index) := fuels.getD i.val 0
def next (i : Index) (b : Bool) := (if b then child1 else child0).getD i.val 49
def fromNat (n : Nat) : State := ⟨n%16,Nat.mod_lt _ (by decide)⟩
def u (i : Index) (b : Bool) : State := fromNat ((if b then witness10 else witness00).getD i.val 0)
def v (i : Index) (b : Bool) : State := fromNat ((if b then witness11 else witness01).getD i.val 0)
def w (i : Index) (b : Bool) : State := fromNat ((if b then witness12 else witness02).getD i.val 0)
def cost (b : Bool) : Nat := if b then 1 else 0

set_option maxRecDepth 4000 in
set_option maxHeartbeats 10000000 in
theorem transition : ∀(i : Index) (b : Bool),
  if h : next i b<49 then
    fuel ⟨next i b,h⟩+cost b≤fuel i ∧
    ∀s : State, allowed i s=true → allowed ⟨next i b,h⟩ (step b s)=true
  else
    ∀s : State, allowed i s=true →
      step b s=u i b ∨ step b s=v i b ∨ step b s=w i b := by decide +kernel

theorem initial : ∀s : State, allowed 0 s=true := by decide

def ones : List Bool→Nat
  | [] => 0
  | b::xs => cost b+ones xs

def run : List Bool→State→State
  | [],s => s
  | b::xs,s => run xs (step b s)

theorem collapse_from (xs : List Bool) (i : Index) (h : fuel i<ones xs) :
    ∃a b c : State, ∀s : State, allowed i s=true →
      run xs s=a ∨ run xs s=b ∨ run xs s=c := by
  induction xs generalizing i with
  | nil => change fuel i<0 at h; omega
  | cons e xs ih =>
    change fuel i<cost e+ones xs at h
    have cert:=transition i e
    by_cases le : next i e<49
    · rw [dif_pos le] at cert
      obtain ⟨a,b,c,all⟩:=ih ⟨next i e,le⟩ (by have low:=cert.1; omega)
      exact ⟨a,b,c,fun s hs=>all (step e s) (cert.2 s hs)⟩
    · rw [dif_neg le] at cert
      refine ⟨run xs (u i e),run xs (v i e),run xs (w i e),?_⟩
      intro s hs
      change run xs (step e s)=_ ∨ run xs (step e s)=_ ∨ run xs (step e s)=_
      rcases cert s hs with eq | eq | eq
      · exact Or.inl (congrArg (run xs) eq)
      · exact Or.inr (Or.inl (congrArg (run xs) eq))
      · exact Or.inr (Or.inr (congrArg (run xs) eq))

/-- Seven black output symbols, processed right to left, suffice. -/
theorem seven_black (xs : List Bool) (h : 7≤ones xs) :
    ∃a b c : State, ∀s : State, run xs s=a ∨ run xs s=b ∨ run xs s=c := by
  have f : fuel 0=6 := by decide
  obtain ⟨a,b,c,all⟩:=collapse_from xs 0 (by omega)
  exact ⟨a,b,c,fun s=>all s (initial s)⟩

def sixWord : List Bool := [true,true,true,true,true,true]
/-- Six black symbols admit four explicitly different images. -/
theorem six_sharp : ones sixWord=6 ∧ run sixWord 1=6 ∧ run sixWord 0=11 ∧ run sixWord 3=13 ∧ run sixWord 4=14 := by decide

end Rule30InverseRank
#print axioms Rule30InverseRank.inverse
#print axioms Rule30InverseRank.transition
#print axioms Rule30InverseRank.seven_black
#print axioms Rule30InverseRank.six_sharp
