import Init

namespace Erdos132.FieldTables.Exceptional.Signature
abbrev Graph (n : Nat) := Fin n → Fin n → Nat

def total {n : Nat} (f : Fin n → Nat) := (List.ofFn f).sum
def modulus : Nat := 1000003
def mark {n : Nat} (g : Graph n) (u : Fin n) : Nat :=
  total (fun v => if u=v then 0 else 8^(g u v))
def edgeValue (u v c : Nat) : Nat :=
  (((u+v+1)^2+(c+1)*(u*v+1))%modulus)^3

def score {n : Nat} (g : Graph n) : Nat :=
  let V := (List.ofFn (mark g)).toArray
  let a := total (fun i : Fin n => (V[i.val]?.getD 0)^3)%modulus
  let b := total (fun i : Fin n => total (fun j : Fin n =>
    if i=j then 0 else edgeValue (V[i.val]?.getD 0) (V[j.val]?.getD 0) (g i j)))%modulus
  a*modulus+b

def old {n : Nat} (word : Nat) (i j : Fin n) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  (word >>> (3*(a*(2*n-a-1)/2+(b-a-1))))%8

def component : Nat → Nat → Nat
  | 0,t => t%4
  | i+1,t => component i (t/4)

def spoke (m t i : Nat) : Nat :=
  if i=m then 4 else component (if i<m then i else i-1) t

def replaced {n : Nat} (word : Nat) (m : Fin n) (t : Nat) : Graph n :=
  fun i j => if i=m then spoke m.val t j.val else if j=m then spoke m.val t i.val else old word i j

def painted {n : Nat} (word a b c d : Nat) : Graph n :=
  fun i j => [a,b,c,d].getD (old word i j) 0

def within {n : Nat} (scores : List Nat) (word : Nat) (m : Fin n) (accepted : List Nat)
    (start length : Nat) : Bool :=
  (List.range length).all fun h =>
    let code := start+h
    !scores.contains (score (replaced word m code)) || accepted.contains code

theorem within_sound {n : Nat} {scores : List Nat} {word : Nat} {m : Fin n}
    {accepted : List Nat} {start length code : Nat}
    (ok : within scores word m accepted start length=true)
    (lo : start≤code) (hi : code<start+length)
    (fitted : score (replaced word m code)∈scores) : code∈accepted := by
  have index : code-start∈List.range length := List.mem_range.mpr (by omega)
  have good := List.all_eq_true.mp ok (code-start) index
  have e : start+(code-start)=code := by omega
  simpa [e,fitted] using good

end Erdos132.FieldTables.Exceptional.Signature
#print axioms Erdos132.FieldTables.Exceptional.Signature.within_sound
