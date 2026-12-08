module
prelude
public import Init
import all Init.Data.List.BasicAux
@[expose] public section

namespace Erdos132.ElevenHexTrials

abbrev Vec := Int × Int

def vertex : Nat→Vec
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (-1,0)
  | 3 => (0,-1)
  | 4 => (-1,1)
  | 5 => (0,1)
  | _ => (1,-1)

def delta (a b : Vec) : Int :=
  (a.1-b.1)^2+(a.1-b.1)*(a.2-b.2)+(a.2-b.2)^2

def core (i j : Nat) : Int := delta (vertex i) (vertex j)
def old (i : Fin 3) : Int := [1,4,3].getD i.val 0
def palette (i : Fin 5) : Int := [1,4,3,7,9].getD i.val 0

def large (k : Nat) : Vec := (2*(vertex (k+1)).1,2*(vertex (k+1)).2)
def candidate (k : Nat) : Vec :=
  if k<6 then large k else
    [(2,-1),(1,1),(-1,2),(-2,1),(-1,-1),(1,-2)].getD (k-6) (0,0)
def d (k i : Nat) : Int := delta (candidate k) (vertex i)

def gram (a b c : Nat) : Int :=
  let A:=core a b
  let C:=core a c
  let T:=A+C-core b c
  4*A*C-T*T

def raw (a b c : Nat) (u v w : Int) (i : Nat) : Int :=
  let A:=core a b
  let C:=core a c
  let T:=A+C-core b c
  let h:=(u-v)-(core i a-core i b)
  let k:=(u-w)-(core i a-core i c)
  C*h*h-T*h*k+A*k*k

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def trial (a b c : Fin 6) (u v w : Fin 3) : Prop :=
  let i:=a.val+1
  let j:=b.val+1
  let k:=c.val+1
  let G:=gram i j k
  let D:=raw i j k (old u) (old v) (old w)
  D i=G*old u → D j=G*old v → D k=G*old w →
    (∀ z : Fin 7,0<D z.val) → ∃ t : Fin 12,∀ z : Fin 7,D z.val=G*d t.val z.val

def fixedTrial (u v w : Fin 5) : Prop :=
  let G:=gram 0 1 5
  let D:=raw 0 1 5 (palette u) (palette v) (palette w)
  D 0=G*palette u → D 1=G*palette v → D 5=G*palette w →
    (∀i : Fin 7,∃a : Fin 5,D i.val=G*palette a) →
    (∃i : Fin 7,D i.val=G*9) →
    ∃ t : Fin 6,∀i : Fin 7,D i.val=G*d t.val i.val

def part (k : Fin 6) : Bool := decide (k.val=0 ∨ k.val=2 ∨ k.val=3)

end Erdos132.ElevenHexTrials
