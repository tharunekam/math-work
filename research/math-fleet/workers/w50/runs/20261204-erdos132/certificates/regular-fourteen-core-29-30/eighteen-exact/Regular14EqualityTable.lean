import Regular14EqualityDefs

namespace Erdos132.RegularFourteenEqualityTable

open RegularFourteenOffsets RegularFourteenOffsets.Cubic RegularFourteenEqualityField

def quadVars : Nat → Elem × Elem
  | 0 => (econst 2, (constant 0,constant 1))
  | n+1 => let (a,b) := quadVars n; (b,esub (emul (constant 0,constant 1) b) a)
def trace (n : Nat) := (quadVars n).1

def idx (v : Nat) := List.range (8-v)
def lbl (v j : Nat) := trace (2*j+v)
def coeff (j : Nat) := if j=7 then econst 0 else esub (embed (old j)) (econst 1)
def expr (q d : Elem) (v : Nat) : List Form :=
  ((List.range 7).map (fun k => (embed (old k),econst 0)) ++
  [(econst 1,econst 0),(d,q)]) ++ (idx v).map (fun j => (eadd (econst 1) d,esub q (lbl v j)))

def sec (q d : Elem) (i : Nat) : Form :=
  (emul (embed (old i)) d,emul (embed (old i)) q)

abbrev Triple := Nat × Nat × Nat

def triples : List Triple := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,1,6),(0,1,7),(0,2,4),(0,2,5),(0,2,6),(0,2,7),(0,2,8),(0,3,6),(0,3,7),(0,3,8),(0,4,8),(0,4,9)]
def keys : List Nat := [7,11,19,35,67,131,21,37,69,133,261,73,137,265,273,529]
def gap (i j : Nat) := min (j-i) (14-(j-i))-1

def pool (q d : Elem) (v : Nat) := expr q d v ++ (List.range 7).map (sec q d)
def listAt (q d : Elem) (v : Nat) (a : Triple) := expr q d v ++
  [sec q d (gap a.1 a.2.1),sec q d (gap a.1 a.2.2),sec q d (gap a.2.1 a.2.2)]

def solutions : Array Elem := #[econst 0,econst 1,econst (-1),
  embed ⟨2,1,-1⟩,eneg (embed ⟨2,1,-1⟩),embed ⟨-1,0,1⟩,eneg (embed ⟨-1,0,1⟩),
  embed ⟨-1,1,0⟩,eneg (embed ⟨-1,1,0⟩)]

inductive Seed where
  | plain
  | known (k : Nat)
  | pair (i j : Nat)
deriving Inhabited, DecidableEq

def seeds : Array Seed := #[.known 3,.plain,.known 5,.plain,.known 8,.plain,.known 2,.known 0,.known 1,.plain,.plain,.plain,.plain,.known 2,.plain,.known 0,.plain,.known 1,.plain,.plain,.known 2,.plain,.plain,.known 0,.plain,.plain,.known 1,.known 2,.plain,.plain,.plain,.known 0,.plain,.plain,.known 2,.known 1,.plain,.plain,.plain,.known 0,.plain,.known 2,.plain,.plain,.known 1,.plain,.plain,.known 0,.known 2,.plain,.plain,.plain,.plain,.known 1,.plain,.known 0,.known 4,.plain,.known 6,.plain,.known 7,.plain,.known 1,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0,.plain,.plain,.plain,.plain,.plain,.plain,.plain,.known 0]

def seed (v k j : Nat) := seeds[(8*v+k)*8+j]!

def allowed (v key i : Nat) : Bool :=
  decide (i<3) || (v==0 &&
    ((key==529 && (i==3 || i==4)) || (key==7 && (i==5 || i==6)) ||
     (key==73 && (i==7 || i==8))))

def possible (v : Nat) (u den : Elem) (key : Nat) :=
  (List.range 9).any (fun i => allowed v key i && decide (u=emul den (solutions[i]!)))

def enough {α : Type} [DecidableEq α] (xs : List α) : Bool :=
  decide (xs.eraseDups.Nodup ∧ 14<xs.eraseDups.length)

def pairTest {α : Type} (xs : List α) (p : α → α → Bool) := xs.all fun a => xs.all (p a)

def checkLinear (v : Nat) (q d u den : Elem) :=
  let f := numerator u den
  let all := (pool q d v).map f
  pairTest all (fun a b => decide (a=b ∨ enorm (esub a b)≠0)) &&
    (triples.zip keys).all (fun s => possible v u den s.2 ||
      enough ((listAt q d v s.1).map f))

def checkPlain (v : Nat) (q d : Elem) :=
  pairTest (pool q d v) (fun a b => decide (a=b ∨ enorm (resultant q d (diff a b))≠0)) &&
    triples.all (fun t => enough (listAt q d v t))

def factored (v : Nat) (q d : Elem) (s : Form) :=
  decide (resultant q d s=econst 0 ∧ enorm s.2≠0) &&
    checkLinear v q d (eneg s.1) s.2 && checkLinear v q d (eadd (emul q s.2) s.1) s.2

def check (v k j : Nat) :=
  let q := lbl v k
  let d := coeff j
  match seed v k j with
  | .plain => checkPlain v q d
  | .known i => factored v q d (eneg (solutions[i]!),econst 1)
  | .pair i l => factored v q d (diff (pool q d v)[i]! (pool q d v)[l]!)

end Erdos132.RegularFourteenEqualityTable
