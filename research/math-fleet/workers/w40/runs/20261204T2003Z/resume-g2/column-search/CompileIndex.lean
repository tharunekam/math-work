import ColumnSolver
import OrdinalTable

namespace W40ColumnSolver

inductive Occ where
  | empty
  | value (mask : Nat)
  | fork (left right : Occ)

def Occ.hit : Nat → Nat → Nat → Occ → Occ
  | 0,_,m,.value old => .value (old ||| m)
  | 0,_,m,_ => .value m
  | d+1,i,m,t =>
    let (l,r) := match t with | .fork a b => (a,b) | _ => (.empty,.empty)
    if i%2=0 then .fork (hit d (i>>>1) m l) r else .fork l (hit d (i>>>1) m r)

def Occ.atBit : Nat → Nat → Occ → Nat
  | _,_,.empty => 0
  | _,_,.value m => m
  | 0,_,.fork _ _ => 0
  | d+1,i,.fork l r => if i%2=0 then atBit d (i>>>1) l else atBit d (i>>>1) r

structure BuildState where
  lookup : Occ
  active : Nat
  padding : Nat
  offset : Nat

def slots : Nat → Nat → Nat → BuildState → BuildState
  | 0,_,_,st => st
  | n+1,row,p,st =>
    if row=0 then slots n 0 (p+1) {st with padding:=st.padding ||| (1 <<< p)} else
    let low := row ^^^ (row &&& (row-1))
    let data := st.lookup.hit 12 low.log2 (1 <<< p)
    slots n (row ^^^ low) (p+1) {st with lookup:=data}

def compile (rows : List Nat) : Index :=
  let out := rows.foldl (fun s r =>
    slots 4 r s.offset {s with offset:=s.offset+4,active:=s.active ||| (1 <<< s.offset)})
    ⟨.empty,0,0,0⟩
  let rs := W40OrdinalTable.build rows
  ⟨(fun j => W40OrdinalTable.get j rs),(fun j => out.lookup.atBit 12 j),out.active,out.padding⟩

theorem compiled_models {v : Nat → Bool} (rows : List Nat) (fallback : W40MaskSolver.Models v 3)
    (modeled : ∀ r ∈ rows, W40MaskSolver.Models v r) (i : Nat) : W40MaskSolver.Models v ((compile rows).rows i) :=
  W40OrdinalTable.get_valid _ (W40OrdinalTable.build_valid fallback rows modeled) i

end W40ColumnSolver
#print axioms W40ColumnSolver.compiled_models
