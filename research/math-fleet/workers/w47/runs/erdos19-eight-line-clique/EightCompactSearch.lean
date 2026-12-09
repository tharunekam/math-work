import EightCompactDictionary

namespace Erdos19.EightSearch.Compact

/-- Weights encode the valence of each of the 256 possible point types.
The final witness test compares all thirteen columns exactly. -/
private def weights : Array Nat := #[1,16,16,256,16,256,256,4096,16,256,256,4096,256,4096,4096,65536,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,16,256,256,4096,256,4096,4096,65536,256,4096,4096,65536,4096,65536,65536,1048576,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,256,4096,4096,65536,4096,65536,65536,1048576,4096,65536,65536,1048576,65536,1048576,1048576,16777216,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,4096,65536,65536,1048576,65536,1048576,1048576,16777216,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,65536,1048576,1048576,16777216,1048576,16777216,16777216,268435456,1048576,16777216,16777216,268435456,16777216,268435456,268435456,4294967296]

def featureOrder (form : List Nat) : List Nat :=
  let prepared:=form.map fun m => (m,weights[m]!)
  let scores:=((List.range 8).map fun i =>
    prepared.foldl (fun acc p => if p.1.testBit i then acc+p.2 else acc) 0).toArray
  (List.range 8).mergeSort fun i j =>
    if scores[i]! != scores[j]! then scores[i]!<scores[j]! else i≤j

def changeBits (order : List Nat) (m : Nat) : Nat :=
  let rec visit (xs : List Nat) (bit value : Nat) : Nat :=
    match xs with
    | [] => value
    | k::ks => visit ks (2*bit) (if m.testBit k then value+bit else value)
  visit order 1 0

def columnKey (form order : List Nat) : Nat :=
  (sortColumns (form.map (changeBits order))).foldl (fun acc v => acc*256+v) 0

def lookup (key : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,lo,hi =>
    if lo<hi then
      let mid:=(lo+hi)/2
      let entry:=entries[mid]!
      if key=entry.1 then some entry.2
      else if key<entry.1 then lookup key fuel lo mid
      else lookup key fuel (mid+1) hi
    else none

def recovered (form : List Nat) : Option Nat := do
  let order:=featureOrder form
  let normalized ← lookup (columnKey form order) 12 0 entries.size
  let rows:=unpackOrder normalized
  let mut result:=normalized%256
  for i in List.range 8 do
    result:=result+rows[order.idxOf i]!*(2^(8+3*i))
  return result

def formGood (form : List Nat) : Bool :=
  match recovered form with
  | none => false
  | some tag => witnessOK catalogue form tag

def baseGood (base : List Nat × List Nat) : Bool :=
  (eightForms base.1 base.2).all formGood

theorem form_sound {form : List Nat} (ok : formGood form=true) :
    ∃ idx masks order,catalogue[idx]?=some masks ∧ order.Perm (List.range 8) ∧
      (modelColumns masks order).Perm form := by
  cases val : recovered form with
  | none => simp [formGood,val] at ok
  | some tag =>
    have pass : witnessOK catalogue form tag=true := by simpa only [formGood,val] using ok
    obtain ⟨m,o,mem,per,cols⟩:=witness_sound pass
    exact ⟨tag%256,m,o,mem,per,cols⟩

def shard (i : Nat) := (viableBases.drop (16*i)).take 16

end Erdos19.EightSearch.Compact
