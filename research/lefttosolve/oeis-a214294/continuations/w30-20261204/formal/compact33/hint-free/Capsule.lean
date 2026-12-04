import Compact33

/-! Bounded, pure decoding for the p00 capsule. The reader requires exact
section lengths, consumes every byte, and returns none on an invalid field. -/
namespace Packing33Pilot.P00.Capsule
open Rup

structure Reader where
  data : Array Nat
  pos : Nat
  stop : Nat

def getByte (r : Reader) : Option (Nat × Reader) := do
  guard (r.pos < r.stop)
  let b ← r.data[r.pos]?
  guard (b < 256)
  return (b,{r with pos := r.pos+1})

def readVar : Nat → Reader → Option (Nat × Reader)
  | 0, _ => none
  | k+1, r => do
    let (b,r) ← getByte r
    if b<128 then return (b,r)
    let (hi,r) ← readVar k r
    return (b%128+128*hi,r)

def uint := readVar 8

def window (r : Reader) (n : Nat) : Option (Reader × Reader) := do
  guard (r.pos+n ≤ r.stop)
  return ({r with stop := r.pos+n},{r with pos := r.pos+n})

def digit (c : Char) : Option Nat :=
  let n := c.toNat
  if 65≤n ∧ n≤90 then some (n-65)
  else if 97≤n ∧ n≤122 then some (n-97+26)
  else if 48≤n ∧ n≤57 then some (n-48+52)
  else if n=43 then some 62
  else if n=47 then some 63 else none

def base64Part : List Char → Option (List Nat)
  | [] => some []
  | a::b::c::d::tail => do
    let p ← digit a
    let q ← digit b
    let b0 := 4*p+q/16
    if c='=' then
      guard (d='=' ∧ tail=[] ∧ q%16=0)
      return [b0]
    let t ← digit c
    let b1 := 16*(q%16)+t/4
    if d='=' then
      guard (tail=[] ∧ t%4=0)
      return [b0,b1]
    let u ← digit d
    let rest ← base64Part tail
    return b0::b1::(64*(t%4)+u)::rest
  | _ => none

def fromBase64 (parts : Array String) : Option (Array Nat) := do
  let mut out := #[]
  for part in parts do
    let ls ← base64Part part.toList
    out := ls.foldl (fun a n => a.push n) out
  return out

structure Tag where
  kind : Nat
  a : Nat
  b : Nat
  deriving DecidableEq, Inhabited

def tagArg (r : Reader) (prev : Array Nat) (k : Nat) : Option (Nat × Reader × Array Nat) := do
  let (z,r) ← uint r
  let old ← prev[k]?
  let delta := z/2
  guard (z%2=0 ∨ delta+1≤old)
  let value := if z%2=0 then old+delta else old-(delta+1)
  return (value,r,prev.setIfInBounds k value)

def tagLoop : Nat → Reader → Array Nat → Array Tag → Option (Array Tag × Reader)
  | 0, r, _, out => some (out,r)
  | n+1, r, prev, out => do
    let (k,r) ← getByte r
    guard (k≤8)
    let (a,r,prev) ← tagArg r prev (2*k)
    if k=1 ∨ k=2 then
      let (b,r,prev) ← tagArg r prev (2*k+1)
      tagLoop n r prev (out.push ⟨k,a,b⟩)
    else tagLoop n r prev (out.push ⟨k,a,0⟩)

def readGaps : Nat → Reader → Nat → Array Nat → Option (Array Nat × Reader)
  | 0, r, _, out => some (out,r)
  | n+1, r, previous, out => do
    let (d,r) ← uint r
    let next := previous+d
    readGaps n r next (out.push next)

structure Cut where
  target : List CellId
  nodes : Array (CellId × Nat)
  fuel : Nat

def cutLoopRows (points : Array CellId) :
    Nat → Reader → Nat → Array (CellId × Nat) → Option (Array (CellId × Nat) × Nat × Reader)
  | 0, r, first, rows => some (rows,first,r)
  | n+1, r, first, rows => do
    let (word,r) ← uint r
    let point ← points[word%64]?
    cutLoopRows points n r (first+word/64) (rows.push (point,first))

def cutLoop : Nat → Reader → Array Cut → Option (Array Cut × Reader)
  | 0, r, out => some (out,r)
  | n+1, r, out => do
    let (size,r) ← uint r
    guard (0<size ∧ size≤64)
    let (ids,r) ← readGaps size r 0 #[]
    guard (ids.all (fun i => decide (i<1089)))
    let points := ids.map cellOfCode
    let (count,r) ← uint r
    let (fuel,r) ← uint r
    guard (0<count ∧ count≤r.stop-r.pos ∧ 0<fuel ∧ fuel≤count)
    let (rows,first,r) ← cutLoopRows points count r 1 #[]
    guard (first=count)
    cutLoop n r (out.push ⟨points.toList,rows,fuel⟩)

def learnLoop : Nat → Reader → Array Clause → Option (Array Clause × Reader)
  | 0, r, out => some (out,r)
  | n+1, r, out => do
    let (size,r) ← uint r
    guard (size≤r.stop-r.pos)
    let (codes,r) ← readGaps size r 0 #[]
    guard (codes.all (fun k => decide (2≤k ∧ k<17036)))
    let lits := codes.toList.map (fun k => (k/2,k%2==1))
    learnLoop n r (out.push lits)

structure Packet where
  tags : Array Tag
  cuts : Array Cut
  learned : Array Clause

def decode (raw : Array Nat) : Option Packet := do
  let (nt,r) ← uint ⟨raw,0,raw.size⟩
  let (a,r) ← window r nt
  let (count,a) ← uint a
  guard (count≤a.stop-a.pos)
  let (tags,a) ← tagLoop count a (Array.replicate 18 0) #[]
  guard (a.pos=a.stop)
  let (nk,r) ← uint r
  let (b,r) ← window r nk
  let (count,b) ← uint b
  guard (count≤b.stop-b.pos)
  let (cuts,b) ← cutLoop count b #[]
  guard (b.pos=b.stop)
  let (count,r) ← uint r
  guard (count≤r.stop-r.pos)
  let (learned,r) ← learnLoop count r #[]
  guard (r.pos=r.stop)
  return ⟨tags,cuts,learned⟩

def metrics (parts : Array String) : Option (Nat × Nat × Nat × Nat) := do
  let bytes ← fromBase64 parts
  let p ← decode bytes
  return (p.tags.size,p.cuts.size,p.learned.size,p.cuts.foldl (fun total k => total+k.nodes.size) 0)

end Packing33Pilot.P00.Capsule

namespace Packing33Pilot.P00.Capsule
private def bytesControl := #["AwEIAMwBAST3BQEBHwIBBBwDARsBAQMDGQECBB4dAQMBHAIBAxwDAQIaAQIDggEU4AFc3AFcIVRUYliZAWJdzwFiIp0BmQFQ4gFKHRlZFFQLXd0BGgsaFVZeY2MXG58B","XxubAZYBF9cBVxcTkwHLAYMCEdEBQ0NRgQKLAUALC0vDAUFRhwGHAosBREsHhwEBB4EChwFATIEBA0NECwsLBEcLggFBhQFERAREQYUBAQdHBAEMBEQEAgFBBwcCAgFB","BM0BAgKJAVJIUhKOAQkOCUkGAgOeOPUBuBIA"]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem decodeLiftedCutControl : metrics bytesControl = some (1,1,2,130) := by
  decide +kernel
end Packing33Pilot.P00.Capsule
