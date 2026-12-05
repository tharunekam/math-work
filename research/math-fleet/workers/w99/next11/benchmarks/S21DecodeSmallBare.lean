prelude
import Init.Data.Nat.Basic
import Init.Data.List.Basic

namespace MathFleet.W99.CertStream

structure Cursor where
  chunks : List Nat
  word : Nat
  count : Nat

def byte : Cursor → Nat × Cursor
  | ⟨chunks, word, n+1⟩ => (word%256, ⟨chunks, word/256, n⟩)
  | ⟨[], _, 0⟩ => (0, ⟨[],0,0⟩)
  | ⟨w::ws, _, 0⟩ => (w%256, ⟨ws,w/256,7⟩)

def varint : Nat → Cursor → Nat × Cursor
  | 0, s => (0,s)
  | n+1, s =>
    let (b,t) := byte s
    if b<128 then (b,t) else
      let (hi,u) := varint n t
      (b%128 + 128*hi,u)

def listFrom {α : Type} (item : Cursor → α × Cursor) : Nat → Cursor → List α × Cursor
  | 0, s => ([],s)
  | n+1,s =>
    let (a,t) := item s
    let (as,u) := listFrom item n t
    (a::as,u)

/-- Each node has its branch count plus one, its cutoff, then the child labels and subtrees.
Zero is reserved for an explicit boundary hole. -/
def decode {α : Type} (cut : α) (node : Nat → List (Nat × α) → α) :
    Nat → Cursor → α × Cursor
  | 0, s => (cut,s)
  | f+1,s =>
    let (tag,t) := varint 11 s
    if tag=0 then (cut,t) else
      let (upper,u) := varint 11 t
      let (kids,v) := listFrom (fun c =>
        let (p,d) := varint 11 c
        let (subtree,e) := decode cut node f d
        ((p,subtree),e)) (tag-1) u
      (node upper kids,v)

end MathFleet.W99.CertStream

namespace MathFleet.W99.NextEleven.Stream
open MathFleet.W99.CertStream
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private def block0 : List Nat := [0xb99bff099fecf604, 0xdff7099fecf60306, 0x1958fa6e00407df, 0xadbae50333c9dff7, 0x10193fdcedf04bd, 0xa6df01bd91e1b29f, 0xbd9afbff0101958f, 0x10193fdcedf04d4, 0x8fa6df0193fdcee0, 0x1958fa6e0010195, 0xc9dff702099fecf5, 0xffff0117bbbfff33, 0x207dfdff707ffff, 0x99fecf5099fecf6, 0xbbbfff17bbc08002, 0xf505efbbc0800117, 0x99fecf601099fec]
private def chunks : List Nat := block0
private def fingerprint (u : Nat) (kids : List (Nat×Nat)) : Nat :=
  kids.foldl (fun h c => (257*h+c.1%65521+c.2)%65521) (u%65521)
theorem decode_checked : (decode 0 fingerprint 5 ⟨chunks,0,0⟩).1 = 17491 := rfl
#print axioms decode_checked
end MathFleet.W99.NextEleven.Stream
