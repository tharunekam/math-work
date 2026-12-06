import CachedGrowth

namespace Erdos64BoundedCycles.MatrixOrder16Distance9

open SimpleGraph

private def blockLengthData : ℕ := 0x6a555d6f828a9b81878d8e71959c5f8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (123*i)) &&& 10633823966279326983230456482242756607

private def blockStartData : ℕ := 0x3ab000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (11*i)) &&& 2047

private def blockData : ℕ := 0x350f909c85e43721f913e2e1800d43f4f9fcde5f278f86006e37227e37e1ff13f89e5803789ec4f21bb13ec27f0ff86e980690fd13a2721790dc87e44722792b1b01bc3fc4e0003b1c4fc2fe1bf0ff89e0caa062f45ec3f44fa613cc23983f61bb0bdacd6cba0e27913f4c1fd11e609f613c5ad9500906b0fc84fa984f308e60fd86ec2f6b17a80d61f8000e4484e613cc1fb0dd85e8cc5fa030dd86f611f585f60dec1fd84f072662f241b611f5617d837b07f613c2017e80db09ec37b07f611ec27b90007497af20179202c13d86eb03f5823ac13dc8003a5ddd7900bd9068c0fc423c604f08a805e480

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x2000400100302808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (86*i)) &&& 77371252455336267181195263

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 16 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x97

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (3*i)) &&& 7

private def guardPresenceData : ℕ := 0x1000008000000400002004000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x4688

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (3*i)) &&& 7

private def guardWordData : ℕ := 0x3ae7be35

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (6*i)) &&& 63

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 63) ||| (unpackChildren k (bits >>> 6) <<< 20)

private def growthGroup0Data : ℕ := 0x50010160200a02

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (30*i)) &&& 1073741823

private def growthGroup1Data : ℕ := 0xa3b6ef8cd

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (4*i)) &&& 15

private def growthGroup2Data : ℕ := 0x19c35b9a36a388625cad316569b0d30de84a0c969884795ac2acd133c856216f339a32350d41c8e

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (15*i)) &&& 32767

private def growthGroup3Data : ℕ := 0x9b088338e8

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (10*i)) &&& 1023

private def growthGroup4Data : ℕ := 0x53c0420030c18102006db20240030c30110006bac0108032aa004080b80c044002882811000621a018003cc2814000c

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (38*i)) &&& 274877906943

private def growthGroup5Data : ℕ := 0x128c0a0007630814000c

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (39*i)) &&& 549755813887

private def growthGroup6Data : ℕ := 0x2a07c0850061418e0520032a113006200a39e700c0808

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (45*i)) &&& 35184372088831

private def growthGroup7Data : ℕ := 0x290e4022200bbde1011040a

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (45*i)) &&& 35184372088831

private def growthGroup8Data : ℕ := 0x134bb302a400cedb656046401680c69c01c802cc64a08140c0b

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (51*i)) &&& 2251799813685247

private def growthGroup9Data : ℕ := 0x65b611013040a

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (51*i)) &&& 2251799813685247

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 60 ≤ i then 7 else
    if i < 47 then
      if i < 12 then
        if i < 3 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-3)) * 8 + 2
      else
        if i < 33 then
          (growthGroup2 (i-12)) * 8 + 3
        else
          if i < 37 then
            (growthGroup3 (i-33)) * 8 + 4
          else
            ((let z := growthGroup4 (i-37); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 53 then
        if i < 49 then
          ((let z := growthGroup5 (i-47); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-49); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 55 then
          ((let z := growthGroup7 (i-53); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 59 then
            ((let z := growthGroup8 (i-55); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-59); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def matrixProgram : ℕ → ℕ → ℕ :=
  W402.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := matrixGrowthGuard matrixProgram growthWord 5 16 i j k E || localOK 9 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

private abbrev Good (i : ℕ) := enhancedPairedRow (matrixGrowthGuard matrixProgram growthWord 5 16) db mask 9 16 i (rowActions i) = true
private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)
private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=
  join (P := Good) (offset := a) (left := l) (right := r) hl hr

private theorem eightBlocks {a : ℕ}
    (h0 : Segment a 16)
    (h1 : Segment (a+16) 16)
    (h2 : Segment (a+32) 16)
    (h3 : Segment (a+48) 16)
    (h4 : Segment (a+64) 16)
    (h5 : Segment (a+80) 16)
    (h6 : Segment (a+96) 16)
    (h7 : Segment (a+112) 16)
    : Segment a 128 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem page0 : Segment 0 15 :=
  by decide +kernel

private theorem allRows (i : Fin 15) : guardedRowValid db guard 16 i = true := by
  apply enhancedMaskedRow_sound (matrixGrowthGuard matrixProgram growthWord 5 16) db mask witness encoded 9 16 i
  apply enhancedPairedRow_sound (matrixGrowthGuard matrixProgram growthWord 5 16) db mask witness 9 16 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 16)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  matrix_growth_search_conclude (total := 15) (root := 14) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller matrixProgram growthWord 5 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.MatrixOrder16Distance9

#print axioms Erdos64BoundedCycles.MatrixOrder16Distance9.complete
