import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder17Distance9

open SimpleGraph

private def blockLengthData : ℕ := 0x6a5f67798c948abad8fb4a37f878aac806b8d98bc55928

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0xbf692d000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (12*i)) &&& 4095

private def blockData : ℕ := 0x350f909c85e43721f913e2e1800d43f4f9fcde5f278f817a801b8dc89f8df87fc4fe27917a803789ec4f21bb13ec27f0ff86e85ea01a43f44e89c85e43721f911c89fcac62f501bc3fc4e0003a8713f0bf86fc3fe2783297e81b8bd17b0fd13aa613cc23983f61bb0bdacd6ca5e48317a2f61f800042513984f307ec37617a41b5b297b21bc4f227aa60fe88f304fb09e2d6ca805ec82609fc3721bed847a17c604f181fd83727d6b65402fa43687fa13d13d0be86f43fa23d13cdad951d00be906b0fc84eca613cc23983f61bb0bdad80d61f8000e21213984f307ec37617a33281ac3761bd8475585f60dec1fd84f07266d030fd87f613d86f60fec23d84f80800424b2f6e4cc4868c11c608e303f108f1813c1c99914906d84725617d837b07f613c20280db09ec37b07f611ec27b90007625ebc81a06ac13d86eb03f5823ac13dc8003a5ddd7900906c11d608fb03fd9823882f8c09e180fc606e50ceebc80c868c0fc423c604f08a81a034427883f213882f106e20fc423a604540240

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x2000400100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (86*i)) &&& 77371252455336267181195263

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 17 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x184d

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (3*i)) &&& 7

private def guardPresenceData : ℕ := 0x400010000080000000400400008000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x2c688

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (3*i)) &&& 7

private def guardWordData : ℕ := 0x28479f3a2cd

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (7*i)) &&& 127

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 127) ||| (unpackChildren k (bits >>> 7) <<< 20)

private def growthGroup0Data : ℕ := 0x800400405000a002028080802988040401405000200a02

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (37*i)) &&& 137438953471

private def growthGroup1Data : ℕ := 0xa1ad10635cf

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x35ac051039f0918a35ee1c8d1e0d7daa7dae19ee2106dda621101d0c19b028f00d6624ac2486c88e1da8320d25eb248d20c81cd0

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (16*i)) &&& 65535

private def growthGroup3Data : ℕ := 0x10630f14c0cc28610b86e166146

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (12*i)) &&& 4095

private def growthGroup4Data : ℕ := 0x243820020a284822000d850008800d204028000bd4500c000c7040000c0b683804100c217000140c2040202006

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (40*i)) &&& 1099511627775

private def growthGroup5Data : ℕ := 0x32c41200040a80084003c4aa044000a29802010052ab4180005c478080083852c048000c295021000f

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (41*i)) &&& 2199023255551

private def growthGroup6Data : ℕ := 0x29427041040d33a4a0c0081a344e41801031a78e814200c6c4850082216b0c180080c353144802810322401014080b

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (47*i)) &&& 140737488355327

private def growthGroup7Data : ℕ := 0xbaf6608c0029eed4830100c

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (46*i)) &&& 70368744177663

private def growthGroup8Data : ℕ := 0x95264380311016da33408064102a1417f3000cc07be7aae58042a0e

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (55*i)) &&& 36028797018963967

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 81 ≤ i then 7 else
    if i < 50 then
      if i < 15 then
        if i < 6 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-6)) * 8 + 2
      else
        if i < 41 then
          (growthGroup2 (i-15)) * 8 + 3
        else
          (growthGroup3 (i-41)) * 8 + 4
    else
      if i < 67 then
        if i < 59 then
          ((let z := growthGroup4 (i-50); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          ((let z := growthGroup5 (i-59); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
      else
        if i < 75 then
          ((let z := growthGroup6 (i-67); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 77 then
            ((let z := growthGroup7 (i-75); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup8 (i-77); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 5 17 i j k E || localOK 9 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 5 17) db mask 9 17 i (rowActions i) = true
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
private theorem page0 : Segment 0 22 :=
  by decide +kernel

private theorem allRows (i : Fin 22) : guardedRowValid db guard 17 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 5 17) db mask witness encoded 9 17 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 5 17) db mask witness 9 17 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 22) (root := 21) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 5 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder17Distance9

#print axioms Erdos64BoundedCycles.GrowthOrder17Distance9.complete
