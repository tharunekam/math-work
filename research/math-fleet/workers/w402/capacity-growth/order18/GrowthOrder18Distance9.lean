import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder18Distance9

open SimpleGraph

private def blockLengthData : ℕ := 0x1aaadd7798e96adb3adbf91baccb9a39381898a8b2b680b3c1bb6b8f9cc2e5bc5592a2b58

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0xab6d14549c000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (13*i)) &&& 8191

private def blockData : ℕ := 0x1a87c84e42f21b90fc89f170c006a1fa7cfe6f2f93c7c300371b913f1bf0ff89fc4f2c01bc4f62790dd89f613f87fc3742f500d21fa2744e42f21b90fc88e44f9158c5ea03787f89c000738389f85fc37e1ff13c194bf40dc5e8bd87e89c94c279847307ec37617b59ad94bc906e2f45ec3f000086289cc27983f61bb0bd20dad94bd90308e611f89e44fd307f4479827d84f191836b652fa410bc85f43fd09e89e85f437a1fd11e89e72306d6ca8e5fc8de27913c94c1fd11e609f613c5ad9500bd906cc13f86e43756c23d0be30278c0fec1b93eb5b2a017d21c3f21fd84f106f110004653027ac11ec1fc2641f5ad9500bf91a611f17a2f61fa271823983f61bb0bcdf5ad955900bf90da1fe84f44f42fa1bd0fe88f44f36b6547402fa41a211f88f447d1823c604f1826b6547402fe43587e427314c279847307ec37617b5b01ac3f0001c20909cc27983f61bb0bd19940d61bb0dec23eac2fb06f60fec2783933683587ec3fb09ec37b07f611ec27c0400208965edc9989061fb0fd609ec37581fac11d609f0100084ccc3db9333234608e3047181f88478c09e0e4cc8a483442790bc85e20fc84e20bc41b883f108e4fae4cc8ac810bc608fb60dc302786047181f98376179c93eb9332aa2f20423e8604f0c09e1813e1809e1813c249f5c999655514446d847a5617d837b07f613c20280db09ec37b07f611ec27b900073097af20681ab04f61bac0fd608eb04f72000e217775e40241bb0475823ec0fd59823882f8c09e180fc606e50ceebc80c86c13d609ed811e609e20de220008cc604f4c08eb03f3448433baf205236c1fb0fd86e60fc84e3047181f9837617b86775e5640a434607e211e302784540d01a213c41f909c4178837107e211d3022a0120688378c09fbb03f860278603f181b973604540641a20ff608f0200084a3013d3023ac0fdda01cd81150290

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x400c0a02041088a000400100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (86*i)) &&& 77371252455336267181195263

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 18 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x280433

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x38

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (3*i)) &&& 7

private def guardPresenceData : ℕ := 0x800004400010000000400800000400020080

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x8654320

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (4*i)) &&& 15

private def guardWordData : ℕ := 0x50872d03e9f26751

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (7*i)) &&& 127

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 127) ||| (unpackChildren k (bits >>> 7) <<< 20)

private def growthGroup0Data : ℕ := 0x20001005010800200a02004040140500010010148001005012000200a02

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (39*i)) &&& 549755813887

private def growthGroup1Data : ℕ := 0xce5534ce6422f

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0xddf028a339d128ec19108d0d21d1050d150d41f035ab3d460c6c2886698539c661ae2c862d8d360e348e34cd2c8e050f

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (16*i)) &&& 65535

private def growthGroup3Data : ℕ := 0xe310d5cc16d12d0ed98e10f

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (12*i)) &&& 4095

private def growthGroup4Data : ℕ := 0x294040040a241004200e2c580c0006b16002020f259041000f5060081010

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (40*i)) &&& 1099511627775

private def growthGroup5Data : ℕ := 0xd978200206e56830000c205850000d1d5050000c

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (40*i)) &&& 1099511627775

private def growthGroup6Data : ℕ := 0x4e253060010d12243014201088952842020a22283014201022921014200c83002028040b0e35101c00101a1d0834000e102040141011386cf80203113c78e83080111654b80c0206

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (48*i)) &&& 281474976710655

private def growthGroup7Data : ℕ := 0x7ec65050200c10c18068000b90edd030080b9aadc0480206

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (48*i)) &&& 281474976710655

private def growthGroup8Data : ℕ := 0x298f1a28308206f4e1b101080c373321da814300c4c907161c040308121c3870100c

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (54*i)) &&& 18014398509481983

private def growthGroup9Data : ℕ := 0x3c2cd0a854080b

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (54*i)) &&& 18014398509481983

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 82 ≤ i then 7 else
    if i < 56 then
      if i < 18 then
        if i < 7 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-7)) * 8 + 2
      else
        if i < 42 then
          (growthGroup2 (i-18)) * 8 + 3
        else
          if i < 50 then
            (growthGroup3 (i-42)) * 8 + 4
          else
            ((let z := growthGroup4 (i-50); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 72 then
        if i < 60 then
          ((let z := growthGroup5 (i-56); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-60); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 76 then
          ((let z := growthGroup7 (i-72); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 81 then
            ((let z := growthGroup8 (i-76); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-81); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 5 18 i j k E || localOK 9 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 5 18) db mask 9 18 i (rowActions i) = true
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
private theorem page0 : Segment 0 35 :=
  by decide +kernel

private theorem allRows (i : Fin 35) : guardedRowValid db guard 18 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 5 18) db mask witness encoded 9 18 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 5 18) db mask witness 9 18 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 18)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 35) (root := 34) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 5 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder18Distance9

#print axioms Erdos64BoundedCycles.GrowthOrder18Distance9.complete
