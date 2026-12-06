import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder18Distance8

open SimpleGraph

private def blockLengthData : ℕ := 0x5e4d5169616e828c968780858086a3a288493957279bb8564a4ba86a59e7edc9a8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0x44152ac000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (13*i)) &&& 8191

private def blockData : ℕ := 0x1a87c84e42f21b911e2e18006a1fa3cde5f278f8600371b911f1bf11f88e5801b8fd13b11d87f8df17e2743e00d623942b0fc87f611f88e5806988e447623b5000d181e239a701aa23a2f44e89c85e43721f911d455ae06b2b847c5f89c0003cc1c4fc2fe1bf11c306e2f45e308ec3f44ea8c11cc1fb0dd85eaf4a18bd17e984761fa271823b0dd85e724f5a371ba37188e8bcc23983f61b995e8d74086e508e8bf685f437a1fd11ce51e8d491ae1ff0dd423f0dfc23b5000d50617541ad08e8bc89d13d0be86f43fa23a42aee810df88e8df1bf0fd88fa611cc1fb0dccd230aba48217f0fd17e2fe1bb0fc608ec37617948c2aea4b235211c85fa909c84e20bc41b883f426503421b90bc85e20dc41f8847788007a2b92650690dc85e308ec3fd1823983f61bb0bd21c9b43420dc417882f081b8411d5009b40d30dd85ec2fb06f611c1d1c90099906b0dc41b8608e20bf430238c0fcc1bb0bcdedd1c9009a90d45e211d13a2721790dc87e447129e2806b88fc3fd08fc3f757533c2406f11d17f0fc95139847c6f8bf13a34332ba99e5206f11d17f0fd13984761fe37c5f89d5c9c5a1995d4cf0441b8df1bee37e1b8c13938b4332ba99e1886e2fc5ec5fc2fe1bf11c209c9c5a1995d4d44f144348df88e8bcc23b0ff1be2f35686657533c35e40dc7eae37e1b8bab934332ba99e1a98836040010921b9179411e85f437a1fd11f4dedd5c9a1995d4cf0d544371bb17f0bf86fc470eae4d0ccaea6a2786aa20

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x40100000810000800401828104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (115*i)) &&& 41538374868278621028243970633760767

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

private def groupPresenceData : ℕ := 0x502433

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (4*i)) &&& 15

private def guardPresenceData : ℕ := 0x20000020004020020100100000800006000810000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0xba865410

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (4*i)) &&& 15

private def guardWordData : ℕ := 0xe5434ecc9af85edb26cd6

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (7*i)) &&& 127

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 127) ||| (unpackChildren k (bits >>> 7) <<< 20)

private def growthGroup0Data : ℕ := 0x200080040a001400205

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (37*i)) &&& 137438953471

private def growthGroup1Data : ℕ := 0xd6f498f1831ae

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0xc3bc61d60de77106835bdb41a31cb0637037b03b1cc60e0435af7b1741834eb16560b83063d8a46e8ef5a71b80bd6320c0703a31b8441c0cc80af64633229dc74ee0b13038381b1c0cee06270579c49dc0e061066137b823581ccf7c38068b42bdc0dee

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (17*i)) &&& 131071

private def growthGroup3Data : ℕ := 0x6b29c6699aedb36ad9ba4e8246c

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (10*i)) &&& 1023

private def growthGroup4Data : ℕ := 0xd4f0000a0d10c40010872d58080101e64b060000e14584200060a1821000320400c0003a9d2020201c6038120006

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (41*i)) &&& 2199023255551

private def growthGroup5Data : ℕ := 0x914060000c4c30300003c8881004038a400a0000c3de8500006

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (41*i)) &&& 2199023255551

private def growthGroup6Data : ℕ := 0x780dd8004a0dd1c738002a0d68cc404202063468184220066139580602065556a030080c9b8f10002a0d060c4030200e4488184220064380280602060a1428300407060c1862000e0776e062000638685020120d36685002120d3266d044080c06201830008e09629030100e870a0822020d060c1830008e7e468830100e

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (48*i)) &&& 281474976710655

private def growthGroup7Data : ℕ := 0xcd94f8400a0dc328f8400a0d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (48*i)) &&& 281474976710655

private def growthGroup8Data : ℕ := 0x353a72dc1221034f06959021210ebfbf71b0c4010c0c183061804238183060c2108470eb75c18320086

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (55*i)) &&& 36028797018963967

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 115 ≤ i then 7 else
    if i < 72 then
      if i < 14 then
        if i < 3 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-3)) * 8 + 2
      else
        if i < 61 then
          (growthGroup2 (i-14)) * 8 + 3
        else
          (growthGroup3 (i-61)) * 8 + 4
    else
      if i < 86 then
        if i < 81 then
          ((let z := growthGroup4 (i-72); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          ((let z := growthGroup5 (i-81); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
      else
        if i < 107 then
          ((let z := growthGroup6 (i-86); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 109 then
            ((let z := growthGroup7 (i-107); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup8 (i-109); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 6 18 i j k E || localOK 8 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 6 18) db mask 8 18 i (rowActions i) = true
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
private theorem page0 : Segment 0 32 :=
  by decide +kernel

private theorem allRows (i : Fin 32) : guardedRowValid db guard 18 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 6 18) db mask witness encoded 8 18 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 6 18) db mask witness 8 18 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 18)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 32) (root := 31) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 6 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder18Distance8

#print axioms Erdos64BoundedCycles.GrowthOrder18Distance8.complete
