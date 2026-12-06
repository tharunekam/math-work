import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder17Distance7

open SimpleGraph

private def blockLengthData : ℕ := 0x5144465c6c6a636761836dcb98527488d9d8286898da9a8527e8595a5af909f8ef7ecacd61668173abb38a796f5d648b8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0xc17c7791b0000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (13*i)) &&& 8191

private def blockData : ℕ := 0x6a1f21390bc87f171800350fcfe5f278f8c00371b90ff87fc3f5800dc7e89d87f8df17e273ec00d45e89d1390bc86e43f38552e00dc5f89c001850389f85fc3f0c03717a2f61ff2a27307ec2f3c06e2f45ec3f44e60fd86ec2f4c0d21790bd17ab42fa1bd0fcf06a3746fa8de86f43f830500213aa58050d21b90dc86ea8837107fad5355031be37c6ec68c4a41a8642786fc3f63462520d43212c68435d0dc6f8df1bb1a312906a1909e1bf0fcca986ba0de1b90de85e303f456a03441ba2fa5a17d0de87e98984ac903486f8dd1bb5307ec3773716761502b1ee40437dc6e8dc0001044c1fb0dcdc59d8540ac7b9021fee3f47e30fcbdc59d998540ac78443441bf0de86eb03f4e2cec2a078563c220107fc3fa1fb6c1fc238b3b0a81e158f0886e3721bd0df4c1fb0ddcd9d8540d4ac7b903771b90de86e0001f260fd86edd19d8540d4ac7844043f21f883f21be8837107fad6e8cec2a06a563c221ac3791585ec2fb07e3006b0fd86ec37b07ec40063825e948ba01ac3f61bb0dd607ec4006282eb4948a480db07ec3f61b983fd484e303f61792d25229206d83f61fb0dcc1f909c607e60dd85e6e0b4948ac8085e42f6b8c00119d217e882f106e50702e0b4948bc86b5d8001f8ebb03f105e180fcad252295b20688376b9800213a42fd105e20dcb7ad252295d2083f6b8c00119d6c1800212437106e20fe00801095683806f5a4a452b110d6b0fc42f181fb0dcad69512914ae90340001f2c3f10bd45239ace860f9181fb0ddba2d2a252295f2021b90dd45239ac3a1846641b90bf441788372e8b4a8948a57c8690bc84e427105e20dd982803486f60fc45181f98372d30500d21f90dc85e42f106e20fd955964c3406883fd641b8001b42180fc564c340d7a0007c90fc86f60fc000d9d181f983746f593024020fc207e43f21be90bc85f20de41f8000e946f5930243487e437b07e0006c8c0fcc1bc595430240d107e20dc417882f081fe5946302406883f106e20dc207e6f594630240d217d837181fb0bc9e98680690bec1b98376179553d30240690dc86e20dc41b883fd536764553d30a40

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x40004000104010002002018504222800000080000004010002002058504222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (132*i)) &&& 5444517870735015415413993718908291383295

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

private def groupPresenceData : ℕ := 0x3c2f05f0e9

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x200

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (5*i)) &&& 31

private def guardPresenceData : ℕ := 0x90040000200081010400020000000800004004020002040190000c80007010010000080800880008060002080201001000008010

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x9648a07de75b6564cf38c287143080

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (6*i)) &&& 63

private def guardWordData : ℕ := 0xd1d0cfc591908fa98c48a8cecd8945cccbcac9c8d4b5b4b3b2688283302fd3c4c2c7c6d2a1c1c09b

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (8*i)) &&& 255

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 255) ||| (unpackChildren k (bits >>> 8) <<< 20)

private def growthGroup0Data : ℕ := 0x8200282020100041480040010510010004160004001050400800a08001400105

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (38*i)) &&& 274877906943

private def growthGroup1Data : ℕ := 0x1a98e699275c1e5

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x3e1a9286a3e629298a111a8460a0872839ca0f51444654d1a92c6a4c6b039704a6b039d00e51511ae092bc258fba2a849900233c39ea061b4fccf0b5bc2d700a82ceccf0982c146a106c0106a0f74021ea12814216f0f7c021f002338494e10728410a0f69449c72a3943d6e0979420cd0c5b840ee0f6b88ce50d33431ea0c6bc31ed096943de50a241812f5f33c24d0084bc3d6f0d6a824ef0a34028cf

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0x49607b1bdc8ee467223d0dc12e3951baa15614b0a5412c3ca58f0a78bb889c1a71d288a825a20d0a7081568a12c

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (13*i)) &&& 8191

private def growthGroup4Data : ℕ := 0x121201008061c2603000296560088002abab01100055555022000aa8a8044001545440880063a3a011000d5050022001a9e9c04400142238044001a6a581100050f0f022000b1714048004044480300078907814000c88bc01100061e1e0c00014f8f4108007b5d2801040f0a0a040081e12040042034b994020207b297004040f0a0f020200a141a060001d759c02200757848180007097c020200a1e1e0900039918c0a0007050480410050d0a018000ebab80410038342c00a0028504806000a

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (43*i)) &&& 8796093022207

private def growthGroup5Data : ℕ := 0x8d6705000079ae6040082ce8141000829c0202001050a6a042001e62200c000360188120002bcb10300005a09f020200b56380a0001c6d780900053b84820100e0a0904400142a12088002a696c0a00050a04824000c

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (43*i)) &&& 8796093022207

private def growthGroup6Data : ℕ := 0x261c240120414907090028105241c240820414787dd834000c10100e0c4003478787838000c241c0a0220414907020048105201e82030102a0439e0310006241606044043890581811010d2410240c01029b1a89030040a6866640480840f16c0810181014142005800294139282410094240020580028f8f3d00418101212200980028b0d0c805100e

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (50*i)) &&& 1125899906842623

private def growthGroup7Data : ℕ := 0x24dd6481402053f336183010050a651006400155a20f60820832aa78601208053b4ece0290005

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (51*i)) &&& 2251799813685247

private def growthGroup8Data : ℕ := 0xbf9998530180a157d2ea52c028142a56f54a501402853837373700e040f6e72727102c081d726c840a060142ae0d908100a02855bdbdb030218105a7696d050300a154cd2d808050142890adf4a412a00713571312834100a

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (59*i)) &&& 576460752303423487

private def growthGroup9Data : ℕ := 0x16309490c0b0102ac28dfd8419080556513c30826100a

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (59*i)) &&& 576460752303423487

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 213 ≤ i then 7 else
    if i < 154 then
      if i < 20 then
        if i < 8 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-8)) * 8 + 2
      else
        if i < 90 then
          (growthGroup2 (i-20)) * 8 + 3
        else
          if i < 118 then
            (growthGroup3 (i-90)) * 8 + 4
          else
            ((let z := growthGroup4 (i-118); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 192 then
        if i < 170 then
          ((let z := growthGroup5 (i-154); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-170); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 198 then
          ((let z := growthGroup7 (i-192); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 210 then
            ((let z := growthGroup8 (i-198); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-210); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 5 17 i j k E || localOK 7 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 5 17) db mask 7 17 i (rowActions i) = true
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
private theorem page0 : Segment 0 47 :=
  by decide +kernel

private theorem allRows (i : Fin 47) : guardedRowValid db guard 17 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 5 17) db mask witness encoded 7 17 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 5 17) db mask witness 7 17 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 47) (root := 46) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 5 db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder17Distance7

#print axioms Erdos64BoundedCycles.GrowthOrder17Distance7.complete
