import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder19Distance8

open SimpleGraph

private def blockLengthData : ℕ := 0x17a6d1769616e848e8e8587877881857f8290b18d8e6d0a8bfc3b8adb39493d7cabcc27b848828e5ec1977b977c56b8a6849a708a8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0x1d20e124fe50d0000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (13*i)) &&& 8191

private def blockData : ℕ := 0xd43e42721790dc88f170c00350fd1e6f2f93c7c3001b8dc88f8df88fc472c00dc7e89d88ec3fc6f8bf13a1f006b11fa1587e43fb08fc472c034c47223b11da8006ec0f11cd380d511d17a2744e42f21b90fc88e10ab5c0d315c23e2fc4e0001fe0e27e17f0df88e183717a2f184761fa27251823983f61bb0bd70dc5e8bd5308ec3f44e304761bb0bce49410bc85e508e8bf685f437a1fd11ce864b4d217a2fa1ba2fda17d0de87f44739263d1b8dd1b8c4745e611cc1fb0dcca6aa1a437284745ead0be86f43fa239ca1ae821be3746e311f4c23983f61ba514a1a926e3721b9437d308e60fd86e928806a48d70ff86ea11f86fe11da8006940c2ea835a11d17913a27a17d0de87f4474857a5d243486fc4746f8df87ec47d4c23983f61b99a4615e97591a20dfc23d0ddc1b8000129b08e1811ec1b948c2b9342eaba99e188437e23a37c6fc3f6238000129308e60fd86eb41230ae4d0baaea678a2690bf87e8bf17f0dd87e304761bb0bca4615c9a1755d4d24f1446a42390be9484e427105e20dc41fa342ba99e135206843721790bc41b883f108ef1000f615cb9342ba99e13720d21b90bc611d87ea8c11cc1fb0dd85e90ee4d0aea6784c221a437217e984761f8c11d86ec2f39287726857533c26311a43f21b8c47308e60fd86e6487726857533c3526310d21f90dc623e9847307ec3749487726857533c3526511a106e20bc417840dc208ead0aea680784dc81a61bb0bd85f60dec2383a342ba9a01e130883586e20dc3047105ea86047181f98376179bdba342ba9a01e131886b0dc41be8c11c41786047306ec2f2927b74685753403c26511ac3f107e083718238c0fd86e64f6e8d0aea680786a4ca21ac3f107e0837d18238c0fd86ea51edd1a15d4d00f0d499c46a2f108e89d1390bc86e43f22389700d711f87fa11f87ef80de23a2fe1ff2a27308f8df17e27466503788e8bf87e89cc23b0ff1be2fc4eae2cda0dc6f8df5c6fc3718271662436220008a242f2179179411e85f437a1fd11f4e2e09c59991a43721b886e106e20fc423ec5c5c138b313523717e2f62fe17f0df88e104e2cca2c8690bc85e45e5047a17d0de87e51504e2cca348d237e23a2f308ec3fc6f8bcd598d740dc7ecb8df86e2eacc6a48360400102121b9179411e85f437a1fd11f537b756635643486f8fc8dec23e8c11cc1fe37c5e722f6eacc6b48c6fb8df717f0bf86fc470917b756635a4d61f886f3047d0c08e303f61ba7b75663526a4371bb17f0bf86fc470eacca26ac83486e45e5047a17d0de87e9e9d59944d690

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x101004000020400020010060a041088a00000000000000000008010001800401828104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (166*i)) &&& 93536104789177786765035829293842113257979682750463

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 19 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x198e28a0d1d

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x1c0

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (5*i)) &&& 31

private def guardPresenceData : ℕ := 0x100040800000201001000200000080200001100008008044000200201000008002040000000200500004008020000

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x358bd693941cc524e628c20

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (5*i)) &&& 31

private def guardWordData : ℕ := 0xa6a4b19f72b0b99b9895af66ae8dac5fabb683aa7f7cb35bb2a879

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (8*i)) &&& 255

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 255) ||| (unpackChildren k (bits >>> 8) <<< 20)

private def growthGroup0Data : ℕ := 0x200080040a010200502

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (37*i)) &&& 137438953471

private def growthGroup1Data : ℕ := 0x2ce361a2f941cd

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x3567a283436070b2bc2cb2087c4e60e0d8b81c6f33928c64a282a8ccf2288c8c4f2287c8be072e1ac11cb0d7acae0e0d91c34eb28838346b0d72c15eb1f1b87e0e048ac15f1041b83470021ac1a4e078381e4e057b8164e4f8b8122e046381452076bc15af043b811ee101c0162d0e7b80e2c

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0x285a427183943a49a44d8b6821c4da2ce7b7033c1a210f4668a3811a10e0e307381dc0ce

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (13*i)) &&& 8191

private def growthGroup4Data : ℕ := 0x194a0100818128c00050682500000a0d218f000141a6e6c1400020a0a02800091a9a85000120d0b08200181a160440030d0c82800050685860000c0b0d060001861280100818a07c40008716498000a0d908f000141a1a1a004083e386000050682460000a0d0c8a008040c0c0c0c000384c4c21000309428000a0d4f4f060001c0808088003410104800038484890000e4b49088001e949205000441c2028000700a28030011

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (43*i)) &&& 8796093022207

private def growthGroup5Data : ℕ := 0x52a6280001d144100201c7a18900006

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (41*i)) &&& 2199023255551

private def growthGroup6Data : ℕ := 0x1d64580400506850403042100e745c3f048040c80800a240400cf8f8144c000185040204210120a0c0809400253cb8740802834f4f0ec4802039c100403004070504050e0001134df32010881834342c2880040686868700008976c9600c040cdcda141500029ada82828010534dbb00800a0d0d2d261420006544c1a084400c9c3498148001820202081010e250424042021c262602308001834107c1080873144b00800a0d060606094000e0c0c0c1084038101010210809308f0f0b0000e878608060080e3a380828010386c68104802070403008c200060404040c4001d0503001880018101010190006818202060100e030404084201c08fcfa1880018101010300807020202042100e424d4c060011c060a2a110101d040d0438000722bbbb030100e

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (51*i)) &&& 2251799813685247

private def growthGroup7Data : ℕ := 0xe69eac210081a755550400506b3bc29084020664ad51140080eca460820028358d3d40420103442f0c8800a0d5d4e4e144000cb0848a3400019ea9d1c300203aba424070000e

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (51*i)) &&& 2251799813685247

private def growthGroup8Data : ℕ := 0x9a71b89c00c440c5050e0de1424048a5a01090508087425ada0b8620086040404040c0211c0808080810842381d7018045900032d01acd4870100e

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (59*i)) &&& 576460752303423487

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 186 ≤ i then 7 else
    if i < 87 then
      if i < 14 then
        if i < 3 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-3)) * 8 + 2
      else
        if i < 65 then
          (growthGroup2 (i-14)) * 8 + 3
        else
          (growthGroup3 (i-65)) * 8 + 4
    else
      if i < 121 then
        if i < 118 then
          ((let z := growthGroup4 (i-87); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
        else
          ((let z := growthGroup5 (i-118); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
      else
        if i < 167 then
          ((let z := growthGroup6 (i-121); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
        else
          if i < 178 then
            ((let z := growthGroup7 (i-167); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
          else
            ((let z := growthGroup8 (i-178); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 6 19 i j k E || localOK 8 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 6 19) db mask 8 19 i (rowActions i) = true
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
private theorem page0 : Segment 0 51 :=
  by decide +kernel

private theorem allRows (i : Fin 51) : guardedRowValid db guard 19 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 6 19) db mask witness encoded 8 19 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 6 19) db mask witness 8 19 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 19)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 51) (root := 50) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 6 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder19Distance8

#print axioms Erdos64BoundedCycles.GrowthOrder19Distance8.complete
