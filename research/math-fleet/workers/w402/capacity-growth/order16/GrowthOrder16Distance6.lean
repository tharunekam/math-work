import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder16Distance6

open SimpleGraph

private def blockLengthData : ℕ := 0x453c4555515c5b5a557b7998880b583596e9d5c62795f9b80a7add6658b5c184874c46524e5945896e939bc04388995525b445f6976979dc17180c74e338

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0x1baeba83bd0ef6000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (13*i)) &&& 8191

private def blockData : ℕ := 0x350f909c86f1718001a87e6f278f8c001b8dc86f8df86eb000d44e89c85e437d854cc006e27001590389f86e3003717a2f44f62b0dd85e99803717a2f000648289d86e580690bc85e22a27a17d0dcb01a42fc5e8bc9586ec2f2c046fa8dd1bab437728600750ea4dc54143746e8df4a0ddca1801d3a6e2cba021b90dc86e106ee0801d2a722004254ee283a0d551ba37a1bd0dd2e52c00ec756cb14021b90dc0003e441b88374b920074a9d1001f2b7732cd06a9d1001f2c3761beed837b06e194b340dc5e42fa17b0dd85e8ad40690dc86e437d106fab6c6c456481b8df1be3752c6249c7463e786e536362362b640de1b90de45a17d837244a00d0837610031c15e4a47222403520df9513d0be86e56951291c8a901a25308019356951291c8a901afa0008490bf717a2f5585e5d56951291c8b90690df1ba37d61bc755a56544a472211035f400109106fbc37a1bd8372eab4a8948e5844220d217a4836b16e861f38bd17eb0bcad2a26a5239172010df5241bd8b7430f9e1ba37782007cb0dd39c5695135291c88441a258c00c9ab4a8948e5645c80d6bb0003e771790be85ec2f2ce8e7a726a6856442ea206b5f8001f38dc86f437d61bb738b3a39e9c9a9a15910bb883741ba27a17d0dc9e9c9a9a14910b88803485f8bd17b0bca49e9c9a9a14910b98806909c21586ec2f4cc006800af0484ec375801ac3761bc8ac2fb06e3006986ec2006382bc8aa01a61bf2909cc1bb0bd22a80d1298400c9ac68ba035f400109217e90bc85ea882f2eac68a483441b90dc86fb20de3ab1aaa2b206be80021220df441b8837081b97563452b641a42f490ad5b1d183e485e42fd105e58d351490086fa9215eb63a307c90dc86e20dde0801f29ce0c69a8ac8344b180193514b3406b5d8001f3a42f217882f105e59d14b09035afc000f921b90dc41b8837d6e7067452c641a42f217909c417927500690bec1b983761794927d00d51585f60dc112800d61baa005182586a60444801ac375400a106209e9a98115200d186e4a427617a4c413d353022e403410bda2006e260dd3569593104f4d4c088c4068d217b4400d44c1bd685a564c413d353022510086e437217ad8300109dd105e5d9a169593104f4d4c089c41a082f181b84c413d35302c221100d04178c0dcad29a6209e9a9816112880d106e20dd6c3000f9d105e20bc322d29a6209e9a9816113881b60dc84ec2f89c8b4006882f09c8b400

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x200080200010800801018a1110040000002020010020b14222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (99*i)) &&& 633825300114114700748351602687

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

private def groupPresenceData : ℕ := 0x7ec5fd05fd065

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x200

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (5*i)) &&& 31

private def guardPresenceData : ℕ := 0x10008180000c000020008300cc00040040208000002008200050000088000602000010030000140400400000010041000280000440003010000080180000a02002000001000068001300000800

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0xef8db5caeb2aa6796381f75a65859448f38c2481c4040

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (6*i)) &&& 63

private def guardWordData : ℕ := 0xdff7aedcdedde6f557a9dab9e5c4f4c3a7c1a49f9e3c3bfefd99d6d58df3fcd3f2f1e3a19f9e3c3bfbfa99cdcc7feff9caeeede1c7ebeae9e7b6b56d

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (8*i)) &&& 255

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 255) ||| (unpackChildren k (bits >>> 8) <<< 20)

private def growthGroup0Data : ℕ := 0x201000a1200080050a000400284400400085400200042c00100021440080010a4002001420202000428401000214008400284001400085

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (37*i)) &&& 137438953471

private def growthGroup1Data : ℕ := 0x359acfdeb

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (4*i)) &&& 15

private def growthGroup2Data : ℕ := 0x114b041ec3d53981ac606bc5069136244ca90d7296dac131a5658f0f6be41cb561bc488f102bc348f526a854a95023c4daa4e6ac41e31063c358b7b1a84c6a0d1ac586b8a5b8556a0d1a8398a1c58c5963155a4414f2f538f5ca0d5b83d4d105b44d2d7b2a8492a136ac4d49137244caa0d2ac58ab2f4a8bd490d5a8352a127a4388f785b8516a0d2a8412b0e6a895650f6ac5965145a434ae0e238396c0e62c09a90d5b0458b115b8408f6b6a83d2e1622c494b

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0x9aa4d7072e957b0dc06a53525ba4ea26c38fc1686e427683501a74b0e687aaf1a20d34699b435420a10764ba558ea5ec5933891c2250d2ca2441620ce04da30614d2c6868bb43941eb

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (13*i)) &&& 8191

private def growthGroup4Data : ℕ := 0xaae000030e155a000061d615e04800383d88030007b087814000c5fad00a001c2a2a048002c34340900050707012000b5c5a0240016201a00208399998050005d326805000a0f0f014000a2222028000e3a0c0090068b0901001098586005001d0906004403448480440049f9f008800f120d011001224260030034384c042006bd33808400a0e0f01800121e1e008083c483c044004bdbd009000a16120200812e6e8012003834340180070686803000d

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (43*i)) &&& 8796093022207

private def growthGroup5Data : ℕ := 0x837811000ed9c20280014215004010253e3c0a00056a07010200d48970220007357a050002c42000c0004e587010100d3297022000a6372042002441bc088005113901100092271024001234de044003069b8090005e28c811000c

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (43*i)) &&& 8796093022207

private def growthGroup6Data : ℕ := 0x1b9f1b603008297ab5780d00052ed556004820e5c5aaa026001c1d561c068002c40404004410788872600a04094141a001180113b380a022102ce0de600460019b1a88008c00302120d00882101a241400610391914a001408787070781c000a2323a0011800f3b3812022042c383c480640049c1bcc008c005363510011800a02241a011101c34481c00c087151494004840f0e0e110340015716ee000c1038343414018207090909005020a

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (51*i)) &&& 2251799813685247

private def growthGroup7Data : ℕ := 0x1ed88b00600829564a440c40058825c0818800947898801a00122073020620024adddd8058004b635008060407

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (51*i)) &&& 2251799813685247

private def growthGroup8Data : ℕ := 0x1957d918c0d2002d9875958816010b10100d1000e021e2020202001c043d51514d44050187bf464585809840d30a3132e02380061a265a24047000d11103f440f00053f3ebe04009810d3096132e023800a1a265a2404700149c9f20440f0005010f0f030060509021e1e0300a0a124235d008061041718807c14098207498e8e0d80b020d

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (59*i)) &&& 576460752303423487

private def growthGroup9Data : ℕ := 0x35e0a0b900c6001e74ddf0601884032c79bfba030821b9f0505c406300173a6ef8100c4082963cdddd018440d

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (59*i)) &&& 576460752303423487

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 255 ≤ i then 7 else
    if i < 180 then
      if i < 22 then
        if i < 13 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-13)) * 8 + 2
      else
        if i < 102 then
          (growthGroup2 (i-22)) * 8 + 3
        else
          if i < 147 then
            (growthGroup3 (i-102)) * 8 + 4
          else
            ((let z := growthGroup4 (i-147); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 224 then
        if i < 197 then
          ((let z := growthGroup5 (i-180); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-197); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 231 then
          ((let z := growthGroup7 (i-224); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 249 then
            ((let z := growthGroup8 (i-231); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-249); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 8 16 i j k E || localOK 6 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 8 16) db mask 6 16 i (rowActions i) = true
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
private theorem page0 : Segment 0 60 :=
  by decide +kernel

private theorem allRows (i : Fin 60) : guardedRowValid db guard 16 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 8 16) db mask witness encoded 6 16 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 8 16) db mask witness 6 16 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 6) (cap : Fintype.card V ≤ 16)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 60) (root := 59) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 8 db witness [0,1,2,3,4,5,6]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder16Distance6

#print axioms Erdos64BoundedCycles.GrowthOrder16Distance6.complete
