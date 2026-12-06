import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder20Distance9

open SimpleGraph

private def blockLengthData : ℕ := 0x352aaeb7c44449c9c5cf53d4d1c8ca5244ca4d6eba3dab99ccc71c15af098e3a294a99eb8841dceeb55aa5a0f683ba9b4c45d23517310a45327d88c473b1144a253c6dbca8532ca60166e660ae5b49c36a453cc476bf5e7827c48000bcd6ccdbe3ea438094a99ccfb6a697ad8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (147*i)) &&& 178405961588244985132285746181186892047843327

private def blockStartData : ℕ := 0x119b5ee3b0a846b25f445888000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (15*i)) &&& 32767

private def blockData : ℕ := 0x1a87c84e42f21b90fc89f170c006a1fa7cfe6f2f93c7c300371b913f1bf0ff89fc4f2c01bc4f62790dd89f613f87fc374c03487e89d1390bc86e43f223913d50563603787f89c0007260389f85fc37e1ff13c303717a2f61fa27d14c279847307ec37617b5b06e2f45ec3f0000858289cc27983f61bb0bd30d308e611f89e44f114c1fd11e609f613c71a213c85e42fa1fea89e85f437a1fd11e89e73ca10bcc23e2f45fac3f18278c11cc1fb0dd85e76b3da108fa304f1827f11e88f1813e30278c13c6d67964969847c5e42f5685e304f1823983f61bb0bce79334309e613cc279304fd648500094b66da793096984f309e4c13e609ec90a0012934cf2ca61268c13c609fc47108f1813e30278c13c6f67965319690bc85f43fd09e89e85f437a1fd11e89e68ea344238c13c609fc47a23aa30478c09e3468fa0c13c85f8bd17ed83f0c09e3047307ec37617958d1a392d217e2f45f1813ec1f8604f1823983f61bb0bca8d511c93789e44f185307f4479827d84f140506cc13f86e437516c23d0be30278c0fec1b941bea0121bc3f21fd84f106f1100044c14c09eb047b07f099190837d40a46883f906e213e87faa27a17d0de87f447a2795548c841bea072483fd707ea0fd609f1100047841809e1811d607f16b55232106fa8022217b4e69460e418149308f8bd17eb0fc608e60fd86ec2f2b5aa989190837d40316eae0fe41fb40fe220008c83013c3023ac0fe2aa46420df5310044908f211c207e108fa42f2178837107e211c427ce54000272f6bcaa9190837d4c113847708fe0fdc479c9cf1898aba81939c5f8bf86fc3fe23f13ce6bcaa9190837d674c316c847081fc411c423e90bc41b883f108e213f5eb5531232106fa9880621c23f83f7823f11dcf1898a1a81939c5fc37e1ff11f89ee78c4c50d40c9cb9ae6aa6246420df5310145a611f17a2f61fa271823983f61bb0bce0df5590190d309f8dd1bb11c85fa8c13c608e60fd86ed898937d7b726b66655640711a613f1ba37d62390bc0000922304f1823983f61bc5554cc49bebdb935b332ab2058843721b90bc427e837da17d0de87f447a2795e5b5554cc49bebdb935b332ab2078b6609fc3721bd847105f1813d607f60de2624e3df5edc9ad99955902446f0fc87f613c41b93027ac11ec1fc22aaa6624e3df5edc9ad9995590344da1fe84f44f42fa1bd0fe88f44f3726b66654740e41a211f88f447651823c604f1827b726b66654740310d109fc4fa278c13e220008cd84f2c4c47413db935b332a3a0388d0c13c85f8bd17ab60fc608e60fd86ec2f2aaa9988e827b726b66654740b1021be3746f611e608002721813c608e60fd86ed9aaa9988e827b726b66654740b16841bf0de86fb047060278c0fec1b8d554cc47413db935b332aca3a0689a42fc5e8be3027d83f1823983f61bb0bd413db935b332aa23a028868837e1bd0df608e303fb06e6624e09edc9ad9995511d024468208fe11f423ec11d54d0cc49c13db935b332aa23a0689ac3f213cc2984f308e60fd86ec2f6b17a80d61f8000e881213984f307ec37617a17a81ac3761bd847085617d837b07f613c0bd41ac3f61fd84f61bd83fb08f613e020010f04b25ea1ac3f61fac13d86eb03f5823ac13e020010d064bd46f0ff1fe37e561fa27309e611cc1fb0df17e275cde23e47c7eab11d17eb37060009d0984f308e60ff1be2f6bee23e47c7fa623a2f566e0c001361309e611cc1fe37c5ef72ae23e47707e623a2f74e1000293304001321309e611cc1fb0df17baddd5be11dc23f83fb08e42f9b830004f19823ac0fcc1bf0bd98d5c47c8ee0ff4c4745e613cc23983f61be2f9b963d711f23e3f311d17984f308e60ff1be2f6bab96325bc47c8f8fd5623a2f25309e611cc1fe37c5ef75951c47c8f8fdcf4256d1d60139623a2f73d095b475804e4c279847307f8df17ba2e6d96496f11f23e3f73d095b475804d1623a2f184f308e60ff1be2f73b42ce9c4fc9ee11cc4f46e184f308ec3fc6edabab6685965be11dc23f83f5847217cc13d607e60df85eac6b3a7847708fe0fec2390be608eb03f306fc2f5b8b6635965a304718238c0fc423c604f0726640241a213c85e42f107e427105e20dc41f884727d7266406424e180025242f1823ed8370c09e1811c607e60dd85e724fae4ccaa81c8d108fa8604f0c09e1813e1809e1813c249f5c9996555004468609e304f1827c604f0000252469f927d7266595540310213c43721b90dc41b883f108e213f58f79773f24fae4ccb2aa80e2d0827c604f8c09f1813f493f3eb9332caaa0188db08fe2b0bec1bd83fb09e115406d84f61bd83fb08f613dc8003b412f5e45d035609ec37581fac11d609ee4001d60bbbaf22920dd823ac11f607f4b3047105f1813c301f8c0dca19dd791590dd827ac13db023cc13c41bc440011618c09e9811d607e689086775e45a46b604f2c09e2c0474c09f20de22000890a3013c1808e180fe2aa4219dd79179241fc83f081bbe03000149d107ea909c4178837107e211caaa4219dd7917934c7614927c67077f878525a63b0a49be3283bfc3c293d813cb07fb047d827b0a47c1c3a061496bdaaa4219ddcd791445104788238203f7c06000293a1047105e1037081f8413ceaa4219dd79311445b60fd87ec37307e42718238c0fcc1bb0bdc33baf2b22d21b611d88eb03f308e42f54609e3047181f98376f9386775e5645e46d84f627ac11c613c86e0c13c608e60fd1155270ceebcac8a226fc13ee09e7811f609e20ddb023ac0ffc1bac9c7c33baf2b2297988df08ee11de07f611c85f304f581fb837e17bd349c7c33baf2b2297a88f09ee13de08f613c86e613d608ee0ff86e78a6938f86775e56452f147168c0fc423c604f180d109e20fc84e20bc41b883f108e98140d106f1813e97607f0c04f0c07e30372e6c1a0d107fb0478100041851809e9811d607eed00e6c0486ec13db023ebb04fb06fb03fd823a988073606468423c83f0847000025242f106e20fc423884f24a598807360a4084f908e109e21b883f108e213c1c5e5d52cc4039b008b4208f103f0411c85f20de41fc84793100eae6c148d2178c11ec1b86047181f98376179736056241a4371827d83fd0c09e1811c607e60ddb60dcd815990

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x8002000002080008001000400c0a0204108880800400020000001008008000400080020060501020844500000000000000000000000002000610100b02808104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (189*i)) &&& 784637716923335095479473677900958302012794430558004314111

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 20 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨r.order,unpackEdges r.edgeMask r.order,r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresenceData : ℕ := 0x17307e696400100e032015

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x4520

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (5*i)) &&& 31

private def guardPresenceData : ℕ := 0x40000000280000408000002000400001080000010000008008000040200201002000008002000000010000080400002000000400000040000081000018009018000400000040008000020080

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x258e28607dd71b69859551349140f38d30b1c5103080

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (6*i)) &&& 63

private def guardWordData : ℕ := 0xca637ebadf8e07db7dbcfa7cbe1d4bb24a9146a27b4019ecd663d570c779269329801bc5e0ef74315cce4

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (9*i)) &&& 511

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 511) ||| (unpackChildren k (bits >>> 9) <<< 20)

private def growthGroup0Data : ℕ := 0x400200a024000200a024000400405400040040d8000200a02000140040510004004052000200a020020200a02

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (40*i)) &&& 1099511627775

private def growthGroup1Data : ℕ := 0x91890a2b5708bd8e3c8d3

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x3fdf20f28ffa321432052280b3cc28b35d8a04a115b8a046705978c39cf5778c424e0f934516d685b548f314698688d1093c406f195bc6963012ac50cd141bc296f0e1b02d6f0f1b03c73122cc3db01224c29d3176ac5c8d0c6a044681088ce865184183e6a185384191107c434910d4441c720d6484a6c2f320464c0a9c45d87031b054f00f218a1c6068a859e51681455460b3b038d20a848150e047ac45b30f3cd988f0f2483c91

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0xa19065a72d29438f45fa0d0c888a038622d8068544cce2082d7879e460406207072c45fd8e1e7b9bc49e18f1270641a5cdae8d80e3ec5c18e11806346de14f

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (13*i)) &&& 8191

private def growthGroup4Data : ℕ := 0x1430824000614309040006110a044000612090042006172f040010d172e040010d5a2c088000d10081200003050780022101209002010d4d26980000f1008000240cd724009000fba5c8108012126b0200206140402020121207820010d83410140012110a820800e151c000a0063017100200f0c06080100c0c07820040b0a07820040b2c07842000f964a830000616081000105160910001050f1380082060f1300082060c0584100130c0590100110e01800030d773380210127135080020e6636002020f

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (44*i)) &&& 17592186044415

private def growthGroup5Data : ℕ := 0xa0892000060a091400006552a1200006a7381000206dd2a180001053461040010d70a101000f4b081020003a525101000ed507100801245071100012f33f91000109c3f10200070a3e91000111b0390001079b3e1002011203c10400061f06100020f6a34888000d

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (44*i)) &&& 17592186044415

private def growthGroup6Data : ℕ := 0xa05028480801980c0ad0086026325f2f814200ca80a0500a01032b02418040881828140a00c0226340c23801240c1a0511c0092062884db2011103050a0100822012200b0802108131305828421009d0850104808048381e46041040d168a448501012402005c148008850282e0a4004500803f05200230a854202900123e0cb384a00060b8f42260080344418193200018143c04110200c1107a781050030603d3c08280183c1e0a001220a142c07820820232190c406100891a4828184004f9d88900c20024f479598040a0e

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (53*i)) &&& 9007199254740991

private def growthGroup7Data : ℕ := 0x1c2c3611042012f75eaf08880074fa05022a0002f18f60c282001e442100980040bed3b3944401030e9d0e434000338cdc6b090040d1c7037888020d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (53*i)) &&& 9007199254740991

private def growthGroup8Data : ℕ := 0xf079901e428043c5028620a1242011b057b895c490804828140a050062113ac55aa5544c080330580bf5f0840a10dc6db689e6044039389ca608181100e4c0a131b0084244d114043210308206cb653d13a302083f2476c81c9020888371b0d4680488846dd6cb55a012221113098ac24700203c48240b0a981100fee150a52e1080c36512625120388012b2330091e018883d98cc023a806220f

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (62*i)) &&& 4611686018427387903

private def growthGroup9Data : ℕ := 0x351108674894200c

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (62*i)) &&& 4611686018427387903

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 257 ≤ i then 7 else
    if i < 177 then
      if i < 27 then
        if i < 10 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-10)) * 8 + 2
      else
        if i < 102 then
          (growthGroup2 (i-27)) * 8 + 3
        else
          if i < 141 then
            (growthGroup3 (i-102)) * 8 + 4
          else
            ((let z := growthGroup4 (i-141); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 227 then
        if i < 196 then
          ((let z := growthGroup5 (i-177); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-196); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 236 then
          ((let z := growthGroup7 (i-227); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 256 then
            ((let z := growthGroup8 (i-236); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-256); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 7 20 i j k E || localOK 9 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 7 20) db mask 9 20 i (rowActions i) = true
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
private theorem page0 : Segment 0 96 :=
  by decide +kernel

private theorem allRows (i : Fin 96) : guardedRowValid db guard 20 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 7 20) db mask witness encoded 9 20 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 7 20) db mask witness 9 20 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 9) (cap : Fintype.card V ≤ 20)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 96) (root := 95) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 7 db witness [0,1,2,3,4,5,6,7,8,9]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder20Distance9

#print axioms Erdos64BoundedCycles.GrowthOrder20Distance9.complete
