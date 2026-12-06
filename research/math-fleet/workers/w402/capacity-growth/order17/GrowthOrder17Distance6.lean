import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder17Distance6

open SimpleGraph

private def blockLengthData : ℕ := 0x22bc700004557535e5d5c577fd07bbb9696668f61800005d82c5bc835974dda99d605e647b65af86298986894bb22247121a1d36e634940a66d90000864f915e6c88848f7fbdfd9cf5c1cffe89425ccaaf5dbf92264369cd184f448e8aa5990000687781a58d95a15d5f70b7462b4e52738

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (148*i)) &&& 356811923176489970264571492362373784095686655

private def blockStartData : ℕ := 0xcdfb2fdae6631567f4fda1cbc000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (14*i)) &&& 16383

private def blockData : ℕ := 0x350f909c86f1718001a87e6f278f8c001b8dc86f8df86eb000d44e89c85e437941533001b89c005460389f86e3003717a2f44f10ac37617a6600dc5e8bc0018f0289d86e580690bc85e10a89e85f4372c0690bf17a2f71586ec2f2c0d46eaa3746e4b43772860076834a93c043721b90dd4e4400862000109106ee0801d2a7220041852f04a1b43746e8dd5283772860074929b2a8041b8837106ea7220042520ddc1003a54e440084b4132e8690dc86e437083770400e9539100208a9d054043721b90df520ddc1003a54e440084bc320e86d0dd5a1bd0ddca1801d28c14043721b90df400021220ddc1003a53608c343441b8837106fa906f594c341bc37c6f8dce0dd333298120dd51ba37a1bd0dd2e52c00e21d5b2c503486e4370000f9106e20dd2e4801d8a9d1001f2b773712c2400001f28dd1bea837506e97296007480007c9c339b896321aa744007cb0dd86fbb60dec1b8652cd0371790be85ec37617a2b501a43721b90df5106e4ab6c6c456481ac6f8df1ba963124e3a31f8f0dd4b189271d18f95239b8b1b115d2010dc86e437d0000f9906e0001f2706e6e2c6c457c86e37c6f8dd4b189271d18f9e1b94d8d88d8ad903441b8837106e98d88c0ad903786e437285a17d837244a00d083761003060579291c88900d483771513d0be86e56951291c8a901aa5308019e0d5a544a4722a40d6be80020890bd5c5e8bc9585e5d5c56951291c88441af500046486fad850004271ba378010043161ba7c03123921ba437c6e8df586f189591c906a86c3090d7b8fff8c9386c3090d7a8fff8c92bb312b23b20d6be80021220df786f437b06e5891cb090690bd241b58b7430fc717a2fd6179624d47240d21bea4837b16e861f3c3746ef0400f961ba73ab8b126a3d2021b8000425241bd8b7430f9e1ba374906d62ce86212f0400f961be877571624d47e43441beb837a1bd8372c49a8e58c81a258c00c9a8e57a035aec000fc75c5e42fa17b0bcb3a3959206eb5f8001f38dc86f437d61bb73ab8b3a395d20000084b5cc001096bf0003e71b90de86e00010961be87757167472be43771b90de86ec378ceac8e56c81ba0dd13d0be86e4a5401a42fc5e8bd85e524a7403486f8dd1beb0dd35695924a5901a437c6e8df400074b0deb42d2b2494d206e854685a57564929e40d0000f92985001f247775685a575649293106909ea1586ec2f4c2217d001a002a60484ec3746a68442ec801ac3761b942b0bec1b83d3935342217e401a61bb08018302bc8a7a726a68442e2201a61bb8a427306ec2f48a7a726a68442e220354a610033c1ac68a7a726a68442e6206b5f400104485ea90bc85e4a20bcb1a29e9c9a9a110b9881af500046486fad8500042486e437106f002008629efec68a7a726a68442ea21ba20dc86e437d906f18d5514f4e4d4d0885d441aa2b0c2439ed3ffe324e2b0c2429ed3ffe324aecc6aa8a7a726a68442ee20d6be80021220df441b8837081b963453d3935342b2217510690bd242b56c7460fc485e42fd105e58d3514f4e4d4d0885d440d21bea4857ad8e8c1f243721b8837782007ca73ab831a6a29e9c9a9a110bc8821b8000425242bd6c7460f921b90dd242b56c3a3084c837782007ce70635a564d453d22310d106fa20dc41b840dcb1ad2b26a29e95911881a258c00c9ab4ac8a7a5845c80d6bb0003f1d485e42f105e20bcb3ad2b229e96110881bad7e0007c90dc86e20dc41beb73833ad2b229e96111880000212d73000425afc000f921b90de41bc837000084e70675a56453d2c22310dd21b90de41bc8378ceb4acaa8a7a5844620690bc85e427105e4f49c88900690bec1b98376179493d27226403486e43721b8837d4c493d2722640690dc86e437d906e0003a633a49e93915206e854674b493d2722e40d0000f929a9001f2477674b493d27221106e8ac2fb06e3001ac375400ab04b0d4c3400d61baa005483104d4c090068c3711484ec2f498826a60c8068217b4400de1306e9a98826a60c80d04a42f68801b4260deb426209a98520690dc86e42f5b0600213aa882f2ecd098826a61c8340000f9dd00152b30efeecd098826a60621a08375b0600213a10372ecd098826a6056220d21b90bd6c3000f9d106e20bcb42ba6209a987206b4d2e38342ba6209a9808834105e3037098826a60594806820bc606e5594d3104d4c0b044068837106eb618007ce882f105e191594d3104d4c0b0c40db06e427617c4ea003441784ea0068837217882f0f09f401a437698375a92784e480690df40006c98372b0ac92784f480

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x314222000002000400100400021001002031422200002000000400000002100104203142228000000000004000000020010420b14222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (136*i)) &&& 87112285931760246646623899502532662132735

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

private def groupPresenceData : ℕ := 0xfff9e0ffb9e03fee781f23

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xe68480

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (6*i)) &&& 63

private def guardPresenceData : ℕ := 0x1000008002060000200041800008003040200001000000004001020090300cc0000004002820104000800005000040800288001a0000010000c040064200a000000080140400e0200c00000008020040020001140005000040800288001a0000010000c040064200a000000080140400e0200c00000008020040040001240000c0004c0a02300001800088100260000002004810

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x807f7c7b7877747372716f6b67666361605e5c595655524e4c4b484442413f3e3b39373431302d292726231f1d1c1a1916140f0c0a07040300

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (8*i)) &&& 255

private def guardWordData : ℕ := 0x1cddbf2f3792e672cc1cacb7272621c964767c7d971b8b8de3632cdb1b2ec30f86e26bac980e1f0b7dab23d86bf7f8553fa9aae9f4af456bd86a0cca6d70779bbbbde0ac1a8a2d6b5a769b52ed56ac7037fbed311ea751bac2a9fd1d1f3f9d6f0ddc03506653277bbcdddb2da1b0d4156b45d02f9836ba0d0f75b980014576a0306978bbcfe7ad2fd9eee27539574e26f36

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (9*i)) &&& 511

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 511) ||| (unpackChildren k (bits >>> 9) <<< 20)

private def growthGroup0Data : ℕ := 0x800080050804020014240008005090002001620101000214001400085800100021400420014208010002150004000854001000234100400085

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (38*i)) &&& 274877906943

private def growthGroup1Data : ℕ := 0x6a2a5f062dae

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x245aa4e9200d6a822358388c0931a981c028c7a58700a3d81352660d84c5b0632dc1362426e4845ac46bd80e6bc2654ca570942e12874252e804dcb0a2d88483c1c57034b093adc1448e4cb704ca30b260162c01ab7834900b2dee453dc8b7b91cf09b206b2b4e6c70406f38b980d1bcde56839cc36958128301cb68418d06b9a12640223803c6d0a320e12b024c78a0a9309520f62c22b80486f688d4db52c1ae185970620d4056bc2237b106b04920056b824350c46b288d60f6282aa60418a0aa5a0e72824a7049ca68954d052c1ae28455007ae00e5c028b80494f0a91e0d23c2ae4839490729acb7258855285ed59296076bc2257b112a08a5ec42ac0ed7048aa189561552c5e5583daa0aa9a0e6a81e480a96c079600f5b01ee5841cc57ade041ad5ec7bf1e906ae01164020c583c8e0811c1262c24b60089008920ad5bc229803c8b

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (19*i)) &&& 524287

private def growthGroup3Data : ℕ := 0x460c1c5c83f1ef42ad06f413d00fc73e4af923cf2bc5bf14f90aa42e903e3ef3bacecf333f58b073230f8bbcc6f313c42f2e2ebad6c38b2eacb9aa3602eaceaa381e3142890b092942a06a81a90aa424da4b58ee1cb822ea2381ea611562ba0b822d08aa7ee079450c13adfe55c384ae7f1568e093840e092c22b08b024c08be6ca0c3df2c0bbd50e53b2d0e5339f0e06b146c51382ee06b41ab

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (14*i)) &&& 16383

private def growthGroup4Data : ℕ := 0x1e0f0240012954a812000547a3809000504c2604800342613004800a1309810400509840110006a452004800142612060001a8f47012000e08844090005ca6500480040201300c001e1307014000c40c7c0100859fe40010042e442a00204152215001020e75ba800220783820018002dcce700c001e1408004040909840012002848d20800424e872014001a12320104003c2e10050005848d2081000dbee0014001e0e0880c00050884003000284c26005000c2c160110016af2a802020f0a840014006840200480028a04f0050016150a810800c0904c01010804824022004026130110020130980140050a050044005b299402200357ecd0108014cb6581080096632c0c0004abd5e008083d5e34004041e1507004800c070380a00050b85a012002c2a15021001a050300401095a8480880072d4240480039401202080160f07803000f0e8700180072bd5e002083d56ab018001e0e07004020b

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (45*i)) &&& 35184372088831

private def growthGroup5Data : ℕ := 0x138b205000147876011000a3c39408800758dc4050002b0362048001611718300003235801040074596408400288d5e05000151659021000ebcb640810069606e08400346c57041001ad76b009000989ea01080070b2ae084000e24b104400162caa8210003882fc104005845a408400248d52041001d0c59021000a235401400054316408400388612042001ba5a6814000b2133c084004e9296050002c82ce03000123e1e824000bb73200808068456408100287037042001a361a820800d62b0c048004c134208400385942042000b0360024000b16500108002c057e082002c22bd0420012110282400091167418000487d4008400303ca50440016fa59811000c7d2c009000586558048002554a90140012a55200a0009

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (45*i)) &&& 35184372088831

private def growthGroup6Data : ℕ := 0x884422048044022760982104039784c2601300165a1309804c00549cc928058004125b44901a000b09cbc260310014272d0980c4005462325604c0039168a950130010444a91206800410e8608801440c08850220051030fc7d3b006010e3e1ecf4084083ddced57808820f08040220910014200e0882204090c4783003800149c152700e00093ac74e00380014bf1c2f80e000508838d600a1034220e35008840d34468d00380014ce0f3380e0003090401c068000dbcdd6e00a010f22c54b600c0842fa12be00c800b09854800600424260e1f8108109068541402210241a1505008840da40e81e00504281e1505001840d07854140061038a71129003800322c2c8800c0842e612b900c800b09854800601024260e1f81084090984c2606200241a1501808810906854060220436903a07801440a078540600604341e1501801810e194086001600140a29100070009088444600c10381e1008004420c

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (54*i)) &&& 18014398509481983

private def growthGroup7Data : ℕ := 0xcdcd76c094003842f77b832000b08a6d340c8002442c663032000be459566060082b8a7809020820e91ba5d0062002f13af8c824800bc4301800a8001707ad8c825000ac1301800a8001422657082a000308978ba0a20026f4c060022020f08968760a20024225462022800d08815a40940024224a2482880090d3297e092002434c66502c0009b7b0180088083c223c1d8288009088cd88092003022075e8230009132e972048102448b75b01104097e03c2008c0038220f08023000d

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (54*i)) &&& 18014398509481983

private def growthGroup8Data : ℕ := 0x582c4fa7809018859ded67da81604094ce692f9702c0217999a66266058042f2b2eca4b00b0085bd5e8f379007010f78bc1deed00e021e12090482401c043c221108844038088044dc6c8d82a0409270389a0c013081e4c0912c1802610358cc6ae56c00e0869381c4d03009810f260489606013021b0f8743e1a02a08418cc6a3d1800e206b0142a150819800d06a841a0d033001a059f4f80801814240b3e9f004028284e72793b7d80b020d

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (63*i)) &&& 9223372036854775807

private def growthGroup9Data : ℕ := 0x1d0a753016062100efd09a56a4146001dc6110757828c003e853a9808031020a1a633017e0b20026e909a5688146002dc6110757828c005

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (63*i)) &&& 9223372036854775807

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 469 ≤ i then 7 else
    if i < 310 then
      if i < 23 then
        if i < 13 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-13)) * 8 + 2
      else
        if i < 160 then
          (growthGroup2 (i-23)) * 8 + 3
        else
          if i < 248 then
            (growthGroup3 (i-160)) * 8 + 4
          else
            ((let z := growthGroup4 (i-248); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 412 then
        if i < 360 then
          ((let z := growthGroup5 (i-310); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-360); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 440 then
          ((let z := growthGroup7 (i-412); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 462 then
            ((let z := growthGroup8 (i-440); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-462); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 7 17 i j k E || localOK 6 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 7 17) db mask 6 17 i (rowActions i) = true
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
private theorem page0 : Segment 0 98 :=
  by decide +kernel

private theorem allRows (i : Fin 98) : guardedRowValid db guard 17 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 7 17) db mask witness encoded 6 17 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 7 17) db mask witness 6 17 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 6) (cap : Fintype.card V ≤ 17)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 98) (root := 97) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 7 db witness [0,1,2,3,4,5,6]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder17Distance6

#print axioms Erdos64BoundedCycles.GrowthOrder17Distance6.complete
