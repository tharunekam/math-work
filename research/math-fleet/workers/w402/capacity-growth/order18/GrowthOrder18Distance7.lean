import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder18Distance7

open SimpleGraph

private def blockLengthData : ℕ := 0x5144465c6e6c67676589d785a5758a14da4e02cb5d229008a24168ca7b3f169052000169866d9e160b8ebd99819a4a7f073f9638e433a4b9e90ac770990f09c322f192f02bc800061789d91c1d3f4c4a2d49187986f7ca58

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (147*i)) &&& 178405961588244985132285746181186892047843327

private def blockStartData : ℕ := 0xb56e718794d52b2824000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (14*i)) &&& 16383

private def blockData : ℕ := 0x6a1f21390bc87f171800350fcfe5f278f8c00371b90ff87fc3f5800dc7e89d87f8df17e273ec00d45e89d1390bc86e43f24154b803717e2700060e0389f85fc3f0c03717a2f61f8c2a27307ec2f3c06e2f45ec3f44e60fd86ec2f4c0d21790bd1788b42fa1bd0fcf06aa8dd1bea8de86f43f83050021c24aa5c086e437642200119000046486e20dc41fc01002142c84400232a9c6a3746fa8dca0dd41fc182801095561143486e43721b841b883f8020042590880046592b4a1bb437a1bd0df41bc1828010944550d106e20df486e906f20ffc241c0393130a2959886e37c6f8dce0ddc1fc85848380726261452b510d21b90dc86fa8837107ecad5726261352ba41ac6f8df1bb1a312906a19021e1bf0fd8d18948350c822c68483726261352b11010dc86fa437000084c837907e0001095958483726261352b311b8df1be3763462520d43213c37e1f995c9898530d4af906e3fc7ec7fc3f1510b06e4c4c2986a56621a20dc41b8837081bc72626145352be41b437a1ba86fa0fd4241b93130a29a959886f0dc86f42f181fac06883745e62d0be86f43f581a437c6e8dcca60fd86ee6e2a0d21bab8dd1b8000204260fd86e6e2a1a43fc7e8fd185000233a61fb9e4dc74690ff71fa3f187e5ee2cda000008cc83f707ea0fdab03f59871662468837e1bd0dd607e9c4f341a20ff87f43f6d83f84713cd0083fe1fd0fce818e95d2b023360fdda59c4f091b8dc86f437a5307ec3773355034971b90de86e0001ec260fd86edd0d741a43f21f883f21baa20dc41feb5ba1ae831fe3fe1fe37634625206a1919e1bf0fd8d189481a864658928e86a48dc7f8ff87f8dd8d189481a8646786fc3f31ba261a921bb8fc87f43f30fcb9d198d4906f0fc41fe83fb07e5a786ba06b0dda1585ec2fb07e0ac7b401ac3f61bb0dec1fb10018b025e948a563cc806b0fd86ec37581fb10018902eb4a0948a563dc80db07ec3f61b983fe52138c0fd85e4cec2b4a0948a563c6206d83f61fb0dcc1f909c607e60dd85e6e0cec2b4a0948a563ca20d21790bdae30004515485e4a20bc41b941c0b833b0ad282522958f48843721bb5c30004a75b1300046486e20dc41fc4080119544840b837b235eb5148669d30733fde1193e0a290cd3a56e67fbc2325148d730e861196b6c0b837ab320f5a8a4334e98399fef08cb5f05148669d2b733fde11928a46b9874308c800011959681706f56a468837106ed71800233a20dc207ea05c1bcd590d6bb0003f8797607e20bc301f92b503441bb5cc0010c7521792882f106e4ad41a20fdae30004675b060008490dc41b883f802004255a00af4241fb5c60008c8000232d8300042486fb20de41fc0100213a6200ac91a103fd21bec837907ed58af41a103f6b9800213a20dc207e4d4af41a360c00109107e103f8094850c64bec11a95921ad61f885e303f61b95aa15e81a0000f961f885ea291cd674307e2303f61bb746f542b641a43721ba8a4735874308cc837217e882f106e60dd1bd50ae9021f90ff641fa8a48b5874308c90dc41b883f88100232ad2106e8dea857c8d61f885e303f6b2a856481a42f213909c4178837660a00d21bd83f914607e60dcb52914c0900d21f90dc85e42f106e20fc45565a594a4530a406883f65906e0006a82180fc569652914c29035e8001e4243f21bd83f0003675181f983745a594a4530a41a20fc207e43f21be90bc85f20de41f8000e614835a594a4530e4041bb6090004a5e8006c90df485f60df4607e60dd85e52906b4b2948a602234207f20fe41be90bc85f20de41f8000e96b4b2948a7861c83487e437b07e0006c8c0fcc1bc5a59544a4530e40d107e903f21be90bc85f20de41f8000e98e8deb4b2a8948a60620d107e20dc417882f081fe5a594a464530e406883f106e20dc207e6f5a594a464530e40dd107e20dc41bc40fceeedeb4b2948c8a60620d217d837181fb0bca5229e983201a42fb06e60dd85e569552914f4c3901a43721b8837106e20ff54d9d9169552914f4c0c40

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x400004001000100004100400080080614108880001000000004000208020004104030a084440000000008080040000210002002058504222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (149*i)) &&& 713623846352979940529142984724747568191373311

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

private def groupPresenceData : ℕ := 0xfce8767c0f3ff0fc9

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0x26580

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (6*i)) &&& 63

private def guardPresenceData : ℕ := 0x6010200101000808004040000200000120400100040000200001003001000020040000200001000002000810204000a0000200000e02010848094240980000e020074100a2000180004202002000010000110000a02008000000200010003410010410000200410402400008010

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0x2c56a94a8d09b325ca8f1a2438505fbd76e9b325aa93213c70c982e54911203c5880e10100

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (7*i)) &&& 127

private def guardWordData : ℕ := 0x6833d9fcf4df3b06ce41ad3698240ecd34b166f34037de16c0fa999aa64f67a3cda59768e02b157ab55b2792960232353c8154118fa95f749a3a853a9b4c203b4814b93b164d25a4c9246bdbe48a424120102f97ac662c658a736895b768ce86eb74b944ee110

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (9*i)) &&& 511

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 511) ||| (unpackChildren k (bits >>> 9) <<< 20)

private def growthGroup0Data : ℕ := 0x2000400105080080020a2001000416000200082808040010500104005040400800a08000a000828200400105

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (39*i)) &&& 549755813887

private def growthGroup1Data : ℕ := 0x6c41d2a3362b741e5

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0xf828318a0d88c46231088eccaa0f1aa1dca0d8983d8a0c1a8320a822a845ca0a72839701174045451672c360c0c8304625786c429d0761b4322d746c445d10b5b441eb706c4116c127b1b5b1045bc59ea0b62bddb00d73c35d00f1c4407116544414c101c184ad125b57cad1283574ae125b96cae1283845ea081b83951127a8415112536ed6ebb83828ce0b5c6ce0ab98280ccd0b82829ea0e5b449cf125c309f00e596bdcd0f8bc0cd10e2ac0cce061b848aab943849c80d42addd0104c0e4cd0d536d54f1024258d010334c56e0f5b8098a0c3b431ae0c7b834a90b2a42d4da65403c919a3c02da510794512f0b4b675300f49c84890e89841a9112ac31719274261cf0d6c0046f0d3342cd1

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3Data : ℕ := 0x698f6d6a15fed07b2b6378bde0ecabf28f6638c6f0728a2a28ba9ea7729d8b242824521288f0603486d5f3886ebe2c1ea07b87ea06a878f06a074c1bbe40f082962e1ab862f06b466f553860717a67ce16322ef15bc18f50b4545123942505b818e069426705b41e605982090fbc1ab05ac1f048bd265063020b0cbc165

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (14*i)) &&& 16383

private def growthGroup4Data : ℕ := 0x23d1e04400151c8e022000a8c45808040a43a2c0600052251204400150c86022000a8542811000542210088002cda6a02010282212001020b68b381100058140808800283c20082000ec963022001a7d3e011000d070340880061cce40440038c8030041022640181008112200c0204086673004800401e0f02400206c358120010090480900073d4ce100100c20100600022f233008010a7919404400182c180c000142c1000c0020a601820080f090442040028381c030004014090200214a60901800106230c08020502c0600420348a02003000a0b01801080e06034110005390040480028160202400140b058240005012680104068c5420500038160b0202012100800440070a04c0a00088502805000441e0b008200a230584400060704c22000326418001403d2c9600210201b06001080f

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (45*i)) &&& 35184372088831

private def growthGroup5Data : ℕ := 0x834504800030935c20400283dae120002b0cd505000075f7c044000eaf57020020503d8810400401ecb0c0000a0f62060000b07ae420800283d36140002aa8ca081001a0f4f840080d222402800051341c1800016940d08400204963021000e753041800073a17e0c0003488460a0002044480500010a42f020400751d761200029ceb3090000e0f8f0401005078302080070d15c14000141ee3080200b404f044000f9fa78280006c622c04040167aa8050000e0f06044000a53a940900054e93c1400015b69c080800ada4d820100a0625c1100053652a088002a1e940280014d848024000c

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (45*i)) &&& 35184372088831

private def growthGroup6Data : ℕ := 0x2487090208105090442400a04151a870900481050921c2400a0414241109020810582a090202014281e0f4002480030783cfe092000eca7e80848040a060301804404341c0c07029000605834180e000182c7a3c8488003063f8180640018241009016001107be41e0580040d268ae838000c08040080c40039a6d302031000d058301e0e000342e0a0b812040e09028240501038c46003021010e2f1700c084043498ef2d050040a09044100120414b25909021800509044240c40046572b64821080d29148a2084203978c464030040a2712c1c0340042552963830040a09038120440438240e04811010d75ca12c00c0840941204010810574910880480840041203808050a068080a012043824151f01480050d02c02022043c76b600810410e57830180a100341a0b0804c00070682c161a0001c2613078280407170b45a0e0001c180200842011005aa4020110438182906005100e1409dba010604426130782c000708080280142044160c0f0210811

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (54*i)) &&& 18014398509481983

private def growthGroup7Data : ℕ := 0x80359ac1440016c184c18520010389bc24118003cdc124e854000cad010061042042b204018410810cb335a00c0082eab3104044010eaacbc10110043aa25429861000dbdae174090103e8c3c1e844040fbcad2f00c040168b441c05800071b299640c8002854b0a18501005712b1560d0002ae6a351030400e9e2813e090402b102448050400ec3dc6281104028449a490414005b7c4a220a40016701d0e046000a

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (54*i)) &&& 18014398509481983

private def growthGroup8Data : ℕ := 0x2156e444381402855b610828680a050ab643216810180a156b8522212028142a116a4141c1402851dcee75b081181057e83df80302c1020120b03c2401a100c1612078480a4201e0b02040180708100233c06ce003121e160b0401803810402016080300702085fe612d04014050abf4ba5a080280a14552b960100920414ae552b02002c082e3b1a020282181050783c1e0f02604220f0783c1e0c80846391fbbc7412a007394174208031100505b96820c02a200ae070b7dbc05420444c0b058940a2802b72720f0c0055005

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (63*i)) &&& 9223372036854775807

private def growthGroup9Data : ℕ := 0x2214020090a2021c4427834121440437131b8d0082b00054ee2a0252046100a

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (63*i)) &&& 9223372036854775807

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 421 ≤ i then 7 else
    if i < 271 then
      if i < 24 then
        if i < 10 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-10)) * 8 + 2
      else
        if i < 144 then
          (growthGroup2 (i-24)) * 8 + 3
        else
          if i < 216 then
            (growthGroup3 (i-144)) * 8 + 4
          else
            ((let z := growthGroup4 (i-216); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 367 then
        if i < 312 then
          ((let z := growthGroup5 (i-271); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-312); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 391 then
          ((let z := growthGroup7 (i-367); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 417 then
            ((let z := growthGroup8 (i-391); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-417); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 7 18 i j k E || localOK 7 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 7 18) db mask 7 18 i (rowActions i) = true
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
private theorem page0 : Segment 0 78 :=
  by decide +kernel

private theorem allRows (i : Fin 78) : guardedRowValid db guard 18 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 7 18) db mask witness encoded 7 18 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 7 18) db mask witness 7 18 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 7) (cap : Fintype.card V ≤ 18)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 78) (root := 77) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 7 db witness [0,1,2,3,4,5,6,7]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder18Distance7

#print axioms Erdos64BoundedCycles.GrowthOrder18Distance7.complete
