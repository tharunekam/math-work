import GrowthSearch

namespace Erdos64BoundedCycles.GrowthOrder20Distance8

open SimpleGraph

private def blockLengthData : ℕ := 0x5e9b474e57728696927f7d74a17fa05b8dbd81688b85c7ac1eb78838b73a58ba18354c28c7e85a9e8490b3caf2f1f0d2f1aeb3c98a9989b9abbb8ad8bc5988383af8380b8906a85fafaa859ca992945bc7959062b7aa8d8487a8e62c988b79ebd99b5a47e7b97b987446aa9a80d2a7af898c8f769d5e7a9c8

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (132*i)) &&& 5444517870735015415413993718908291383295

private def blockStartData : ℕ := 0x43958396e589839a50736c048844688000

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (15*i)) &&& 32767

private def blockData : ℕ := 0x1a87c84e42f21b911e2e18006a1fa3cde5f278f8600371b911f1bf11f88e5801b8fd13b11d87f8df17e2743e00d623a102b0fc87f611f88e5806988e447623b5000d3e01e239a701aa23a2f44e89c85e43721f911db055ae06820ae11f17e270000f640713f0bf86fc470c1b8bd178c23b0fd138c28c11cc1fb0dd85eb86e2f45e62984761fa271823b0dd85e78d21790bca11d17b2d0be86f43fa239e2420004b850400086409ad400365710df71ba37d90800129623aa3047307ec37642a2886f8dd1be988fa3047307ec378aa54d08376448400293c37a1beed847581fd8377a054d6c840009621ad4003655014d21b90df4437d106e20fc423eb9ae2d10096e37c6fac6ef80c4b48c50652786fc3fe239cd7168e880cb485e8be86e8bf5a17d0de87f44736351a20fdc3fa1fe8608e34542c64820fdc3fa1f800004e5608e969634542c74b5c3f107fa18238c931a01235c3f107e0000252b04749f92634064108e211c86e437107e437d106e20fc423ec16e27e498d029711f88f8df1bf0ff1bbe0312d23141949e1bf0ff88e7adc4fc93a31a072dc6e8dc623a2f308e60fd86e653550d21b9423a2fa5a17d0de87f44739435d1a437c6e8dc623ea611cc1fb0dd28a50d4904100020e09ad4003652de8a50d594674000149106fbc37a1bd847b06e36f4528a86b4b441bf0de86eb08e1811ec1b8d14a241ab208200040414e4f91001396a001b25654528906b4b71b90dca1b929847307ec374944035246835a8006ca52ca201ab2464c000149de1f883f0000139000025230471b8a5944035a5ac7e43f50ff4611d87ee7b8a5948e4035e5bc37106ed06e1811ec1b99448403564686b5000d95412890806b49bbc3f107ea1fed847b07ee6b8a09448403b35116b87fc37508fc37f08ed40035b0185d506b423a2f22744f42fa1bd0fe88e90af4ba48690df88e8df1bf0fd88fca611cc1fb0dccd230af4bac8d25106fe11e86ee0dc0000950d8470c08f60dca964615e976927000027890df88e8df1bf0fd88e00004a74c23983f61bad952c8c2bd2ef2d9214c056025242fe1fa2fc5fc3761fe8c11d86ec2f1b2a591857a5d4811083fda1ff83f7823ac64835c2d03149d5823d83f9eb2a591857a5d483531690df88e8df1bf0fd88e0000491308e60fd86eb4b41230af4bbc9b2040025242fe1fa2fc5fc3761fe8c11cc1fb0dd85e76f4b41230af4ba22d217f0fd17e2fe1bb0fc608ec37617948c2bd2ea4d23485fc3f45f8bf86ec3f307ec37617950c8c2bd2ea4f210df88e8df86ee0fd88fa3047307ec379c5ad0c8c2bd2ea488b5211c85e30a427213882f106e20fd09940d086e42f2178837107e211de2001e102b92650690dc85e308ec3f114608e60fd86ec2f47472d0d21b90bd94c23b0fc608ec376179ca493a39323441b8837086fac837907f211de2001f60bd0ca493a3952188ec47000009cb11ec238001b3ae3bab8a194927472112c1fd83f000009ced83fd81f95d5c50ca493a391d18b441f883f083f040fc208ed73d0ca4939326883721bc83f21bec837907f211de2001e60bca493a3931d23441f883f0823883f040fc208e1bca493931b23487e437188e611cc1fb0dcc8e8e46a48690fc86e311f5308e60fd86e8e8e46a48d107e20fc21bec837907f211de2001ec2d4ae8e46ac9a211c423841f8207e10476b9a95c8d493441fc83758470c08f60dcba39241ab234207e103f241bec837907f211de2001f3281d1c920d6934208e1047040fc103f0823b5d281c920d593420dc417882f081b8411d50140d30dd85ec2fb06f611c10141ac37106e1823882f650c08e303f306ec2f3877b40243586e20df51823882f0c08e60dd85e529250ef68148d90800124435a8006c9d0ca4943bda0726883f107fa107e103f0823eb9286524a1ded0396883f107e1047107e103f0823ec2ca4943bdb1a0723587e20fc106e3047181fb0dcca1ded00d590d61f883f041b928c11c607ec3750ef6806ac8d06b5000d954b0ef6806b4919300005276c238411c00004e40000948604714b0ef6806b4b4c47108e907fa1823983f75a58e877b4035e5b60fc207e481b83011c606e21ded2100d691a1ad4003645043bda4201af268411c208fa081f8837106e103f0823eb9d043bda42052db08f611d60fd86ec37b07f611ce9410ef6da9081cb517884744e89c85e43721f911c4a784da01ae23f0ff423f0fdf01bc4745fc3ff15139847c6f8bf13a606f11d17f0fd13984761fe37c5f89d5d5c741b8df1ba8b8df86e304eae2486c44001130485e42f22f2823d0be86f43fa23b29c5c13ab8b237717e2fdc5fc2fe1bf11c28a2e09d5c693486fc37d2374c08fa1811c607ec3762d145c5413ab8f26883ff07ec8110009cd0ff45145c5413ab8b8089447d46e8dc8dd437a1fd11f40001161915145c5413ab8f2d21b90dc4370837107e211f58b8b82757126a46e90dc86e21ba41bc83f908e00004a4e9a2e09d5c49b93441f883f083f040fc208ed8fa6958b82757126113441b8837106e103771704eae2a44dc8dc5f8bd8bf85fc37e238413ab8a8b21a42f2179179411e85f437a1f945413ab8a8d23486f8df54374c08fa1811c607e60dd8b451504eae2a3c9a46fc4745e611d87f8df179a9aa81b8fe45c6fc37135506c080020e090dc8bca08f42fa1bd0fe88fca6f66ba1a437c7e46f611d94608e60ff1be2f3917b35246e37dc6fb8bf85fc37e23852c8bd9ab263fdc7fb8de61000273c37e1ff11e64000272d8b1ada5917b35e5af9480009c883ff07fb43f000025229645ede8d69288e8ff51f91ba86f43fa23e8000426269645ede8d6968837e1fa86e1811cc1bf0bcc8bda41ab23587e21bcc11d50c08e303f61ba7b3526243487e43f10dc20dc41f8847d82947b3526646d83f0837060238c0dc3da41a93321a20fc41f841b841b883f108fb011ef6906a4d48dc6ec5fc2fe1bf11c289ae83486e45e5047a17d0de87e9e944d490d21be3750de608fa1811c607ec37522f4a26ac8

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def baseData : ℕ := 0x800010002000002020080000408000400200c14082111000000000000000101004000020400020010060a041088a000000002001000020020000102000100080b0502084440200000000000000200040008010001800401828104222

private def base (i : ℕ) : ℕ :=
  (baseData >>> (185*i)) &&& 49039857307708443467467104868809893875799651909875269631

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

private def groupPresenceData : ℕ := 0x3fbf1aec3a41f361cee07b90fa9

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRowData : ℕ := 0xce2400

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (6*i)) &&& 63

private def guardPresenceData : ℕ := 0x801800008100250000002824002111000020000002000800000080000080040000004140000000500002800c001001000005060020000201800001084060080000200100400c00040004100000800008000040004200041000100005048008100040000a0030004004000014120000800004200024000022000200104000820004080000900800a0000920009200010018200001000408002040040

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuardData : ℕ := 0xe5c376bd39b1e2c382fdebb72d58ad529509b32547890e0bf7af1dba70d9a325eb55a94e951a24078e1a3058a9220345070c10100

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (7*i)) &&& 127

private def guardWordData : ℕ := 0x5fe451f02f47a31ee85f732fbe6f2d0d75ba66226cb655ce23c9e47238f6d86db2d60202c2e14e5b371b87c0b1d8a0903ddd86c1badc80cb0037e6dbab96ea3daa5947a64ea192a7e429db0d6f4f1ee8a5d28040573b99cb49d481f518cd2d15c527d250e838a70ad715a19ef4b3f87cf4e26e2210809b6209ae7737869860f3581

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (9*i)) &&& 511

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 511) ||| (unpackChildren k (bits >>> 9) <<< 20)

private def growthGroup0Data : ℕ := 0x8002001028005000814020400a04200200502

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (37*i)) &&& 137438953471

private def growthGroup1Data : ℕ := 0x6b230c78a21393dae

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (5*i)) &&& 31

private def growthGroup2Data : ℕ := 0x38b649883d2e35815cb38ba4115b09b0603e0f07cde111b89b0883e2c459dc098b012c8824f204cdc059381f1801e4b071de8458c1ec30d16303b20078c0e3339c60f3ebe40a848ef2383d8f07b200d6401b1803e7207c5e0a63ede375b86e388dc111ac1d1983633088de111c0123982573052de056902037199f30629e648cc1877845f208c64078c824f904a3208be6127b02516044ee079e0a52b81d2580deb091d60a1c814370246e093960a1cd7e358106b02c5c051b8143592a2c04498473b811160219102b4c0d34977162c62c534a2a68c875370f9ec03c183c6400ef80ea2e0345a0664d4b26855f2041dc069c41f13038ee079d8036cc12f60b4ee16b1c0a3bd451702071051d8067c80ef926e4f573e4026180ee9821d3099de133c804c8814f2038de0733c0e3929a2f533e2013cc2e3802a2d0545e053b815072720e

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (19*i)) &&& 524287

private def growthGroup3Data : ℕ := 0x39eebe3af6e46b918e45b8fee3f399273e3b94eb538126b438d4ead36aad2b34aad05340ab24388ee04340ec029c1475bb414fd1b863118385ae04b00ac15380c604c83ce0eb838ece39b2d04c418f02980ad0398106043818e04b814e0b3813003b812f

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (14*i)) &&& 16383

private def growthGroup4Data : ℕ := 0x4864044000393493300000e924d09000074ca58880003a4d244400039168b084001cd067040100e67b380108070481e100042c1a0f10400201206800110b0903c0100858341e300004024120840020322d0420006402004800071fcfc2400038f27808400076fb7090000e389c44800070281450000398cc8002021c0904801010e371b4180008b158a004043824120220022110881100110282084000882412140004822110a000240a02900081208848800409044221400020160b0a00026120905000133017c280009974b8140004c22110a000264602880080d028142100030542a10800181a0a008040cf7ab0000a0d050205000076d6a600028341409240001db3270000a0d2827c10800727d3e30000380a0a000141a4823842000e5f2f82008072f57a00840381a0d084001e0f07842000f028288400078200a080083d78440200420a050030000e03828180008a713e0c0003942a2180001c3f1e822000e030b42008072c96204040302a15044000c3016822000e5a2d01008072cd6600840380a0f008080e0601006001106008210006a6d4e110003c1c0e0a0001ca8538140011038302800072714214000380e08120001c0a06008080f

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (45*i)) &&& 35184372088831

private def growthGroup5Data : ℕ := 0x3831c8008071bd8e400403ab2592040021582c940001004ab8c0000707c86600003472af204001c094e920000f17acc8100030b966408001830a4200201c1851900100e

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (45*i)) &&& 35184372088831

private def growthGroup6Data : ℕ := 0x27f40bf0620006028140a0884039a6d268881010e048240e014044c12070480501138c46a3220c003e31178b0c1000f369b62a10c003c5a763d082040b169d510300102c1085418c200108a20902308000cf6763d042040b0783c1e70000300a0502920100e028140a5800038221108880050b0884422040142c281487160000e974b72e300403a180904901010eb4da4d8300041c0e0a04910010bb3d9cd6304001c0e07049210003029a0d210024480a0c84108011204044223400028c6627e850080a141860a140202a050180104020608845fa140804c1211088d000130484824340004dfa090495000122b034a241008180a0502881010e191680a10808181a0f031060006068180a5100019f20a050800a0d0195cae040442c06572b818010b29014aa20028342a15010c2000629134a240028342211da0c1000302934984002837232a950b0000e029186604048400a07761081010750148a20028348441c68c0100e028140a4c000380a0a0500a1013028140a48800380a0502884040702d100a0c8001e518b92842100e028180c18800385205028a20011030180c7000036813f9f0620006028140a18800380a0502860100e028140a1084039452692842100e028200a600403562b258890100c5127d6010840380c0601092001312cd84a2c00038482301092000603820042480018180c01026001199cc80424800180e0703844100f0501810110403c361ac2050100e50295401c0003940a1500b0000e

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (54*i)) &&& 18014398509481983

private def growthGroup7Data : ℕ := 0xe747236508001a24cd6619000070ca81407000019f1956190402067ba7d44680001de2c0601c0000ba8bcde44002835e20c041c0000bd92b95c4c0003b62ef771420006c72e570210081b549f5b9000a0d0c830107000019c8b65b1220006718e166508001b44df6f12200069cabd5e6400039aa070419000069a29146640003a629c508d0000d6ba7142540001832070615000066b2713e3400035aa9c51190000697e013c210101da89c4f8b0000e

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (54*i)) &&& 18014398509481983

private def growthGroup8Data : ℕ := 0x4a8292a9426400229148029225c000311e0907830e100038151c8e8e942100ebd732f37808c040d0c02a2914604043aee89bb21c2301035c81e0c3b9420812b8cfee0022c4000c7439816202440438e47202c3c48808771419c4848150804028440a0a2300222050281c1442404478565e0c1c0a840201410080411801110282010082120223bfdf6f7784108818ce09328243880045902211091510008048260d060a120256405014145c000200e05060483880093fcbd5faf18402067f6e2bbb720c040c0908844245440030b6052d8283c0001beeb95b7d1800a0d2a14c0af5242021c050502814720002c22110293c90808701c100803828120f0292c92f0284201daf03eb9da11808180a0f02828a408078140a0a0510a100fd653756eb08c040c050502814520403c0a0a050288508078141a0f051c2000f05014140a214201f48a069f4c5880018764002814b008070ec800502942100ea3d1a7f3e2c4000c371b01c6c2c800368406040d4c20108814602f70122100e6e8167f3e2c4000c2b028167822024444f891362058080701404056e00a091356ab156aa160011c070302810310203db4a96c6143808074914323c10b0100e

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (63*i)) &&& 9223372036854775807

private def growthGroup9Data : ℕ := 0xabb12592b384001754612e982610081a98e95d4a4c20103680593b9d1620006

private def growthGroup9 (i : ℕ) : ℕ :=
  (growthGroup9Data >>> (63*i)) &&& 9223372036854775807

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 470 ≤ i then 7 else
    if i < 291 then
      if i < 19 then
        if i < 5 then
          (growthGroup0 (i-1)) * 8 + 1
        else
          (growthGroup1 (i-5)) * 8 + 2
      else
        if i < 155 then
          (growthGroup2 (i-19)) * 8 + 3
        else
          if i < 212 then
            (growthGroup3 (i-155)) * 8 + 4
          else
            ((let z := growthGroup4 (i-212); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 384 then
        if i < 303 then
          ((let z := growthGroup5 (i-291); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup6 (i-303); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 410 then
          ((let z := growthGroup7 (i-384); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 466 then
            ((let z := growthGroup8 (i-410); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup9 (i-466); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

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

private def guard (i j k : ℕ) (E : EdgeList) : Bool := growthGuard programs growthWord 5 20 i j k E || localOK 8 k E (witness i j)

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

private abbrev Good (i : ℕ) := enhancedPairedRow (growthGuard programs growthWord 5 20) db mask 8 20 i (rowActions i) = true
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
private theorem page0 : Segment 0 117 :=
  by decide +kernel

private theorem allRows (i : Fin 117) : guardedRowValid db guard 20 i = true := by
  apply enhancedMaskedRow_sound (growthGuard programs growthWord 5 20) db mask witness encoded 8 20 i
  apply enhancedPairedRow_sound (growthGuard programs growthWord 5 20) db mask witness 8 20 i (rowActions i) rfl (fun _ => rfl)
  simpa using page0 i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 8) (cap : Fintype.card V ≤ 20)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (independent : ∀ x y, G.Adj x y → 4 ≤ G.degree x → 4 ≤ G.degree y → False)
    (smaller : ∀ (X : Type) [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : Finset X),
      3 ≤ Fintype.card X → Fintype.card X < Fintype.card V → D.card ≤ 2 →
      (∀ z, 2 ≤ H.degree z) → (∀ z ∉ D, 3 ≤ H.degree z) → Dyadic H) : Dyadic G :=
  growth_search_conclude (total := 117) (root := 116) G connected (by decide)
    distance cap floor ordinary atA atB near independent smaller programs growthWord 5 db witness [0,1,2,3,4,5,6,7,8]
    (by decide) (by decide +kernel) allRows

end Erdos64BoundedCycles.GrowthOrder20Distance8

#print axioms Erdos64BoundedCycles.GrowthOrder20Distance8.complete
