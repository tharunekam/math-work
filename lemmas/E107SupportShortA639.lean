import E107SupportCoreA639

/- Session sess-20261210-0037-a639. Cases from the original 9538-row solver. -/
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace E107SupportShortA639
open E107SupportA639

private def us4 : List Nat := [2, 213, 395, 683, 793, 1011, 1053, 1103, 1115, 1121]
private def ids4 : List Nat := [4]
private def table4 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block4_0 : List Nat := [
  0x129fca812a14a872a24a8b2a34a8f2a44a932a54a9611b13104c59a47170c0f70f1becf14cc761255af20cf433d4bcd2a76b6a27b8bbfb194d30b3cf232c8d24c78d2c44e09224be969c6d019b451c16d2bc9bc6b29d28867fb3ba311445831a548d86edaff4c7b457694736aa8e0af28cf61bb4ece387d2839e47157236ed653454bc91c786761a24b5e2fe0d2e11224de34148ed1a52120aa8005c89ee0590a5a48fae14b872d3d10c0f2840f1fac5609fc6e0d016d1d2477e2653134c6c9d9a5ab36703f2b68abbd1dfeb3cab22cb39018380989437c8c96ab69eeaa6480181488c423150ffea772cbc6d99b2ad3ca25a6a]
private theorem ok4_0 : checks us4 table4 9552 block4_0 = true := by decide +kernel

private theorem last4 : atId us4 table4 9552 = Fleet107.empty := by decide +kernel
private theorem sub4 : coversAll us4 ids4 = true := by decide +kernel
private theorem sample4 : ∀ j ∈ ids4, E107Copy91.Refuted j := by
  have h0 := start us4 table4
  have h1 : Certified us4 table4 9553 := extend h0 ok4_0
  exact E107SupportA639.lift us4 (finalize (k := 9552) h1 last4) ids4 sub4

private def us5 : List Nat := [3, 212, 395, 683, 793, 1011, 1053, 1103, 1115, 1121]
private def ids5 : List Nat := [5]
private def table5 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x435) else
  (0, 0)

private def block5_0 : List Nat := [
  0x4a7f2a04a852a1ca892a2ca8d2a3ca912a4ca952a59316691c0f70f1c6171d84956bc833d0cf52a76b6a3036c6534c2a6033cf232c8d234b1138525969c6d019b451c2f26e42bf7729d23b691cc5832361bb6bfd45769f7b6aa1202f28cf61bb4df5ca0e24e9e471573594d152f2471e19d86892a54b5e34b83471122d051f0627a1a5200929509bb056b00c05c837caadaa871c0477f99c0da2b416d9c2ca67668ee42d104d60041ec47b50b84e0d15831d219989a,
  0x129fca812a14a872a2ca8d2a3ca912a4ca952a593104c59a47170c0f70f1c616ec1c2331d82f20cf433d4bcd2a76b6a30368d7ab94c6533cf232c8d24c78d2c44e0462398969c66d14705b4af26e42bf7729d251e8edb84905f45831a51bb6bfd31ed15da884daa8480bca1bb4df5b87d2838ad8791c55cd653454bc91c786761a24a952d78bf834b834711224de34147c189e87fa9a52009295005d26ec15ac0301720df2ab6aa1c31c9ee800685212a82e62cb39252625123e41a13b2b851fc8913acae05a84ca26580103ff1ec47b51ed83110b84e0d29a0560c7491dfb134c6c9b2a5ab34d430534f2ae29b66a75acf8315a2c80b]
private theorem ok5_0 : checks us5 table5 9552 block5_0 = true := by decide +kernel

private theorem last5 : atId us5 table5 9553 = Fleet107.empty := by decide +kernel
private theorem sub5 : coversAll us5 ids5 = true := by decide +kernel
private theorem sample5 : ∀ j ∈ ids5, E107Copy91.Refuted j := by
  have h0 := start us5 table5
  have h1 : Certified us5 table5 9554 := extend h0 ok5_0
  exact E107SupportA639.lift us5 (finalize (k := 9553) h1 last5) ids5 sub5

private def us6 : List Nat := [2, 212, 683, 793, 1011, 1053, 1103, 1115, 1121]
private def ids6 : List Nat := [6]
private def table6 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block6_0 : List Nat := [
  0x4a7f2a04a852a1ca892a2ca8d2a3ca912a4ca940011316691c0f7185c7607a49e9ecf433d4a9db1942972f4d232969c4caaf26fddc58315da884bca4a0e265b5943fc1c78b299a24d05b4b867034147011a52b988c0929]
private theorem ok6_0 : checks us6 table6 9552 block6_0 = true := by decide +kernel

private theorem last6 : atId us6 table6 9552 = Fleet107.empty := by decide +kernel
private theorem sub6 : coversAll us6 ids6 = true := by decide +kernel
private theorem sample6 : ∀ j ∈ ids6, E107Copy91.Refuted j := by
  have h0 := start us6 table6
  have h1 : Certified us6 table6 9553 := extend h0 ok6_0
  exact E107SupportA639.lift us6 (finalize (k := 9552) h1 last6) ids6 sub6

private def us7 : List Nat := [3, 213, 394, 550, 683, 793, 1011, 1053, 1103, 1115, 1121]
private def ids7 : List Nat := [7]
private def table7 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block7_0 : List Nat := [
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a972a6000624b13166919b6b170c6167994728ec1c7612559e8c9eea7c49f42f20cf433d4bcd3036daf31608d7b194d30800224a93b250c33cf232c8d24c79496d2784625a71b40a4799b45b49a0ebc9b90b29d251ea21a7e0e78c58323609ce6edb1ed260457682b36aa2650938bca33d84109bb4d3e4a0e7918fde09837190b8b594d152c6a0959e9c71e19d881e9a24a951ee0d2e0a46006b414806852069480783091894a5432cf00b9c0477f9eac6f0b68addd26a8d9c45181b49d9a4809e9751]
private theorem ok7_0 : checks us7 table7 9552 block7_0 = true := by decide +kernel

private theorem last7 : atId us7 table7 9552 = Fleet107.empty := by decide +kernel
private theorem sub7 : coversAll us7 ids7 = true := by decide +kernel
private theorem sample7 : ∀ j ∈ ids7, E107Copy91.Refuted j := by
  have h0 := start us7 table7
  have h1 : Certified us7 table7 9553 := extend h0 ok7_0
  exact E107SupportA639.lift us7 (finalize (k := 9552) h1 last7) ids7 sub7

private def us8 : List Nat := [2, 394, 550, 683, 793, 1011, 1053, 1103, 1115, 1121]
private def ids8 : List Nat := [8]
private def table8 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block8_0 : List Nat := [
  0x129fca812a14a872a24a8b2a34a8f2a44a932a54a9624b1316691c3c7185c7609eea7c4bc833d0cf53036c651ebc4ecac9d23294965a7000ebc9bc6a9f8458315da47024e2f2928384d83b9b5942d09c78a629a24d05b4b867034147011a52cb38dcc4a]
private theorem ok8_0 : checks us8 table8 9552 block8_0 = true := by decide +kernel

private theorem last8 : atId us8 table8 9552 = Fleet107.empty := by decide +kernel
private theorem sub8 : coversAll us8 ids8 = true := by decide +kernel
private theorem sample8 : ∀ j ∈ ids8, E107Copy91.Refuted j := by
  have h0 := start us8 table8
  have h1 : Certified us8 table8 9553 := extend h0 ok8_0
  exact E107SupportA639.lift us8 (finalize (k := 9552) h1 last8) ids8 sub8

private def us9 : List Nat := [213, 395, 551, 793, 1011, 1053, 1103, 1115, 1121]
private def ids9 : List Nat := [9]
private def table9 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3e5) else
  (0, 0)

private def block9_0 : List Nat := [
  0x129f4a812a14a872a24a8b2a34a8eb1a046c691a366cf53b19232c708c013d3451c25dc3b307e68da85dd8d,
  0x129f4a812a14a872a24a8b2a34a8f2a44a932a52c6811b3de4fb3c8a88d9a6e29ee3376ec4088c248998119e086ef51942ec2bbb42c5595c88dcb0083d4adb2694b414d2e4aa1283b59471e1a2451ea5de3b307e68da8c5d8d]
private theorem ok9_0 : checks us9 table9 9552 block9_0 = true := by decide +kernel

private theorem last9 : atId us9 table9 9553 = Fleet107.empty := by decide +kernel
private theorem sub9 : coversAll us9 ids9 = true := by decide +kernel
private theorem sample9 : ∀ j ∈ ids9, E107Copy91.Refuted j := by
  have h0 := start us9 table9
  have h1 : Certified us9 table9 9554 := extend h0 ok9_0
  exact E107SupportA639.lift us9 (finalize (k := 9553) h1 last9) ids9 sub9

private def us11 : List Nat := [2, 212, 395, 551, 793, 1011, 1053, 1103, 1115, 1121]
private def ids11 : List Nat := [11]
private def table11 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3d7) else
  (0, 0)

private def block11_0 : List Nat := [
  0x12a04a832a14a872a24a8b2a34a8f2a44a932a54a96001092824b9a466dac0f7185c7887993b06fb3c8a92559e8a7a79ea2cf52a76c0db222daf235e9ee3376d30800029748cb2348d2c52596fed27846224899806d016d2683bc6afddca747c220ae85439e2f51c7f323631ed2602884daa8022cf63eead3e0996791a7c20a1ae98c4a929c58c8a80a0d2ada257aa1c7e8805ac7696c8343856697725def4d4a0ed651c78689300ed2e138e51e34148602470694829018c1252b6c825e3b52e620960f527011dfe5721bc2da2b0aeb53367119e103c766a098608b8dacc41fe449,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a960011a470239c8d03dc6172559e8a7a59e9ecf433d4a5835a6a9db036d30800027c8a5ccf3c8d2f6314966d01fec66d4a74515c8d801a9bb6daaa0cecf61bb4791bd14c4ab45458ca8342579fa2016caa056019d870b952e92696c8976b56892d86381a7350e19002664419b760962d30494adb2b988f5270115c8d6530af2834678c79a09920896dc6d]
private theorem ok11_0 : checks us11 table11 9552 block11_0 = true := by decide +kernel

private theorem last11 : atId us11 table11 9553 = Fleet107.empty := by decide +kernel
private theorem sub11 : coversAll us11 ids11 = true := by decide +kernel
private theorem sample11 : ∀ j ∈ ids11, E107Copy91.Refuted j := by
  have h0 := start us11 table11
  have h1 : Certified us11 table11 9554 := extend h0 ok11_0
  exact E107SupportA639.lift us11 (finalize (k := 9553) h1 last11) ids11 sub11

private def us14 : List Nat := [3, 212, 394, 682, 793, 1011, 1053, 1103, 1115, 1121]
private def ids14 : List Nat := [14]
private def table14 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3d7) else
  (0, 0)

private def block14_0 : List Nat := [
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a9611a9a466dac0f70f1c788799423314cc8a9255a3708dd33d0cf52da8c88b6bcae52efecddb4c23d52981232c8d244e16fed278e624be99806d016d2683ca748eda51f014a4311fcc8d8c7b4980daa848012d33d8e1f34f8791b12a58c8f7cb852e1cb4f443227231da5b2110e27a2950a54c043283b59471e1a24d2e341469495dec3d1c0477f99c06f0b68ad05aa2cd9c2f56766932830e05200069ee87be0c72e3698232249b1988,
  0x129fca812a0ca852a1ca892a34a8f2a44a932a54a9611a9a470d5c3c71e24533255a3608da23708dd33d0cf52c7cb6a3222bbfb4c211a0eda3d533cf23496fe4be9b4091c99b529d251e90c48d81359bb6daa84b4cf61bb4791c024c4ab45458c8f7cb8744322724aa06761c2e5b2294ed5a0c242cc350e148145e6dd801abf215de7be30f4e369c05208b594c79946506]
private theorem ok14_0 : checks us14 table14 9552 block14_0 = true := by decide +kernel

private theorem last14 : atId us14 table14 9553 = Fleet107.empty := by decide +kernel
private theorem sub14 : coversAll us14 ids14 = true := by decide +kernel
private theorem sample14 : ∀ j ∈ ids14, E107Copy91.Refuted j := by
  have h0 := start us14 table14
  have h1 : Certified us14 table14 9554 := extend h0 ok14_0
  exact E107SupportA639.lift us14 (finalize (k := 9553) h1 last14) ids14 sub14

private def us19 : List Nat := [3, 395, 551, 683, 792, 1011, 1053, 1103, 1115, 1121]
private def ids19 : List Nat := [19]
private def table19 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x1ce) else
  (0, 0)

private def block19_0 : List Nat := [
  0x4a7d2a04a852a1ca892a2ca8d2a3ca912a4ca952a5a5d824a092ede796b703dbb07255c9fc249a7bec6faa768d7b4c2d5c9ebefb51ba834b04626d000111f6adf63403974ca23ef461fa7c64ea93b092c304013b1a52d061a501590d0200929e47c628142548f6c2f12abcada0d827c5396125a34e66d69aaa3632e06ae28f70ab31285e4,
  0x4a7d2a04a852a1ca892a2ca8d2a3ca912a4ca952a5ac6824a092e3f716b6691c0f6ec1c233255c9fc9efb1becf52a768d7ab94d30b572fb51ba9232c8d234b04623989b411f6b084e42ca7434039e303448d8ca236aafbd33d861f9e469f1a560c4a93b04f39632c1028d6a0d1a5226b095ed0506747e8b4b92a81f060093bb0912062801680647f0b85807fa1fe88039ce6894a0e71e159aca]
private theorem ok19_0 : checks us19 table19 9552 block19_0 = true := by decide +kernel

private theorem last19 : atId us19 table19 9553 = Fleet107.empty := by decide +kernel
private theorem sub19 : coversAll us19 ids19 = true := by decide +kernel
private theorem sample19 : ∀ j ∈ ids19, E107Copy91.Refuted j := by
  have h0 := start us19 table19
  have h1 : Certified us19 table19 9554 := extend h0 ok19_0
  exact E107SupportA639.lift us19 (finalize (k := 9553) h1 last19) ids19 sub19

private def us20 : List Nat := [2, 212, 395, 551, 683, 1011, 1053, 1103, 1115, 1121]
private def ids20 : List Nat := [20]
private def table20 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x656) else
  (0, 0)

private def block20_0 : List Nat := [
  0x4a7d2a04a892a2ca8d2a3ca912a4ca952a5892e691c0f6fb3a7becf52a769ee3ed52328d2c248c7da3403d46ca23ef461fa7c64ec3040694b414d2e25dc977bd346894a0e71e0a1aca,
  0x129f4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5800424b9a4703dbecf2559ea29efb3d4a9da7b8d30bed52348d2c2489b411f6ca743401f08f5197852363288daabef4008b334cf6187e791a7c6cc02e984ea93b04a720ecc100a806ddaadad43aa1cd5a1c2e6088c732a805663408d0efb929e4675a7c2a051a26254b00e09b138e096254e81f052e7b794400c]
private theorem ok20_0 : checks us20 table20 9552 block20_0 = true := by decide +kernel

private theorem last20 : atId us20 table20 9553 = Fleet107.empty := by decide +kernel
private theorem sub20 : coversAll us20 ids20 = true := by decide +kernel
private theorem sample20 : ∀ j ∈ ids20, E107Copy91.Refuted j := by
  have h0 := start us20 table20
  have h1 : Certified us20 table20 9554 := extend h0 ok20_0
  exact E107SupportA639.lift us20 (finalize (k := 9553) h1 last20) ids20 sub20

private def us23 : List Nat := [3, 212, 394, 551, 683, 792, 1011, 1053, 1103, 1115, 1121]
private def ids23 : List Nat := [23]
private def table23 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0x75e000435) else
  (0, 0)

private def block23_0 : List Nat := [
  0x4a7d29fca812a1ca892a2ca8d2a3ca912a4ca952a5ca9811a96bc691c3c7255a360c72b3d4b6a34c211a48cb23491386d04a748edc8d8daa8480cf61e46cc198f8b020e9491484ca2b61c04d073594694ca0ec104042686a95068609e8ff01100a24ad051f6abe8ca20e8861f8f89d8,
  0x4a812a1ca892a44a932a54a972a6046a691c3c708ca370cf52da8ae50f552328e63014caa0c3d15de694b414d2e2950a54c0426894a0e71e081aca,
  0x129f4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5ca98976294c11a8e703089a4703dc3c6ec1c23314cc9568dc2374cf433d4b6a235eae52efed308f54a6048d244e046239892fa6d04a748edb974eb4c17d0a248d8daa8480aef33d879189fcc4a96323df2e14b872d3d10d0a0ea6ccaa0ac8ae62c3d11785779a506ddb50ed5a1c2e8aa2a2b2a889e8440110eb4103fa3442be8e1d85643a200247c51f18e5829c925a0a14d399b5a6aa8d8c469979cc262b8abbd336c4f4aaccb9732c832d0f926258be29580bd014daada006aa1c7b99ee8e188c725e11822ccd1fd980]
private theorem ok23_0 : checks us23 table23 9552 block23_0 = true := by decide +kernel

private theorem last23 : atId us23 table23 9554 = Fleet107.empty := by decide +kernel
private theorem sub23 : coversAll us23 ids23 = true := by decide +kernel
private theorem sample23 : ∀ j ∈ ids23, E107Copy91.Refuted j := by
  have h0 := start us23 table23
  have h1 : Certified us23 table23 9555 := extend h0 ok23_0
  exact E107SupportA639.lift us23 (finalize (k := 9554) h1 last23) ids23 sub23

private def us28 : List Nat := [3, 213, 394, 550, 792, 1011, 1053, 1103, 1115, 1121]
private def ids28 : List Nat := [28]
private def table28 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x83a) else
  (0, 0)

private def block28_0 : List Nat := [
  0x12a04a8d2a3ca912a4ca952a59a4714cb3d4bbfc8ca4bec30cb1b2c6f0bf96dd283b202d65054e3c,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a96a53000624b16b65af1a46723461714cc761255a7c49f231bcc72b3d4d69b036bbfb194d3093b26e048d252592fa5a71b4129d14569f84450a18c8d8daaa49224e0974cf61e46c4ab30663e13e4c29b0aebf5467b19f0efadef0f2eb33b6fe7a609e72a80ece2cb94647b091100042d4a138958070b8b86d5a2a26d43c1586dd9eac6253774cb3aef27011224d6517e507]
private theorem ok28_0 : checks us28 table28 9552 block28_0 = true := by decide +kernel

private theorem last28 : atId us28 table28 9553 = Fleet107.empty := by decide +kernel
private theorem sub28 : coversAll us28 ids28 = true := by decide +kernel
private theorem sample28 : ∀ j ∈ ids28, E107Copy91.Refuted j := by
  have h0 := start us28 table28
  have h1 : Certified us28 table28 9554 := extend h0 ok28_0
  exact E107SupportA639.lift us28 (finalize (k := 9553) h1 last28) ids28 sub28

private def us29 : List Nat := [2, 394, 550, 792, 1011, 1053, 1103, 1115, 1121]
private def ids29 : List Nat := [29]
private def table29 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3e5) else
  (0, 0)

private def block29_0 : List Nat := [
  0x129f4a812a14a872a24a8d2a3ca912a4ca94a53092c691c617255a7ba9f233d4c0db4c27af48cb23494966d0000f29d14569f848d8daaa0ce24e33d8791b30663e13e4c2bc67b19f3d350bf9a1a927ac6c68604e43b3b96006b8b2e82e8d40d4,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a5294c24b1f925ad96bc691c616ec1becf14cc9569eea7c49f20162c7031cacf530368d7a7b8bbfb4c27af13b3234949611889224be9b40003ca749f83974f333e610c3445123636aa24e33d8791b30663e13e4c29b0aebf5467b2a84a0ed651c786eb9c04c80aad0cb396dc6252c6e6dd8eced438b2e51935681361c2e91fa4829a9ad4af2e887c444496821c09e6d39a65e05d1b5a92b1ffc54804ee469b18a2f1aef4c3bae025780f72a059bc4a8]
private theorem ok29_0 : checks us29 table29 9552 block29_0 = true := by decide +kernel

private theorem last29 : atId us29 table29 9553 = Fleet107.empty := by decide +kernel
private theorem sub29 : coversAll us29 ids29 = true := by decide +kernel
private theorem sample29 : ∀ j ∈ ids29, E107Copy91.Refuted j := by
  have h0 := start us29 table29
  have h1 : Certified us29 table29 9554 := extend h0 ok29_0
  exact E107SupportA639.lift us29 (finalize (k := 9553) h1 last29) ids29 sub29

private def us50 : List Nat := [2, 212, 395, 551, 683, 792, 1010, 1103, 1115, 1121]
private def ids50 : List Nat := [50]
private def table50 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block50_0 : List Nat := [
  0x129f4a7f2a04a852a1ca892a2ca8d2a3ca912a4ca952a5ac68fe0000424b8fdc5ad96bcc0d3ecf08cc95727f1e9e9ef8e6cc6fb1c89ee2b94d30b572fb53edc24e9ba86fd09223989b4071548ba9f8b084b93bd46f6ebf4c5e131eece694ae9f5b3345b4199a97e32b4fdda1ea9f783300c421487c0802215c0d00fbd27c64ec188e4930a5ca9ba9fe342056697725def4d1479283b00ed6515ce3c]
private theorem ok50_0 : checks us50 table50 9552 block50_0 = true := by decide +kernel

private theorem last50 : atId us50 table50 9552 = Fleet107.empty := by decide +kernel
private theorem sub50 : coversAll us50 ids50 = true := by decide +kernel
private theorem sample50 : ∀ j ∈ ids50, E107Copy91.Refuted j := by
  have h0 := start us50 table50
  have h1 : Certified us50 table50 9553 := extend h0 ok50_0
  exact E107SupportA639.lift us50 (finalize (k := 9552) h1 last50) ids50 sub50

private def us60 : List Nat := [3, 213, 551, 683, 793, 1011, 1082, 1103, 1115, 1121]
private def ids60 : List Nat := [0, 60]
private def table60 : Chunks := fun j =>
  if j = 0 then (0x6004002000, 0x19200054a000866) else
  (0, 0)

private def block60_0 : List Nat := [
  0x12a24a8b2a34a912a4ca952a58e704c4343d14cabaa39f2eff08d12fa67344510b8abd2b51ad4b110982129d3306daa86cf23,
  0x12a24a8b2a34a912a4ca952a58e704c4343cec1abaa39e235f08d04626733ad32a80f2a8a922a8eaf958129d312adaa86cf23,
  0x12a04a852a24a8b2a34a8f2a4ca952a58e704c41a470d5c9fcaea8e78d5cc23708f9c5523b1a00cf934812983400d9f9a4e77bab10cae8dfe6230df2afb2ada3a22a1c913caa03ca8b852a88a34fdb02daa2137ca2b61ec41328cc008,
  0x4a812a14a872a24a8b2a34a8f2a44a932a54a960018e704c41316691b2eed0f3b0727f1e8caea8e78bc8235ed5c800308d423708f8ec81189c5467348ed25936fae5d1a00e6b33e4d399e98d204a606d6b400d9fa9ca6939dee284a7647ff08f601b08f09cca61c1ac4aa405f1e9c804b718dc8425a48544d6aed2ec25d8ae92461918eba3976f29d3306daa940f23]
private theorem ok60_0 : checks us60 table60 9552 block60_0 = true := by decide +kernel

private theorem last60 : atId us60 table60 9555 = Fleet107.empty := by decide +kernel
private theorem sub60 : coversAll us60 ids60 = true := by decide +kernel
private theorem sample60 : ∀ j ∈ ids60, E107Copy91.Refuted j := by
  have h0 := start us60 table60
  have h1 : Certified us60 table60 9556 := extend h0 ok60_0
  exact E107SupportA639.lift us60 (finalize (k := 9555) h1 last60) ids60 sub60

private def us61 : List Nat := [2, 551, 683, 793, 1011, 1082, 1103, 1115, 1121]
private def ids61 : List Nat := [1, 61]
private def table61 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x443) else
  (0, 0)

private def block61_0 : List Nat := [
  0x12a04a852a1ca892a2ca8d2a3ca912a4ca9439c3bb6691b43d14cc9fcaeaa448bbfb57308d423708f92fa71519cd23b49650a21a00cf934e6aef34812981b5ad00367e5e7225ca729a4e77bb3700eb8c50c3832baa4c839a575988c87d9f2000b9c30791b6ab29d3e4e9a885b103caa762eb8c967b19eea003801813305222c7251c3ae3c60b1206d4ba413c900,
  0x4a812a14a872a24a8b2a34a8f2a44a932a50e704c4385eeed9a470d5b43cec1becf14cc9fcaea8e7c82124488d7a7b8bbfb57308d423708f825811889224be9c5467348ed25939e2f98428868042e2cf934e6aef3480af4ca606d6b400d9f979c89729ca6939deecdc03ae3142b10c3832baa4c97980e68dfe575988c87d8df2afb1f20ab68e8800baa1c822caa0cc198209a985b103caa762eb8c967b19eea003801813305220678b1c947015e3ae3c60b1206d4bb08a34485017c805a01ae739a1d283b4b0d6534f271e1b6648a17a8bbd3394b1629423b01f0592]
private theorem ok61_0 : checks us61 table61 9552 block61_0 = true := by decide +kernel

private theorem last61 : atId us61 table61 9553 = Fleet107.empty := by decide +kernel
private theorem sub61 : coversAll us61 ids61 = true := by decide +kernel
private theorem sample61 : ∀ j ∈ ids61, E107Copy91.Refuted j := by
  have h0 := start us61 table61
  have h1 : Certified us61 table61 9554 := extend h0 ok61_0
  exact E107SupportA639.lift us61 (finalize (k := 9553) h1 last61) ids61 sub61

private def us62 : List Nat := [212, 394, 551, 683, 793, 1011, 1082, 1103, 1115, 1121]
private def ids62 : List Nat := [2, 62]
private def table62 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block62_0 : List Nat := [
  0x4a812a14a872a24a8b2a34a8f2a44a932a54a9611a8e704c41a46d0f423314cc9fc8dc2baa39f2b94bbfb57308d423708f8e624be9c5467348ed259417d0a21a010b8b3e4d39abbcd202bd32981b5ad00367e9939a4e77b8804c3807e6575a5d43d523ceb6a048d0f08a36a89aa2b05b182129d3306daa910f23]
private theorem ok62_0 : checks us62 table62 9552 block62_0 = true := by decide +kernel

private theorem last62 : atId us62 table62 9552 = Fleet107.empty := by decide +kernel
private theorem sub62 : coversAll us62 ids62 = true := by decide +kernel
private theorem sample62 : ∀ j ∈ ids62, E107Copy91.Refuted j := by
  have h0 := start us62 table62
  have h1 : Certified us62 table62 9553 := extend h0 ok62_0
  exact E107SupportA639.lift us62 (finalize (k := 9552) h1 last62) ids62 sub62

private def us63 : List Nat := [3, 213, 395, 683, 793, 1011, 1082, 1103, 1115, 1121]
private def ids63 : List Nat := [3, 63]
private def table63 : Chunks := fun j =>
  if j = 0 then (0x6004002000, 0x54a00023e000323) else
  (0, 0)

private def block63_0 : List Nat := [
  0x12a04a852a1ca892a2ca8f2a4ca952a58007170bb071d81e90bcd235ec6536ce4c784625a72886e5d0fb8bb0ace0405216026503107a507db6f,
  0x4a812a14a872a2ca8d2a3ca952a58007170af344c7a8872a809944049e94b39b6de6d68310d39a14f259061c89,
  0x12a14a872a24a8d2a44a932a54a96001b43cec19e908d7b6ccdb384630b64430eb4caa23f68fdeb1a99ccb51903e8a922a8eaf982129d3306daa884f23,
  0x4a812a14a872a24a8d2a3ca912a4ca952a580061199a46ba0343d1d849fc7a40010c653572db236ccdb3b6d65a71c543e7c2d90bb44310cf44d03ee3812bb09ed0ba4c0eca9d8d2d2a88fda3f78fd8b1aac6cb1d36fa6731a0123b1e98b51b480cf909ee40fb4012981a4ed9faa7c77b8a5aac4123e37fae1437cad3cab68f28a874aa40d9370e7a70a3447e9202ba3982129d3306daa958f23]
private theorem ok63_0 : checks us63 table63 9552 block63_0 = true := by decide +kernel

private theorem last63 : atId us63 table63 9555 = Fleet107.empty := by decide +kernel
private theorem sub63 : coversAll us63 ids63 = true := by decide +kernel
private theorem sample63 : ∀ j ∈ ids63, E107Copy91.Refuted j := by
  have h0 := start us63 table63
  have h1 : Certified us63 table63 9556 := extend h0 ok63_0
  exact E107SupportA639.lift us63 (finalize (k := 9555) h1 last63) ids63 sub63

private def us75 : List Nat := [3, 213, 395, 550, 682, 1011, 1082, 1103, 1115, 1121]
private def ids75 : List Nat := [15, 75]
private def table75 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x245) else
  (0, 0)

private def block75_0 : List Nat := [
  0x12a04a852a1ca892a2ca8d2a3ca912a4ca952a5800639bb9fd1d81e90aeb220ac6536ccdb3b6d60e8169d0ef44d0dbe0fb8b6a1e98bb09138ba489f0a5aa96e5c89728c97326cccd336c65210c2432ae8e6584a747918c5b55,
  0x12a04a852a1ca892a2ca8d2a3ca912a4ca952a5800639bb9fcec1c8a87a42bac882a35ecddb6cc0e816fe11899810ef36f8c88bad31e9ada87a64790c8991392982a7c27c367ea57296aa5b9dee27b97225ca2b10296b25cc9b0dfe48fb334cdb0df2b851948ab6ac1ea3f8e9f2a809c27a536de0caa1cc8743abe6584a74791925b55]
private theorem ok75_0 : checks us75 table75 9552 block75_0 = true := by decide +kernel

private theorem last75 : atId us75 table75 9553 = Fleet107.empty := by decide +kernel
private theorem sub75 : coversAll us75 ids75 = true := by decide +kernel
private theorem sample75 : ∀ j ∈ ids75, E107Copy91.Refuted j := by
  have h0 := start us75 table75
  have h1 : Certified us75 table75 9554 := extend h0 ok75_0
  exact E107SupportA639.lift us75 (finalize (k := 9553) h1 last75) ids75 sub75

private def us78 : List Nat := [2, 212, 550, 682, 1011, 1052, 1082, 1103, 1115, 1121]
private def ids78 : List Nat := [78]
private def table78 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block78_0 : List Nat := [
  0x12a04a852a1ca892a2ca8d2a3ca912a4ca952a5800439bc08e7993ecf1d848a87a59e9eaeb2960daf27b8cdd89f230b16fec5d09226601ee4c88be60b0e47a600647903aab2272981438d9fc7b477bb228735ae4ed7f924cb7d8a5c453aa765c8c0eec97054accd25a465225a0f939d8129d3656daab68a7919dfe6581ce8cdb361ec9b2e065ca1348aa]
private theorem ok78_0 : checks us78 table78 9552 block78_0 = true := by decide +kernel

private theorem last78 : atId us78 table78 9552 = Fleet107.empty := by decide +kernel
private theorem sub78 : coversAll us78 ids78 = true := by decide +kernel
private theorem sample78 : ∀ j ∈ ids78, E107Copy91.Refuted j := by
  have h0 := start us78 table78
  have h1 : Certified us78 table78 9553 := extend h0 ok78_0
  exact E107SupportA639.lift us78 (finalize (k := 9552) h1 last78) ids78 sub78

private def us80 : List Nat := [2, 212, 395, 551, 683, 792, 1011, 1052, 1082, 1103, 1115, 1121]
private def ids80 : List Nat := [80]
private def table80 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0x443000656) else
  (0, 0)

private def block80_0 : List Nat := [
  0x129f4a892a2ca8f2a5ca992a6ac683f73ecf27f0e6c9ee357224e89227153d46c7b96d0fdda7de97725def4d1479283b00ed65074e3c,
  0x4a7f2a0ca852a1ca892a2ca8d2a3ca952a5ca992a6800424b96bd08cc9fc7a7a7bec722b94d5cbedc6fd0e63216c8bab93bf4cce6a7d6666a1ea0cc03108521f02008caa01598d08fb929fe9f0aa6e297124c6dcb506d4f1c0e70c1e46bf7b6aa4ddca746060e997e,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a972a64a9a001092824b96b65af3d72ba032eefb3c233255c9fc7a29e9e7a8a7bec6fb1c897b129463c27b8ae534c2d5c8000fb53edc6ea1bf42a03f062488e626d048bac212e4ec382ada9f2bd46f6ebf4d0491784ce6aa1c4fe27d6ccd199aa3cb2b4cc021ea26e03307f30310018a1487c0802215c0d00fbd27c64f3a56e19dcaa01598d023420d0efb929e4a7fa7c2a052a6e2548a5c493188e41993aab6ca0ec6dd826cd438258d5a207c7b780192a89c2e60899d631c9a2614bb00e9539ec9c7]
private theorem ok80_0 : checks us80 table80 9552 block80_0 = true := by decide +kernel

private theorem last80 : atId us80 table80 9554 = Fleet107.empty := by decide +kernel
private theorem sub80 : coversAll us80 ids80 = true := by decide +kernel
private theorem sample80 : ∀ j ∈ ids80, E107Copy91.Refuted j := by
  have h0 := start us80 table80
  have h1 : Certified us80 table80 9555 := extend h0 ok80_0
  exact E107SupportA639.lift us80 (finalize (k := 9554) h1 last80) ids80 sub80

private def us84 : List Nat := [3, 213, 395, 792, 1103, 1115, 1121]
private def ids84 : List Nat := [24, 54, 84]
private def table84 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x37b) else
  (0, 0)

private def block84_0 : List Nat := [
  0x129f4a852a1ca892a34a8f2a4294cb1a0006ec1c7607a4235ec6536c6db384625a70ecce788fb8bb0ad724492200279833a7a6075b7b,
  0x4a7d2a14a872a24a8b2a34a8f2a4294cb1a000727f1e90d5cb6c6db59c543b344d0c7b96d12a816dcc809c78d654a0eb5bb9ce446a1fe279833a7a6089b7b]
private theorem ok84_0 : checks us84 table84 9552 block84_0 = true := by decide +kernel

private theorem last84 : atId us84 table84 9553 = Fleet107.empty := by decide +kernel
private theorem sub84 : coversAll us84 ids84 = true := by decide +kernel
private theorem sample84 : ∀ j ∈ ids84, E107Copy91.Refuted j := by
  have h0 := start us84 table84
  have h1 : Certified us84 table84 9554 := extend h0 ok84_0
  exact E107SupportA639.lift us84 (finalize (k := 9553) h1 last84) ids84 sub84

private def us184 : List Nat := [2, 213, 395, 683, 793, 1011, 1053, 1082, 1102, 1121]
private def ids184 : List Nat := [184]
private def table184 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3d9) else
  (0, 0)

private def block184_0 : List Nat := [
  0x4a812a0ca872a24a8b2a34a8f2a44a952a5846c4c59a466daaf20cf548ca51c2f26bfd457115cc576ece1c532604a0e8dbb568d3e3594d439b766f09c04b98925248fae14b872d3d10c0f288df958aee2b1385a68c18c5,
  0x4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5846c4c59a466dac0f71859e04d50af20cf52a76c0db690703bb1d2328d2c525b455157236a51c2f26f1aa0aebc9025ebfd457094719d8ece1c5325d236ed5a34f6d439b76aa04aa06792d4cd1934684438f28a689e5c8ed1582dad0482da809ee7868a5aebe123eb87443009f237e84dbb905a6c6951d2318ac4d2f967669354d9c368a77fb2ce6250c967ba80181488c423151336a772f686d99b2ad3c999a6a]
private theorem ok184_0 : checks us184 table184 9552 block184_0 = true := by decide +kernel

private theorem last184 : atId us184 table184 9553 = Fleet107.empty := by decide +kernel
private theorem sub184 : coversAll us184 ids184 = true := by decide +kernel
private theorem sample184 : ∀ j ∈ ids184, E107Copy91.Refuted j := by
  have h0 := start us184 table184
  have h1 : Certified us184 table184 9554 := extend h0 ok184_0
  exact E107SupportA639.lift us184 (finalize (k := 9553) h1 last184) ids184 sub184

private def us185 : List Nat := [3, 212, 395, 683, 793, 1011, 1053, 1082, 1102, 1121]
private def ids185 : List Nat := [185]
private def table185 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x436) else
  (0, 0)

private def block185_0 : List Nat := [
  0x12a04a832a14a872a2ca8d2a3ca912a4ca952a59316691c3c71859e04d50af20cf52da8c0db690703c8cad15455c51c2f26fddaf24bfd4570a2119d8df59c522b63568d439b76ac8ae62cb38e02494989437c923e41a13b2ab6aae2b852396913aa1d056acae11d04ca26580103ff1ec47b513362e1382ee0d15825a6c6951d23134c62af68be59b2a4d534d4405b4f2b3e14cdb3,
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a593166919b6b03dc3c71859e04d50af20cf433d4b6a3036da41c0ea6048ca44e1496d15455c51c2f26fdda3b691caf24bfd457115cc5769f7848067637d725d4981283893ad3db4f8d654aa07011dfe6701bc2b4c368ad05aa2c441b670b2989e87668ee4a540b4500c04d60041ec47b50b84e0d15831d214589a]
private theorem ok185_0 : checks us185 table185 9552 block185_0 = true := by decide +kernel

private theorem last185 : atId us185 table185 9553 = Fleet107.empty := by decide +kernel
private theorem sub185 : coversAll us185 ids185 = true := by decide +kernel
private theorem sample185 : ∀ j ∈ ids185, E107Copy91.Refuted j := by
  have h0 := start us185 table185
  have h1 : Certified us185 table185 9554 := extend h0 ok185_0
  exact E107SupportA639.lift us185 (finalize (k := 9553) h1 last185) ids185 sub185

private def us186 : List Nat := [2, 212, 683, 793, 1011, 1053, 1102, 1121]
private def ids186 : List Nat := [186]
private def table186 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block186_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a480044c59a4703dc6167a49e9ecf433d4a9d8a5cbd348ca4caaf26fddc57115da884714ca0e265b568d650ff0d43aca66ddb41649499c0b988ace02]
private theorem ok186_0 : checks us186 table186 9552 block186_0 = true := by decide +kernel

private theorem last186 : atId us186 table186 9552 = Fleet107.empty := by decide +kernel
private theorem sub186 : coversAll us186 ids186 = true := by decide +kernel
private theorem sample186 : ∀ j ∈ ids186, E107Copy91.Refuted j := by
  have h0 := start us186 table186
  have h1 : Certified us186 table186 9553 := extend h0 ok186_0
  exact E107SupportA639.lift us186 (finalize (k := 9552) h1 last186) ids186 sub186

private def us187 : List Nat := [3, 213, 394, 550, 683, 793, 1011, 1053, 1082, 1102, 1115, 1121]
private def ids187 : List Nat := [187]
private def table187 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block187_0 : List Nat := [
  0x4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5ca992a6800624b13166919b6b170c6167812ecad50c7609f127d4bc833d4bcd3036da41c0ec6513b251148ca4c79496d15455d21116d2bc9b90a947a7e0bc931f515c457682b093867649804851c5325d4a0e09834f8dc63568d3db5940959e9cd43a07a6dd9ee0625001acb385207011dfe3091bc2da2a950a8b367100b8a347669eac480b774ba896a28c]
private theorem ok187_0 : checks us187 table187 9552 block187_0 = true := by decide +kernel

private theorem last187 : atId us187 table187 9552 = Fleet107.empty := by decide +kernel
private theorem sub187 : coversAll us187 ids187 = true := by decide +kernel
private theorem sample187 : ∀ j ∈ ids187, E107Copy91.Refuted j := by
  have h0 := start us187 table187
  have h1 : Certified us187 table187 9553 := extend h0 ok187_0
  exact E107SupportA639.lift us187 (finalize (k := 9552) h1 last187) ids187 sub187

private def us188 : List Nat := [2, 394, 550, 683, 793, 1011, 1053, 1102, 1121]
private def ids188 : List Nat := [188]
private def table188 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block188_0 : List Nat := [
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a5092c4c59a470f1c6169eea7c4bc833d0cf530367af13b2b2748ca525800ebc9bc6a9f8457115da47024e1c5328384d83b9b568d650b42d43a98a6ddb41662519c0cb38c8e02]
private theorem ok188_0 : checks us188 table188 9552 block188_0 = true := by decide +kernel

private theorem last188 : atId us188 table188 9552 = Fleet107.empty := by decide +kernel
private theorem sub188 : coversAll us188 ids188 = true := by decide +kernel
private theorem sample188 : ∀ j ∈ ids188, E107Copy91.Refuted j := by
  have h0 := start us188 table188
  have h1 : Certified us188 table188 9553 := extend h0 ok188_0
  exact E107SupportA639.lift us188 (finalize (k := 9552) h1 last188) ids188 sub188

private def us191 : List Nat := [2, 212, 395, 551, 793, 1011, 1053, 1082, 1102, 1115, 1121]
private def ids191 : List Nat := [191]
private def table191 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3df) else
  (0, 0)

private def block191_0 : List Nat := [
  0x129f4a812a0ca852a1ca892a2ca8d2a3ca912a4ca972a6000424b9a466dac0f71e23b072559ea2cf52a76c88a35ed30c8ca34b16fe5b49f0885431ec0089842c7c3d2f00f19feccec8389772950689bf36786856630949829f4b6a034081d2d3e4678dad29e4c2b9e5ca0515c8bab09524a90f522a02db6ab6aae26deaa1d057351434381f4d6296c88779c40eba31de0fb94e402,
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a6000424a092e6919b6b023bde503dc788781315ed2235427a29e967a79ea2cf433d4a582a76c88b6906c29c0e00009f22971ab298348ca34b16feba6312ad1539accfa96d2f1abf767c219b8c7b251ca210022fba96ce26585789f08fe12a81c52d504974d5a1bdad3db50e4a716326dd8a80a0d1252b6caae2257ae62419c15c7e89dfe325805ada29eea18a36700061dd07668522154be9830aa5b6a56142ea05245c254bc2a3d4b36b22495c86159796cc430a7283c968bf53594d3993767011afc608aa1288b99d8342020687f20c0ff]
private theorem ok191_0 : checks us191 table191 9552 block191_0 = true := by decide +kernel

private theorem last191 : atId us191 table191 9553 = Fleet107.empty := by decide +kernel
private theorem sub191 : coversAll us191 ids191 = true := by decide +kernel
private theorem sample191 : ∀ j ∈ ids191, E107Copy91.Refuted j := by
  have h0 := start us191 table191
  have h1 : Certified us191 table191 9554 := extend h0 ok191_0
  exact E107SupportA639.lift us191 (finalize (k := 9553) h1 last191) ids191 sub191

private def us192 : List Nat := [3, 213, 682, 793, 1011, 1053, 1082, 1102, 1121]
private def ids192 : List Nat := [192, 195]
private def table192 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3df) else
  (0, 0)

private def block192_0 : List Nat := [
  0x4a7d2a04a852a1ca8b2a34a8ea530006691c788cf5322323296fea21b9c90be21feb1b039a3f7b6f82651e987a509e6dba911b1258796b1,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a50006691ba630f1c6171e21e04bb2b542cf433d48b5ada8c0db222da41c0eb2748ca10194965bfb4550b8b90a0fc1318a21a14edc89ea12a81214714b718d5a1e9cd439b769bb2a80c100a5a4ec123e41a2e1d10cb6e87a509940a20fde3fc8294b1aac6c4ca218a67642febd59f3f283b41600db59467005c87010df2c3d2adaab895dea8741585720a347ab30a6480b76eddd2f5e4be44511461334bbd2ea23ffacf2b2f10186ca9352d352f9ad3c9c4db3]
private theorem ok192_0 : checks us192 table192 9552 block192_0 = true := by decide +kernel

private theorem last192 : atId us192 table192 9553 = Fleet107.empty := by decide +kernel
private theorem sub192 : coversAll us192 ids192 = true := by decide +kernel
private theorem sample192 : ∀ j ∈ ids192, E107Copy91.Refuted j := by
  have h0 := start us192 table192
  have h1 : Certified us192 table192 9554 := extend h0 ok192_0
  exact E107SupportA639.lift us192 (finalize (k := 9553) h1 last192) ids192 sub192

private def us200 : List Nat := [2, 212, 395, 551, 683, 1011, 1053, 1082, 1102, 1115, 1121]
private def ids200 : List Nat := [200]
private def table200 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block200_0 : List Nat := [
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a972a64240001092e39c1a466dac0f6ec1c9567a8a7beaebb3d4a9da35ed30bed4fb5bedc5ad48ca34b47db222a1703401f08ca23ef4008987e9f193aa4ec20ecc1030446dd9b7ad43b514d5a358a714bd2e67fa5dc68985672608d023423ee4d3e29e4a7fa7c2b88a814a0b8952257826c3de825858b207cc431edebfb80184e09842952b33acd1852e78681dada836b47971c40bab12a42a02adaab8aa1d0570c7207d182c877b314ebab36c1071c4bce]
private theorem ok200_0 : checks us200 table200 9552 block200_0 = true := by decide +kernel

private theorem last200 : atId us200 table200 9552 = Fleet107.empty := by decide +kernel
private theorem sub200 : coversAll us200 ids200 = true := by decide +kernel
private theorem sample200 : ∀ j ∈ ids200, E107Copy91.Refuted j := by
  have h0 := start us200 table200
  have h1 : Certified us200 table200 9553 := extend h0 ok200_0
  exact E107SupportA639.lift us200 (finalize (k := 9552) h1 last200) ids200 sub200

private def us209 : List Nat := [2, 394, 550, 792, 1011, 1053, 1082, 1102, 1115, 1121]
private def ids209 : List Nat := [209]
private def table209 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3e0) else
  (0, 0)

private def block209_0 : List Nat := [
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca912a4ca96a53092c5af1a466dac616781315e9eea7c49f231cacf53036da41ebc4ecc8ca525b30600394569f820ce24e159a714c974d5a34f6d4398f86dd93e462530aecb3c67a7013595283bd350bf9a1a927ac6c68604e43b3b96006b8b2e82e9080d4,
  0x4a7d2a04a832a14a872a24a8d2a3ca912a54a9687ea94c24b1a466da9c8d185c9569eea7c8cf433d4d69b036d309ebc69148ca525800e9f809392a842f867f99fab1b1a26f2d0ecf2608b2ed3e04d891fc67ac2b95c84f928166400950cc69e5cd1ab6b469e36a0aa69e1aebe3e99129a2509af2d62220911a21c02b299782c692b443413badc82ed1387b0]
private theorem ok209_0 : checks us209 table209 9552 block209_0 = true := by decide +kernel

private theorem last209 : atId us209 table209 9553 = Fleet107.empty := by decide +kernel
private theorem sub209 : coversAll us209 ids209 = true := by decide +kernel
private theorem sample209 : ∀ j ∈ ids209, E107Copy91.Refuted j := by
  have h0 := start us209 table209
  have h1 : Certified us209 table209 9554 := extend h0 ok209_0
  exact E107SupportA639.lift us209 (finalize (k := 9553) h1 last209) ids209 sub209

private def us336 : List Nat := [2, 212, 683, 793, 1011, 1053, 1103, 1114, 1121]
private def ids336 : List Nat := [336]
private def table336 : Chunks := fun j =>
  if j = 0 then (0x2000, 0xec2) else
  (0, 0)

private def block336_0 : List Nat := [
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a500044c59a466dac08f03dc6171b7aefcd979e927a59e9e7a8af20cf433d4a582a76c0d89f22972f4ccf3c8ca525932a66d1470bc9bc6afdda0ae6edaff915cc5769472470a211bb525d4981274ca032838ad8265c55cd3db4f8d651ebc3f80ff0bc91d8a003aca2b29acaa1363402d05b42606999bc67019c47012e624949a52d0534606791c42bab12a42a02ae305681c6d45357a6de9bf8495adb6b94ae72419924c6c11c083259a4e6dcb4f2d681eead003508d3a3596006344c4b09c6a14899d82a3bafc70c2b0a84eb576a70c7246d70c50be32189a7,
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a500044c413166919b6b023c0f7185c6debbf365efb39e927a59e9e7a8af20cf433d4a582a7627c8a5cbd333cf2328d2c4ca99b451c2f26f1abf767c21bb6bfe457315da51c91c28840089bb525d4981280ca0e2b6099715734f6d3e35947af0fe03fc2f24762800eb28aca6b2a84d8d058b366701c04b989252694b414d1819e4710aeac4a90a80ab6a992a870b4e34385669773d232a8358a719a7b61f7c6a71c92fe4c4b137853eacba3ff1336bdb1b2ed373424d329a546bd1256aa12db6b94ae722eb10664931b0432595d8623b4f27bab0e2cad34e800612c2cbf85222a39820ac29c30a70b5763141b5c4d3a517c6]
private theorem ok336_0 : checks us336 table336 9552 block336_0 = true := by decide +kernel

private theorem last336 : atId us336 table336 9553 = Fleet107.empty := by decide +kernel
private theorem sub336 : coversAll us336 ids336 = true := by decide +kernel
private theorem sample336 : ∀ j ∈ ids336, E107Copy91.Refuted j := by
  have h0 := start us336 table336
  have h1 : Certified us336 table336 9554 := extend h0 ok336_0
  exact E107SupportA639.lift us336 (finalize (k := 9553) h1 last336) ids336 sub336

private def us337 : List Nat := [3, 213, 394, 550, 683, 793, 1011, 1053, 1103, 1114, 1121]
private def ids337 : List Nat := [337]
private def table337 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3d8) else
  (0, 0)

private def block337_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca972a6000624b13104c59a466dac5c30f1c616cdd1e8c9eea7c4bc833d0cf52f34be8ada8c0d892a4ecb3cf232931e4d9913852599b45b4af26e42a51ea21a8a89f81bb6c7b457282b099426789386ed16cf2600fde4010fd809842e2d3e2c6a4109fea095b71805d207a7a709f07b8296a0068520309295100b9eacddc37750c845411552c70bc699d8a8a344c28d3400693988ccadb2be62298de6a834bad1819e44821204bac923476a1a38da034dcda2b4ca77e9aa4ce11d4c71,
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a972a6000624b13104c59a466dac5c303dc616ebd46ded30365e7a327ba9f12f20cf433d4bcd2fa2a9db03624a93b2cf3c8ca4c7936634b149695819b451c16d2bc9b90a947a88694fa7e06da2ff8c7b457315da0ac265093925d16cf274ca0e3f7900409834f6d6510420959d8adc6207ad499e9c7b81b8c006a702148052c14d8c24307a9507c1c02e00901927ab056a81b3770ddd05d10c3432113c4554b1bac70ba6af1a6894aa04809c2c28d1c42a87331aaa32ada3278df262e85c838526f0ad61a54a97b424293b4dc48d208d1c]
private theorem ok337_0 : checks us337 table337 9552 block337_0 = true := by decide +kernel

private theorem last337 : atId us337 table337 9553 = Fleet107.empty := by decide +kernel
private theorem sub337 : coversAll us337 ids337 = true := by decide +kernel
private theorem sample337 : ∀ j ∈ ids337, E107Copy91.Refuted j := by
  have h0 := start us337 table337
  have h1 : Certified us337 table337 9554 := extend h0 ok337_0
  exact E107SupportA639.lift us337 (finalize (k := 9553) h1 last337) ids337 sub337

private def us354 : List Nat := [3, 213, 395, 792, 1011, 1053, 1103, 1114, 1121]
private def ids354 : List Nat := [354]
private def table354 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0xbe4000377) else
  (0, 0)

private def block354_0 : List Nat := [
  0x129f4a852a1ca892a2ca8d2a3a94cb1a00065ad9c8c7a431bcd69b6c6db39b803b34430b51b9ac44421fc279833a7a606db7b,
  0x4a7d2a04a832a14a872a24a8b2a34a8f2a44a932a52c680018fdc5ad9a466da9c8ce98c6ded97bb067a436e0c6eb3d4d69a2d6db1b6ce7a548ca1018ecd10c03f051c2e1cb723722bfe123e7a84974296b4f6aa02a847629a526deb414d453460d62caa05b199e4c74328061fa8c826a9070e6f39cae739c67274ca0e8d73526d6503926e31c423efaa96cc6aed629898baba9950936,
  0x129f4a812a0ca852a1ca892a2ca8d2a3ca912a4ca94a532c680018fdc5ad9a466da9c8ce98c6171b7b65eec19e90db831bacf535a68b5b036db1b6cedb4b6d67a548ca10194963b3443112a44d115203f051c2e1cb722f1adc8aff848f9ea125d0a5ad3daa80aa11d8a6949b7ad053514d18358b2a816c667931d0ca0187ea3209aa41c4aa287f833a0cfb6f68819e987cf89e600d82b444682b6b59ad6e719c9d328393028d73526d651b8c710a2ee9c0b31a0bb05d062e8e1449b2b58ba9ab78bb58abc3ef9eac0e49cdbb1]
private theorem ok354_0 : checks us354 table354 9552 block354_0 = true := by decide +kernel

private theorem last354 : atId us354 table354 9554 = Fleet107.empty := by decide +kernel
private theorem sub354 : coversAll us354 ids354 = true := by decide +kernel
private theorem sample354 : ∀ j ∈ ids354, E107Copy91.Refuted j := by
  have h0 := start us354 table354
  have h1 : Certified us354 table354 9555 := extend h0 ok354_0
  exact E107SupportA639.lift us354 (finalize (k := 9554) h1 last354) ids354 sub354

private def us444 : List Nat := [3, 213, 395, 792, 1010, 1053, 1083, 1102, 1114, 1121]
private def ids444 : List Nat := [444]
private def table444 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0x38600037b) else
  (0, 0)

private def block444_0 : List Nat := [
  0x129f4a7f2a14a872a24a8b2a3ca912a5294cb1a00065af3ab87a431c48c5b6c6db436d210a0ecd12544e4dcd2e827a9129629faaec6f3b534d629c76b5eb9e44492200279833a7a60a5b7b,
  0x129f4a7f2a04a852a1ca892a2ca8f2a42c68001846611b16bceae46827a31e900042362c712316c2b8002db1b6c810a15500158ecce4839fa3c737b8882ad1e7b0ada044e4aa123e343e6ada97e2d0a0b202b25eea58876427c03407a60d5b7b,
  0x4a7d29fca832a14a872a24a8b2a34a8f2a44a932a54a96b1a00063f716ba5af2a74eae4682d80bb0727f1e8c7a436e05ae31c48c5b0ae74e0002db236d0db4b6d67a517b410a15506ee44951394548a2a041edcd389ae7e8f1c54b2e82bc6899edc89ea4b4792967a82da029f8a5aaba2aec80a9bc86f3807ed4c3534cc6b58a71dad7a414c82ccbc18f2a3a09b67f380652a816dd23e31fed0fb336632a56819d106861e18bb2a89a6262aa6fecbd86eed48126d26faea648d22d0b610f440db8354dc3a2687a71f3e2938036a9785d0ad61e070a]
private theorem ok444_0 : checks us444 table444 9552 block444_0 = true := by decide +kernel

private theorem last444 : atId us444 table444 9554 = Fleet107.empty := by decide +kernel
private theorem sub444 : coversAll us444 ids444 = true := by decide +kernel
private theorem sample444 : ∀ j ∈ ids444, E107Copy91.Refuted j := by
  have h0 := start us444 table444
  have h1 : Certified us444 table444 9555 := extend h0 ok444_0
  exact E107SupportA639.lift us444 (finalize (k := 9554) h1 last444) ids444 sub444

private def us453 : List Nat := [3, 213, 395, 683, 793, 1011, 1102, 1114]
private def ids453 : List Nat := [453]
private def table453 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x18d) else
  (0, 0)

private def block453_0 : List Nat := [
  0x4a812a14a872a24a8b2a34a8f2a44a92001846611b1310e17b9fd170aefcd303602d979e8c7a400108d8a084bcd1d3876e0002db4131e0158fca028b84a7b641b2aab816c7a504707f0b6dedb8801a3f903100c61ee6b20a14e34f1a86e42390c309b48268948f8d1339e4cfc19d88601a4a6072a7840f0c94b4f2192b85031e48f8738296a5581269391f6,
  0x4a812a0ca852a1ca892a2ca8d2a3ca912a480064c41a47170b602d979e90bcd2fa274e1db8db236ccdb436d24c793670b643bd0c044e4a21a8a8b6a11392a809942678fde3f62c6ab1bb6fb23548f87a633d8cfc09f07629a4aa572966ba6bad49b92a7827b9a86296b48248fb44cb8519d8b4f12028aa0f280d9370ee409e9c8538a340a22a1cab68df2172003615a9f3e009218a7c18294307906831716864a]
private theorem ok453_0 : checks us453 table453 9552 block453_0 = true := by decide +kernel

private theorem last453 : atId us453 table453 9553 = Fleet107.empty := by decide +kernel
private theorem sub453 : coversAll us453 ids453 = true := by decide +kernel
private theorem sample453 : ∀ j ∈ ids453, E107Copy91.Refuted j := by
  have h0 := start us453 table453
  have h1 : Certified us453 table453 9554 := extend h0 ok453_0
  exact E107SupportA639.lift us453 (finalize (k := 9553) h1 last453) ids453 sub453

private def us465 : List Nat := [3, 213, 395, 550, 682, 1011, 1102, 1114]
private def ids465 : List Nat := [465]
private def table465 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block465_0 : List Nat := [
  0x4a812a14a872a24a8b2a34a8f2a44a920018e6ee7f3602d979e90aeb220a74e1db8db336d20e816ff1e643bd13936f8c88b224b6a1e991e2a6e4a9e113876289f0ba6bad4a57296627b9716296b24e48fc830b8510ca8742c1e3a7832a0c3b6de8519e947c109c200928fe15aaada1721006f9]
private theorem ok465_0 : checks us465 table465 9552 block465_0 = true := by decide +kernel

private theorem last465 : atId us465 table465 9552 = Fleet107.empty := by decide +kernel
private theorem sub465 : coversAll us465 ids465 = true := by decide +kernel
private theorem sample465 : ∀ j ∈ ids465, E107Copy91.Refuted j := by
  have h0 := start us465 table465
  have h1 : Certified us465 table465 9553 := extend h0 ok465_0
  exact E107SupportA639.lift us465 (finalize (k := 9552) h1 last465) ids465 sub465

private def us510 : List Nat := [3, 213, 551, 683, 793, 1011, 1083, 1103, 1115, 1120]
private def ids510 : List Nat := [510]
private def table510 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x267) else
  (0, 0)

private def block510_0 : List Nat := [
  0x12a04a852a1ca892a2ca8d2a3ca912a4ca952a5800639c13104c59a470d59e0679944f5275b622aea2baa39e2f20cf436bcbb3354439b423508f37b909212d670448e32532bb10f699cca8933e0d30b49ed0d4a4ccfa36606929dba72e32a2d7297426211cb6b281a48afb0ee66a40e88730244e73a37167a73f6ca210ad813280107b08b42a61a98a6bc1afc735b4ded81b470da699ef29cbadf11fa2b0b5482da3cab7ca2e117cf62,
  0x4a812a14a872a24a8b2a34a8f2a44a932a54a960018e704c41316e179a467819e64ec04931275b6227a32ba8aea8e78bc833d0daf2358d22b5440009fc308d423c3b242481171b0c7040065238c94cdbeabb0e56299a6732a24cf834c2d279e98d0d4a4c6d00a02cfa3660a6d1a4a76e8a0c72e30c8ca89ff8d729742621006c72d9a4861f9a90ca11cc073a4aa028d11f9096c3c27a72e78aed2c08dc82e303a5454e45b93ec1aa10a4984867c6bc258c735993ad81b392da6b32329c977abaf9b88cb]
private theorem ok510_0 : checks us510 table510 9552 block510_0 = true := by decide +kernel

private theorem last510 : atId us510 table510 9553 = Fleet107.empty := by decide +kernel
private theorem sub510 : coversAll us510 ids510 = true := by decide +kernel
private theorem sample510 : ∀ j ∈ ids510, E107Copy91.Refuted j := by
  have h0 := start us510 table510
  have h1 : Certified us510 table510 9554 := extend h0 ok510_0
  exact E107SupportA639.lift us510 (finalize (k := 9553) h1 last510) ids510 sub510

private def us513 : List Nat := [3, 213, 395, 683, 793, 1011, 1083, 1103, 1115, 1120]
private def ids513 : List Nat := [513]
private def table513 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x18d) else
  (0, 0)

private def block513_0 : List Nat := [
  0x4a852a1ca8b2a34a912a4ca94001b85eec0235811739587a50470db7801a0c41ee6853a15ce440c4b25329b4d30868da0,
  0x4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a580064c41a471709e067993b011ca49d6d889e8c7a433d0bcd2fa2da4b6bc8d63160d510002db236ccdb536d64c79366c4b045c59c9c110b643bd0ca4548a21a8a8e560f9ea892d44b6a2c9cb9e0f2844e2e30560caa0265099e3f78ff23f62c6ab1cb6fa67319d9238c94c7a63434d1333e0d30b49e27c33e8d004a4c6d029666929a4ed9829b46a41cc076e8a0c73a32a27fe174201b116e1aa26129859af06bf1cd6d37b606d1c369a67bca72bafbade48322b028d03647a71d9b87]
private theorem ok513_0 : checks us513 table513 9552 block513_0 = true := by decide +kernel

private theorem last513 : atId us513 table513 9553 = Fleet107.empty := by decide +kernel
private theorem sub513 : coversAll us513 ids513 = true := by decide +kernel
private theorem sample513 : ∀ j ∈ ids513, E107Copy91.Refuted j := by
  have h0 := start us513 table513
  have h1 : Certified us513 table513 9554 := extend h0 ok513_0
  exact E107SupportA639.lift us513 (finalize (k := 9553) h1 last513) ids513 sub513

private def us530 : List Nat := [2, 212, 395, 551, 683, 792, 1011, 1083, 1103, 1115, 1120]
private def ids530 : List Nat := [530]
private def table530 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0x3db000656) else
  (0, 0)

private def block530_0 : List Nat := [
  0x129f4a892a2ca8f2a4ca952a5ac683f73ec92758e6c9ebb54424e891c7043d2cc7516c6fdd27de976a5dcf46946f27d2ff6d5c874e2a,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a96001092824b96b65af3d72781bec908149312759e9e7a8a7bec6f31c697b27aeadc348ad513ed2fb6bedc6e69bda2470e4e6c31c11226c8bac1bae36f68bf3502e9762bf6b3769f4b2e6660329c877032c0c421487c0802215c0d00fbd27c64f1256aa3489ad2a805663408d08fb929e4a7fa7c2a052a6e4dd89522971244621906686413aab6badba83b1a4e6df026cd023518096359681f1ede00605380781834e6cb32c85e4a72077369a71eaf0061792c23200a8ea931dd585,
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5ca98001092824b96b65af3d727993b00fb2420524c49d6bc61e9e7a8a7bec6f31c697b36bc8d627aeadc348ad513ed2fb69b9a6f6845c2470e4e6c3489ac1bae36e71bda2fcd40ba5d8b376cd4a7d2cb99980ca721dc0cb03108521f0200885703401f24fbd002e9f193c495aa8d226b4aa01598d023423ee4a7929fe9f0a814a9b89522971244621906686413aab6cadba83b1b766df026cd460258d67a07c8211c827b7b85600605380784aa327d1c4ad5cb510eb79c544b2aff62a59382ac7184a85f2a5eade0dde0770c8616e186e9ad33929ddb322229977a044231123]
private theorem ok530_0 : checks us530 table530 9552 block530_0 = true := by decide +kernel

private theorem last530 : atId us530 table530 9554 = Fleet107.empty := by decide +kernel
private theorem sub530 : coversAll us530 ids530 = true := by decide +kernel
private theorem sample530 : ∀ j ∈ ids530, E107Copy91.Refuted j := by
  have h0 := start us530 table530
  have h1 : Certified us530 table530 9555 := extend h0 ok530_0
  exact E107SupportA639.lift us530 (finalize (k := 9554) h1 last530) ids530 sub530

private def us560 : List Nat := [2, 212, 395, 551, 683, 792, 1010, 1052, 1083, 1103, 1115]
private def ids560 : List Nat := [560]
private def table560 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block560_0 : List Nat := [
  0x129f4a7f2a14a872a24a8b2a34a8f2a44a932a54a972a62c68001092e3f72e1afb242052759e9e9ef8e6c48f27aeadc3544fb6893a297091c3939c11226aa6ef4b3f34c753376a7fa7d25b199803423f7487727de0cb03108521f020088566976a5dcf46946f27d2ff6d5c8f4e2a]
private theorem ok560_0 : checks us560 table560 9552 block560_0 = true := by decide +kernel

private theorem last560 : atId us560 table560 9552 = Fleet107.empty := by decide +kernel
private theorem sub560 : coversAll us560 ids560 = true := by decide +kernel
private theorem sample560 : ∀ j ∈ ids560, E107Copy91.Refuted j := by
  have h0 := start us560 table560
  have h1 : Certified us560 table560 9553 := extend h0 ok560_0
  exact E107SupportA639.lift us560 (finalize (k := 9552) h1 last560) ids560 sub560

private def us563 : List Nat := [212, 394, 551, 683, 792, 1010, 1052, 1083, 1103, 1115, 1120]
private def ids563 : List Nat := [563]
private def table563 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3df) else
  (0, 0)

private def block563_0 : List Nat := [
  0x4a7d29fca812a14a872a24a8b2a34a8f2a44a932a54a96976424011a8e705ad96bcc2b328708144f5275a3608da2370aebb1bcc7195c661f2b70bb3354411a1b9a3d50e4e4b59c10c932da1043437ec751714b47aa0c5b1ac844418eda4442472b5084d64859c548f7357212349f428bb9b300ac354804a94eafb017c27a0b303a20172120075e8229fe28ec20a694580ac1ca950050,
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a972a625d9090046a39c16b65af1c8ac2b3286781bb0108144f5275b6228d823688dc2baec6f31c4c7231cad6915c661f36928d62b70bb3354411a1b9a7218f54791845c39392d6704324c72dada0da9b9c700ea41d0dfb1d45c52d1f11a04aa5b1ac844418eda4442472b5384d6d4b9bc87271ce92a831ee5b4111aa542d5e27a0b3080584801d7945e8ec2fb6945b0301ca93b282280a002b20a67f8817205f018e12323d246d11e647b2e50b991cd714ab606819b69aeb79de539]
private theorem ok563_0 : checks us563 table563 9552 block563_0 = true := by decide +kernel

private theorem last563 : atId us563 table563 9553 = Fleet107.empty := by decide +kernel
private theorem sub563 : coversAll us563 ids563 = true := by decide +kernel
private theorem sample563 : ∀ j ∈ ids563, E107Copy91.Refuted j := by
  have h0 := start us563 table563
  have h1 : Certified us563 table563 9554 := extend h0 ok563_0
  exact E107SupportA639.lift us563 (finalize (k := 9553) h1 last563) ids563 sub563

private def us564 : List Nat := [3, 213, 395, 792, 1083, 1103, 1115]
private def ids564 : List Nat := [534, 564]
private def table564 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x379) else
  (0, 0)

private def block564_0 : List Nat := [
  0x129f4a852a1ca892a34a8f2a4294cb1a0006ec047287a42358c5836c6db3045c59c8ecce718f9eb9e2d5a446a1fe279833a7a6075b7b,
  0x4a7d2a14a872a24a8b2a34a8f2a4294cb1a00072759e90d5136c6db51c103b3446cc7516c72a816d0c7b9c54d5cc9f4b54b9b244421fc279833a7a6089b7b]
private theorem ok564_0 : checks us564 table564 9552 block564_0 = true := by decide +kernel

private theorem last564 : atId us564 table564 9553 = Fleet107.empty := by decide +kernel
private theorem sub564 : coversAll us564 ids564 = true := by decide +kernel
private theorem sample564 : ∀ j ∈ ids564, E107Copy91.Refuted j := by
  have h0 := start us564 table564
  have h1 : Certified us564 table564 9554 := extend h0 ok564_0
  exact E107SupportA639.lift us564 (finalize (k := 9553) h1 last564) ids564 sub564

private def us576 : List Nat := [2, 212, 683, 793, 1011, 1053, 1103, 1115, 1120]
private def ids576 : List Nat := [576]
private def table576 : Chunks := fun j =>
  if j = 0 then (0x2000, 0xaed) else
  (0, 0)

private def block576_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a480044c59a466dac0f7185c20524c1e927a79ea2cf433d4a9dab70d228a5cbd333cf232932a66d1a02bc9bf766edc97515d28846ed34f727d899715735723fc2f24b28aca6d00b41666f19c06fd2e4e4931a4ed00344c6761c30762ae98d98929c2a02ae30568c07160af287019c7cb999a24494b4b869493da0a,
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a500044c59a466dac0f71859e650814930d88b67c7a49e9e7a8af20cf433d4a9db036daf2b70d228a5cbd333cf23294971bc932a66d1470680af26f1abf7682b9bb6bff497515d457691c28846ed4980d3dc9f72838ad8265c55cd3e35727af0ff0bc91da4003aca2b2984d8d0081a666f1bf4b93924c693b400d1319d870c2e984a70a80ab6aae2a64c15a2d381c6301c6952a83598d679c6eebfa13f1cdc75ac501502b2f8ffc4cdaf686c8b4b8d2f3414b399a52404925273a134eb999afcbe41b00d37b4ead3234f06c99b6070e209ac0]
private theorem ok576_0 : checks us576 table576 9552 block576_0 = true := by decide +kernel

private theorem last576 : atId us576 table576 9553 = Fleet107.empty := by decide +kernel
private theorem sub576 : coversAll us576 ids576 = true := by decide +kernel
private theorem sample576 : ∀ j ∈ ids576, E107Copy91.Refuted j := by
  have h0 := start us576 table576
  have h1 : Certified us576 table576 9554 := extend h0 ok576_0
  exact E107SupportA639.lift us576 (finalize (k := 9553) h1 last576) ids576 sub576

private def us578 : List Nat := [2, 394, 550, 683, 793, 1011, 1053, 1103, 1115, 1120]
private def ids578 : List Nat := [578]
private def table578 : Chunks := fun j =>
  if j = 0 then (0x6004002000, 0xfe000768000aed) else
  (0, 0)

private def block578_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca9424b13166919b6b170c3c7185c4f524c27ba9f12f20cf433d4bcd3036bb3348a7af092a4ecac9ccf3c8ca4c7949600399b4680af26f1a946aa21a7e06edc97515d247026509386ed34f727d84d83f78ee63bdc2e2d5cac6a2d08fbaa61a98b160b402d05af2866f19c06fd32ba6231a4ed00344c6761c30762b6627019c7ccb49a2462534b8694965a0a,
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5892c7e493104c59a466dac5c272343c71859e6513d4930d9f27ba9f12f20cf433d4bcd2fa2d69ada8c0db6bcbb3348a7af092a4ecac9ccf3c8ca4c7936644e14971bc800e66d1470680af26e42bc6a51aa886a2a27e06ed9b68bff497515d2470265099e24e1bb526034f727d84d83f78fd818c0ee63bdc2e2d3e3572b1a9fea0168b423ee9da401b29871a535301a834026e4a5e466f2a9a9569bf4cae988c693b400d1319d870c2b4ccc198f92a83598d679c6eebfa992a68aada37c8cbc7d01eee00d001814e0c9c4eeb05a38385d29be27009873e3a1ac0092464a072baba36296,
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a54a9624b13166919b6b170c0f70f1c61679944f4d9f27ba9f12f20cf433d4bcd2a76c0db6bcbb31ebc24a93b26adac9ccf3c8ca4c78d2c525c6f2003b43a66d1470bc9bc6a51aa8867c227e06edaffd15d2470265002224e1bb526049f61360fde3b98ef70b8b4f8d5cac6a2d08fba76929871a54468d0099bc6fd32ba6231a4ed00344c6761c30ad34aa22d38ef2b30262cf483e3a97726261f985801fe8d764cd9a17b4,
  0x129fca812a14a872a24a8b2a34a8f2a44a932a54a9624b1f924c59a47170c3c7185bec8d88a7ba9f12f20cf433d4bcd30369eb9ebc24a93b2b2733cf232931e525800e66d2f26f1aa8869f81bb715d457691c099424e1bb527dca0e1360fde18c0ee70b8b572b1a805a2d0a986a62b40266f1bf4cae988c693b400d1319d870c4aa0d66359e71bbaff2a88b4e3bccaa4024871c81cc4511412cbc6c8b4b8d2f3414a729a522d8189473a0f02cb49afcb3b1b00d37b4ead3234f06c99b6070e1b5ac0]
private theorem ok578_0 : checks us578 table578 9552 block578_0 = true := by decide +kernel

private theorem last578 : atId us578 table578 9555 = Fleet107.empty := by decide +kernel
private theorem sub578 : coversAll us578 ids578 = true := by decide +kernel
private theorem sample578 : ∀ j ∈ ids578, E107Copy91.Refuted j := by
  have h0 := start us578 table578
  have h1 : Certified us578 table578 9556 := extend h0 ok578_0
  exact E107SupportA639.lift us578 (finalize (k := 9555) h1 last578) ids578 sub578

private def us594 : List Nat := [3, 213, 395, 792, 1011, 1053, 1103, 1115, 1120]
private def ids594 : List Nat := [594]
private def table594 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0x3770003e3) else
  (0, 0)

private def block594_0 : List Nat := [
  0x129f4a812a14a872a24a8d2a3a94cb1a00066919e90cf536c6db548ca3b344bcb5ab9cc446a1fe279833a7a6065b7b,
  0x129f4a852a1ca892a2ca8d2a3a94cb1a00065ad9c8c7a431bcd69b6c6db39b803b34430b51b9ac44421fc279833a7a606db7b,
  0x4a7d2a04a832a14a872a24a8b2a34a8f2a44a932a52c680018fdc5ad9a466da9c8ce98c6167993b00d9f1e90db831bacf535a68b5b036daf2358db1b6cedb51e952328406525c6f23b3443114803f051c2e1cb722efedc8affc48f92fa7a84980296b4f8a9f1da4693b400d134aa127db572d4c1b929c1aa9a298caa25b199d8c741c30ca0330661fa8c826a907062d1264ba4aec23ee0390dd8b9bc7ab21fe2ad833aada033ead1a2063841f3e17419001b]
private theorem ok594_0 : checks us594 table594 9552 block594_0 = true := by decide +kernel

private theorem last594 : atId us594 table594 9554 = Fleet107.empty := by decide +kernel
private theorem sub594 : coversAll us594 ids594 = true := by decide +kernel
private theorem sample594 : ∀ j ∈ ids594, E107Copy91.Refuted j := by
  have h0 := start us594 table594
  have h1 : Certified us594 table594 9555 := extend h0 ok594_0
  exact E107SupportA639.lift us594 (finalize (k := 9554) h1 last594) ids594 sub594

private def us754 : List Nat := [2, 213, 395, 683, 793, 1011, 1053, 1082, 1102, 1120]
private def ids754 : List Nat := [754]
private def table754 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x234) else
  (0, 0)

private def block754_0 : List Nat := [
  0x12a04a832a1ca8b2a34a8f2a44a944c59a470f1c616cf52da8c0dc8ca44e2f26f1ac5709471c521cab568d439b76aa02db30bb4430b1b2e1c3f7923e3f80a5a419849a4eca3ec1ce0a52ac,
  0x4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5846611b13166919b6b03dc6167813542ce63622bc833d0cf52a76c0db690703bb1cbd348ca34b1496d15455c8da932a51c2f26f1aaf243b62ff515c251c91c19d8b22bb38714c974136236ed5a356cd3d8b36d43ad786dd8f3e73a2a812a8237eee2bb8eee4169b160c7371dfb18abca3092448a3b412089ee296923eb852d3c3ca1582c4c1d94d9b31a456d1a2cd3234de6aa9afc63a298a4f50c362b985227ba9a000c]
private theorem ok754_0 : checks us754 table754 9552 block754_0 = true := by decide +kernel

private theorem last754 : atId us754 table754 9553 = Fleet107.empty := by decide +kernel
private theorem sub754 : coversAll us754 ids754 = true := by decide +kernel
private theorem sample754 : ∀ j ∈ ids754, E107Copy91.Refuted j := by
  have h0 := start us754 table754
  have h1 : Certified us754 table754 9554 := extend h0 ok754_0
  exact E107SupportA639.lift us754 (finalize (k := 9553) h1 last754) ids754 sub754

private def us756 : List Nat := [2, 212, 683, 793, 1011, 1053, 1082, 1102, 1120]
private def ids756 : List Nat := [756]
private def table756 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block756_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca9400113166919b6b023c0f71859e04d50b6227a49e967a79ea2bc833d0cf52960a9db036da41c0e27c8a5cbd348ca525ae98d15455c4caaf26f1abf7682baf2515c457515da51c91c28846761c5325d4a0e2b60996d5a356cd3d9ebc3f80ff0d43929c003aca6b2a9b762a004d8d05b4264949ce8b6caadaab881a667019c4b999afc419a9930569c047001b00701b4de32581c6d634598d3ab598d321eead5e2f2ad3c359e0061c5a6879c6e148baf6a72bafe3108c5084da13e4cd934f1a54736bda2f906c99b6070e1fdac0]
private theorem ok756_0 : checks us756 table756 9552 block756_0 = true := by decide +kernel

private theorem last756 : atId us756 table756 9552 = Fleet107.empty := by decide +kernel
private theorem sub756 : coversAll us756 ids756 = true := by decide +kernel
private theorem sample756 : ∀ j ∈ ids756, E107Copy91.Refuted j := by
  have h0 := start us756 table756
  have h1 : Certified us756 table756 9553 := extend h0 ok756_0
  exact E107SupportA639.lift us756 (finalize (k := 9552) h1 last756) ids756 sub756

private def us757 : List Nat := [3, 213, 394, 550, 683, 793, 1011, 1053, 1082, 1102, 1120]
private def ids757 : List Nat := [757]
private def table757 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block757_0 : List Nat := [
  0x12a04a832a14a872a24a8b2a34a8f2a44a932a54a972a6000624b13104c59a466dac5c30f1c6167812ecad50b3987a327ba9f12f20cf52f34be8ada8c0db690703892a4ecc8ca4c7936644e1496cc1b4551572f26e42a51ea21a8a89f82f2515c20ac265099e24e19d84851c5325d0fde3f60260dc63568d5b34f67fa82567a7350ea9518f805d207a2919b7627c1ee0625296e006b2ca148258c6248c2414f98e8a540cbc6aac02eab6b4de7ab2a1cd32376eddcb77428d430d1414554480ac6eba79a2c765122ed9b1cd787]
private theorem ok757_0 : checks us757 table757 9552 block757_0 = true := by decide +kernel

private theorem last757 : atId us757 table757 9552 = Fleet107.empty := by decide +kernel
private theorem sub757 : coversAll us757 ids757 = true := by decide +kernel
private theorem sample757 : ∀ j ∈ ids757, E107Copy91.Refuted j := by
  have h0 := start us757 table757
  have h1 : Certified us757 table757 9553 := extend h0 ok757_0
  exact E107SupportA639.lift us757 (finalize (k := 9552) h1 last757) ids757 sub757

private def us758 : List Nat := [2, 394, 550, 683, 793, 1011, 1053, 1082, 1102, 1120]
private def ids758 : List Nat := [758]
private def table758 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block758_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5892c7e493104c59a466dac5c2f7943c71859e04d50b6229eea7c4bc833d0cf52fa29b8ada8c0db6907039ebc24a93b2b2748ca4d9888c44e1496cc1b455157000ebc9b90af1aa8a89f82f2515c457515da47026789386761c5325d4a0e1360fd818c0ee6d5a356cd3d9fea0168b42d4398f801b298a6dd86a0d05989473a26ecaa025e467032c6cb2b2d26bf0830325255a70132109631b00701b4de1fa0538d6316ead3ab598d3207e614fb578687b4f0d67a5dc32f1c5aa729c6ef482adaebd8b60ebf8092a648f0281b20722d3c4511410ef2b3b2cbc6d81b26d6022ce1c]
private theorem ok758_0 : checks us758 table758 9552 block758_0 = true := by decide +kernel

private theorem last758 : atId us758 table758 9552 = Fleet107.empty := by decide +kernel
private theorem sub758 : coversAll us758 ids758 = true := by decide +kernel
private theorem sample758 : ∀ j ∈ ids758, E107Copy91.Refuted j := by
  have h0 := start us758 table758
  have h1 : Certified us758 table758 9553 := extend h0 ok758_0
  exact E107SupportA639.lift us758 (finalize (k := 9552) h1 last758) ids758 sub758

private def us759 : List Nat := [213, 395, 551, 793, 1011, 1053, 1102]
private def ids759 : List Nat := [189, 759]
private def table759 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block759_0 : List Nat := [
  0x129f4a812a0ca852a1ca892a2ca8d2a3ca90b1a046c691bde48d9b3d49b8bb10ec4c8ca22346791b4886ec2bbb4257223723d4adb26ddb50ed5a1c52bfe3d2e51c25dc3b307e68da8a5d8d]
private theorem ok759_0 : checks us759 table759 9552 block759_0 = true := by decide +kernel

private theorem last759 : atId us759 table759 9552 = Fleet107.empty := by decide +kernel
private theorem sub759 : coversAll us759 ids759 = true := by decide +kernel
private theorem sample759 : ∀ j ∈ ids759, E107Copy91.Refuted j := by
  have h0 := start us759 table759
  have h1 : Certified us759 table759 9553 := extend h0 ok759_0
  exact E107SupportA639.lift us759 (finalize (k := 9552) h1 last759) ids759 sub759

private def us762 : List Nat := [3, 213, 682, 793, 1011, 1053, 1082, 1102, 1120]
private def ids762 : List Nat := [762, 765]
private def table762 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3df) else
  (0, 0)

private def block762_0 : List Nat := [
  0x4a7d2a04a852a1ca8b2a34a8ea530006691c788cf5322323296fea21b9c90be21feb1b039a3f7b6f82651e987a509e6dba911b1258796b1,
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca912a4ca940019a466daba630f1c6171e21e04bb2b542d889e8ccf433d48b5ada8c0db222da41c0eb2748ca10194965bfb4550b8b90a0fc1318a21a14edc89ea12a81214714c974dc63568d5b34f67a7350ea950a466dd9ce89bb2a80c100a5a4ec123e41a2e1d10cb6e87a509940a20fde3fc8294b1a932886299d8bd59f3e6bf341600db4de67005c8d321c0437cb58cab6aae2d5e2a1d0561c5a28d01927ab3af6480a06cddcb7750c345051552c6eba79a2c765122ed9b1d1787]
private theorem ok762_0 : checks us762 table762 9552 block762_0 = true := by decide +kernel

private theorem last762 : atId us762 table762 9553 = Fleet107.empty := by decide +kernel
private theorem sub762 : coversAll us762 ids762 = true := by decide +kernel
private theorem sample762 : ∀ j ∈ ids762, E107Copy91.Refuted j := by
  have h0 := start us762 table762
  have h1 : Certified us762 table762 9554 := extend h0 ok762_0
  exact E107SupportA639.lift us762 (finalize (k := 9553) h1 last762) ids762 sub762

private def us770 : List Nat := [2, 212, 395, 551, 683, 1011, 1053, 1082, 1102, 1115, 1120]
private def ids770 : List Nat := [770]
private def table770 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x421) else
  (0, 0)

private def block770_0 : List Nat := [
  0x129f4a812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5ca98001092e6919b6b03daecadaa1ea69efb3d4a9d92d4fb53edb232c8ce34b0aa11f6c89a7890d007c22b30ca23376cd4bef4008aaa461fa7c64ea93b083b30406ddb50ed5a1c52e723d2e87fa5dc1598d02fb929e49f0a814254826c096207c8211edee1580180400870997a55a14e0ca6634ade43da1ca2d3e35bb260b5fa6179d384e3960ac0196d8ac,
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a6000424b9a4703daf18daa1ea29efb3d4a9dbed4fb5bedafb748cb2338d2d1f6c87b226c8ba7890d007c23288cd49f24fbd002261f802e9f1a1904ea93b083b3040c121b766df350ed463568d679c52720b9c8f4ba1fe97705663408d08fb929e4a7fa7c2a05282e254895e09b025881f20847b7b856006010021c265e95685380784aa0b888f7a58b310cbfb9382610984a85f333acd081dc60f9e10da73386ec1186327e35104b28a96ac72a5eade0c86377986e16e33929af337cfa297a00451f1131]
private theorem ok770_0 : checks us770 table770 9552 block770_0 = true := by decide +kernel

private theorem last770 : atId us770 table770 9553 = Fleet107.empty := by decide +kernel
private theorem sub770 : coversAll us770 ids770 = true := by decide +kernel
private theorem sample770 : ∀ j ∈ ids770, E107Copy91.Refuted j := by
  have h0 := start us770 table770
  have h1 : Certified us770 table770 9554 := extend h0 ok770_0
  exact E107SupportA639.lift us770 (finalize (k := 9553) h1 last770) ids770 sub770

private def us774 : List Nat := [3, 213, 395, 1011, 1053, 1102]
private def ids774 : List Nat := [183, 195, 204, 753, 765, 774]
private def table774 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block774_0 : List Nat := [
  0x129f4a812a0ca852a1ca892a2ca8d2a3a94cb1a0006691ba627a433d48b5b6c6db3b6d123284063b3443112503f0b87372248f9ea0296aa806ddb50ed5a1c52b58b9c8446a1fe279833a7a60adb7b]
private theorem ok774_0 : checks us774 table774 9552 block774_0 = true := by decide +kernel

private theorem last774 : atId us774 table774 9552 = Fleet107.empty := by decide +kernel
private theorem sub774 : coversAll us774 ids774 = true := by decide +kernel
private theorem sample774 : ∀ j ∈ ids774, E107Copy91.Refuted j := by
  have h0 := start us774 table774
  have h1 : Certified us774 table774 9553 := extend h0 ok774_0
  exact E107SupportA639.lift us774 (finalize (k := 9552) h1 last774) ids774 sub774

private def us813 : List Nat := [3, 213, 395, 683, 793, 1053, 1083, 1103, 1114, 1120]
private def ids813 : List Nat := [813]
private def table813 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x3cf) else
  (0, 0)

private def block813_0 : List Nat := [
  0x4a852a1ca892a3ca912a4ca96001baf52691e908d3351cdb236d2db5044e6ee44e51483750a81ad24bb31ea83c712d62a7ab42760b658da21dfcb993aa047b229428b035e7a70a1b87,
  0x4a7d29fca812a14a872a24a8b2a34a8f2a44a932a54a96e45000611b1310ebd46df23fc9a4d3936227a31e908d8a34cc45343ed471b587548002db2b6d2db5044e58b1ab66ee00570d444e51483750e4f0f7b175297eb492c7cbb31ea8b8491064b5ad3eb7036fa2a79e98ad089fa7609134d96368877f2e64ea8117a49519bf285c928d74348a73e1b0cc8cb3aaa6699a828091bcbe99ff44d9806ca2a4aa067049ced04b544d2e9c106a82a2497d86a045017086970fe68548310db79e94265099ea25103e4d3979ebe3336f1c832c6cc4a1145ff982a02f1034f3d2d228f5848e2890a34a7c12086e6aeae6a11e5ad2436b2787231b51]
private theorem ok813_0 : checks us813 table813 9552 block813_0 = true := by decide +kernel

private theorem last813 : atId us813 table813 9553 = Fleet107.empty := by decide +kernel
private theorem sub813 : coversAll us813 ids813 = true := by decide +kernel
private theorem sample813 : ∀ j ∈ ids813, E107Copy91.Refuted j := by
  have h0 := start us813 table813
  have h1 : Certified us813 table813 9554 := extend h0 ok813_0
  exact E107SupportA639.lift us813 (finalize (k := 9553) h1 last813) ids813 sub813

private def us839 : List Nat := [792, 1053, 1083, 1103]
private def ids839 : List Nat := [259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839]
private def table839 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block839_0 : List Nat := [
  0x129fca852a1ca892a296bd26931c4d47024ddc]
private theorem ok839_0 : checks us839 table839 9552 block839_0 = true := by decide +kernel

private theorem last839 : atId us839 table839 9552 = Fleet107.empty := by decide +kernel
private theorem sub839 : coversAll us839 ids839 = true := by decide +kernel
private theorem sample839 : ∀ j ∈ ids839, E107Copy91.Refuted j := by
  have h0 := start us839 table839
  have h1 : Certified us839 table839 9553 := extend h0 ok839_0
  exact E107SupportA639.lift us839 (finalize (k := 9552) h1 last839) ids839 sub839

private def us843 : List Nat := [3, 213, 395, 683, 793, 1011, 1083, 1103, 1114, 1120]
private def ids843 : List Nat := [843]
private def table843 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x23d) else
  (0, 0)

private def block843_0 : List Nat := [
  0x12a04a852a1ca892a34a8f2a44a932a54a960019a471b7b622d9f1e90c451d5277b36c8db336d2db542d90ef43151482da844e0fda3f78fd8b1aac70dbec8db24a1e98cf7340827c1da4693a95ca5aaeaeeb6aa7c27b9aa0296b4ba48fb460b8519e4b4f12088ab0f280d9157adc3aa247a710451a,
  0x12a04a852a1ca8b2a34a8f2a44a932a54a960019310e17c5c2ebd3622bcd234c754931ea21caa02650fe47a50470b21b6dedb8801a6a803100c61ee6d2ea14ed183908e4399e524a39b0d22a1786c3103ca66ad4431084348560cdc9d]
private theorem ok843_0 : checks us843 table843 9552 block843_0 = true := by decide +kernel

private theorem last843 : atId us843 table843 9553 = Fleet107.empty := by decide +kernel
private theorem sub843 : coversAll us843 ids843 = true := by decide +kernel
private theorem sample843 : ∀ j ∈ ids843, E107Copy91.Refuted j := by
  have h0 := start us843 table843
  have h1 : Certified us843 table843 9554 := extend h0 ok843_0
  exact E107SupportA639.lift us843 (finalize (k := 9553) h1 last843) ids843 sub843

private def us902 : List Nat := [551, 683, 793, 1011, 1053]
private def ids902 : List Nat := [0, 1, 2, 180, 181, 182, 330, 331, 332, 570, 571, 572, 750, 751, 752, 900, 901, 902]
private def table902 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block902_0 : List Nat := [
  0x12a04a852a1ca892a2ca8c39c1a46aeab3d508d82e465]
private theorem ok902_0 : checks us902 table902 9552 block902_0 = true := by decide +kernel

private theorem last902 : atId us902 table902 9552 = Fleet107.empty := by decide +kernel
private theorem sub902 : coversAll us902 ids902 = true := by decide +kernel
private theorem sample902 : ∀ j ∈ ids902, E107Copy91.Refuted j := by
  have h0 := start us902 table902
  have h1 : Certified us902 table902 9553 := extend h0 ok902_0
  exact E107SupportA639.lift us902 (finalize (k := 9552) h1 last902) ids902 sub902

private def us903 : List Nat := [3, 213, 395, 683, 793, 1011, 1053]
private def ids903 : List Nat := [3, 183, 333, 573, 753, 903]
private def table903 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block903_0 : List Nat := [
  0x4a812a14a872a24a8b2a34a8f2a40006691c5c27a433d4bcd36cf232931f0bb2c6ce42a8863f7a14e26503107a5069b6f]
private theorem ok903_0 : checks us903 table903 9552 block903_0 = true := by decide +kernel

private theorem last903 : atId us903 table903 9552 = Fleet107.empty := by decide +kernel
private theorem sub903 : coversAll us903 ids903 = true := by decide +kernel
private theorem sample903 : ∀ j ∈ ids903, E107Copy91.Refuted j := by
  have h0 := start us903 table903
  have h1 : Certified us903 table903 9553 := extend h0 ok903_0
  exact E107SupportA639.lift us903 (finalize (k := 9552) h1 last903) ids903 sub903

private def us904 : List Nat := [213, 395, 683, 793, 1011, 1053, 1114, 1120]
private def ids904 : List Nat := [903, 904]
private def table904 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x863) else
  (0, 0)

private def block904_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4846c4c413166919b6b170c616d88b67cbc833d0cf52f34c0d9d52ec733cf232931e525a36a66d14705b4af26a218ed86edaff4c7b4572b219bb4ece3bd32601aa1157236ed3e34babc91da4d1819e51aaafe44de0f2840f158a8e5314011dc75a2653b8e3f7a37eb1b11e176,
  0x12a04a832a14a892a2ca8d2a3ca912a493104c59a47170c0f7185b67ccf52fa2a9db03677b48ca4d98d2cbc9bc6b15ca51d274872ad421b72a9f2daf2a82d3cb85123e296849a27ba3ec120a5588ed07383f613b24090c4833]
private theorem ok904_0 : checks us904 table904 9552 block904_0 = true := by decide +kernel

private theorem last904 : atId us904 table904 9553 = Fleet107.empty := by decide +kernel
private theorem sub904 : coversAll us904 ids904 = true := by decide +kernel
private theorem sample904 : ∀ j ∈ ids904, E107Copy91.Refuted j := by
  have h0 := start us904 table904
  have h1 : Certified us904 table904 9554 := extend h0 ok904_0
  exact E107SupportA639.lift us904 (finalize (k := 9553) h1 last904) ids904 sub904

private def us905 : List Nat := [3, 395, 683, 793, 1011, 1053, 1114, 1120]
private def ids905 : List Nat := [903, 905]
private def table905 : Chunks := fun j =>
  if j = 0 then (0x4002000, 0xdf0002d5) else
  (0, 0)

private def block905_0 : List Nat := [
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca912a493166919b6b185b622d9f2f20cf433d4c0d9d5277b33cf232949666d2f26fdd94566edc5729f7a4926ed4981274893b15734f8d420ed8bc91da46dcac86eb6c1969ba1aa0d2eb46067922aca8b83642e1958a0d504e2c502268004475a7cfb83200d9ed4172415a37c921571,
  0x12a04a832a14a892a2ca8d2a3ca912a493104c59a47170c0f7185b67ccf52fa2a9db03677b48ca4d98d2cbc9b90b15ca14f2748310d421b72a9f003615a9f3e009218a7c1831c30793b23170ac64a,
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a924c59a46f7940f70f1c616ce6367cbc833d0cf526e2b6a30366661deca6048ca22311385259470bc9b90afdda0ae91caff515cc57482b28849f7b7d72748ad824eb5080979b729ba2daf2a84aa21720df2ab6aa1c2e11ec400404ca135a44e06a0b444ec81603b90830419988cb2887e83f832c26be34021f98996d3599bc977016ad3c1bfef479fd86d9358401310f2d67aef671bacf0ebf8f047e08b6708b1994ef]
private theorem ok905_0 : checks us905 table905 9552 block905_0 = true := by decide +kernel

private theorem last905 : atId us905 table905 9554 = Fleet107.empty := by decide +kernel
private theorem sub905 : coversAll us905 ids905 = true := by decide +kernel
private theorem sample905 : ∀ j ∈ ids905, E107Copy91.Refuted j := by
  have h0 := start us905 table905
  have h1 : Certified us905 table905 9555 := extend h0 ok905_0
  exact E107SupportA639.lift us905 (finalize (k := 9554) h1 last905) ids905 sub905

private def us906 : List Nat := [2, 212, 550, 683, 793, 1011, 1053, 1114, 1120]
private def ids906 : List Nat := [906]
private def table906 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block906_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca940011f924c59a466dac08f03dc616bc63622d9f1e8a7a49e967a79eaebc833d0cf52960a9db0364c21d5277b000027c8a5cbd333cf2328d2c5258ac8016932a66d2f26f1abf767c22b8c6edc57315d251c91c2884008a9d4a979bb526049d21ca8630265c55cd3e35083b60fe03fc2f247691b72b21aca24932dae6a83402b959066d2e99bc6be0c964ecb4606ffb4d67baa08a6793584d3c00180281c42d679b64148b59071b8c551663afe4d52f2abe70d231d6856684fa5dc0321dde91]
private theorem ok906_0 : checks us906 table906 9552 block906_0 = true := by decide +kernel

private theorem last906 : atId us906 table906 9552 = Fleet107.empty := by decide +kernel
private theorem sub906 : coversAll us906 ids906 = true := by decide +kernel
private theorem sample906 : ∀ j ∈ ids906, E107Copy91.Refuted j := by
  have h0 := start us906 table906
  have h1 : Certified us906 table906 9553 := extend h0 ok906_0
  exact E107SupportA639.lift us906 (finalize (k := 9552) h1 last906) ids906 sub906

private def us907 : List Nat := [3, 213, 394, 550, 683, 793, 1011, 1053, 1114, 1120]
private def ids907 : List Nat := [907]
private def table907 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block907_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5800624b13104c59a466dac5c303dc3c7185b622d9f1e8c9eea7c4cf433d4bcd2fa2a9dada8c0d9d5277b092a4ecb3cf232931e4d98d2c44e19b45b4af26e42a886a2a1bb6c7b4572265099e6ed16cf26049d23f790043f642e2d3e3508b1a90427fa9da46dcb71805d26e8a9f1e9c27c0c94a5a8c263171aa03090c1ed2ea9507c1b46100b80246791eac15ab772172452c37caeaeab69208a8719451a]
private theorem ok907_0 : checks us907 table907 9552 block907_0 = true := by decide +kernel

private theorem last907 : atId us907 table907 9552 = Fleet107.empty := by decide +kernel
private theorem sub907 : coversAll us907 ids907 = true := by decide +kernel
private theorem sample907 : ∀ j ∈ ids907, E107Copy91.Refuted j := by
  have h0 := start us907 table907
  have h1 : Certified us907 table907 9553 := extend h0 ok907_0
  exact E107SupportA639.lift us907 (finalize (k := 9552) h1 last907) ids907 sub907

private def us908 : List Nat := [2, 394, 550, 683, 793, 1011, 1053, 1114, 1120]
private def ids908 : List Nat := [908]
private def table908 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block908_0 : List Nat := [
  0x4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a5092c7e49316691bde503dc3c7185b398d9f27ba9f12f20cf433d49b8aa76c0d999877b1ebc4ecac9d232888c34b1496003af26f1aa7e115cc574947247024e49d213606303b9b5080168b426dca98662326e8a9f3402cb0883032519bc6be07e83099bfed3587e6148b584d3c25dc006359e6d93d207be9c6e0248cfaebfa072ae3452ca752cfa2d9168783]
private theorem ok908_0 : checks us908 table908 9552 block908_0 = true := by decide +kernel

private theorem last908 : atId us908 table908 9552 = Fleet107.empty := by decide +kernel
private theorem sub908 : coversAll us908 ids908 = true := by decide +kernel
private theorem sample908 : ∀ j ∈ ids908, E107Copy91.Refuted j := by
  have h0 := start us908 table908
  have h1 : Certified us908 table908 9553 := extend h0 ok908_0
  exact E107SupportA639.lift us908 (finalize (k := 9552) h1 last908) ids908 sub908

private def us909 : List Nat := [213, 395, 551, 793, 1011, 1053, 1114, 1120]
private def ids909 : List Nat := [909]
private def table909 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block909_0 : List Nat := [
  0x4a7d2a04a832a14a872a24a8b2a34a8f2a44a9211b1a46f79367cdaa2366cf526e277b3b11232c8ce22346785b49e2421bb0af211bb4257231f48dcc9d23d4b508b6b898db9]
private theorem ok909_0 : checks us909 table909 9552 block909_0 = true := by decide +kernel

private theorem last909 : atId us909 table909 9552 = Fleet107.empty := by decide +kernel
private theorem sub909 : coversAll us909 ids909 = true := by decide +kernel
private theorem sample909 : ∀ j ∈ ids909, E107Copy91.Refuted j := by
  have h0 := start us909 table909
  have h1 : Certified us909 table909 9553 := extend h0 ok909_0
  exact E107SupportA639.lift us909 (finalize (k := 9552) h1 last909) ids909 sub909

private def us910 : List Nat := [3, 395, 551, 682, 793, 1011, 1053, 1114, 1120]
private def ids910 : List Nat := [910]
private def table910 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x2e1) else
  (0, 0)

private def block910_0 : List Nat := [
  0x129f4a7f2a04a832a14a872a24a8b2a34a8f2a44a932a52c6824a092e6919b6b03dc6171e23622d9f36a8249b3d0cf52a76c0db2227549ab6cf3c8cb23394965bfb43a66d16d278924724c73fa26edb1ed211af3e6ed3eeac7d1aa100927c326034bad3e34607690bae57230a6c2baf5ebf546784cd13769f4b7a6fce9ebf2288010cc704d613b177860b24bc679161ca53b18c2cc31363b3150024e9653f4,
  0x129fca812a0ca872a24a8d2a3ca912a4ca9424a1a466da9c8d03dc3c7185c788c6c367cdaa33d0cf535a6a9dada8c0db2225aa9dec79133cf232c8cf029913852596fe66d16d2e42bc6afdd9e246da31ec853a51ca2148465b38996c7d0fe126049d2d3e3508d499da46dc9b8d065a6e8b6b9066325caa03d495d62548ed4253b0dcc3a2814a07093a297210ea5615f69f786e630ab12651781d41488c243132126bf101e014da9506ffa18a9564040d61202483a24acd67807e09b864071b827009d005b07c095e25a9faea6fa834a160fcd2541636bbd9666b96b41c4949fcd29]
private theorem ok910_0 : checks us910 table910 9552 block910_0 = true := by decide +kernel

private theorem last910 : atId us910 table910 9553 = Fleet107.empty := by decide +kernel
private theorem sub910 : coversAll us910 ids910 = true := by decide +kernel
private theorem sample910 : ∀ j ∈ ids910, E107Copy91.Refuted j := by
  have h0 := start us910 table910
  have h1 : Certified us910 table910 9554 := extend h0 ok910_0
  exact E107SupportA639.lift us910 (finalize (k := 9553) h1 last910) ids910 sub910

private def us911 : List Nat := [2, 212, 395, 551, 682, 793, 1011, 1053, 1114, 1120]
private def ids911 : List Nat := [911]
private def table911 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block911_0 : List Nat := [
  0x129fca812a0ca852a1ca892a2ca8d2a3ca912a4ca952a5800424a092e6919b6b023ba6303dc788bc63622d9f36a87a59e9e7abb3d0cf529608b5aa76c8893087549dec27c8a5ccf3c8cb233840634b16fe2b219b45b4bc6afdd9e247c2131cae31bb6c7b251ca214846008af3ea979bb4fba8996c7d1aa0e6b3d149f08fe126049d2d2eb4f8d4234607691b7249322dcb6bae560ba10660ad8c967ba80181488c2aa5628142548f520dc95c809ab0a6c2b8258bf546784dda098e3648a2cc7182c67921fc97682b41599106348ad2c5ba9bfec8535847209edacf]
private theorem ok911_0 : checks us911 table911 9552 block911_0 = true := by decide +kernel

private theorem last911 : atId us911 table911 9552 = Fleet107.empty := by decide +kernel
private theorem sub911 : coversAll us911 ids911 = true := by decide +kernel
private theorem sample911 : ∀ j ∈ ids911, E107Copy91.Refuted j := by
  have h0 := start us911 table911
  have h1 : Certified us911 table911 9553 := extend h0 ok911_0
  exact E107SupportA639.lift us911 (finalize (k := 9552) h1 last911) ids911 sub911

private def us912 : List Nat := [3, 213, 682, 793, 1011, 1053, 1114, 1120]
private def ids912 : List Nat := [912, 915]
private def table912 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block912_0 : List Nat := [
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca912a480066919b6ae98c3c7185c788d88b67cdaa33d0cf522d6b6a3036c889d5277b33cf232c8ce10194965bf99b45b4b90a78903f04c6131ca219bb6853c846dc8af3e6ed31f47a81aa10b8c981274b4bad3e3508d181da46dca6e8a9f303c29693b048f9068b87443310db6e8dc61e947a709940a20fde0a52c6a86299e47cf80361720df2ab6aae2a87415828d1eac4823772bab982296]
private theorem ok912_0 : checks us912 table912 9552 block912_0 = true := by decide +kernel

private theorem last912 : atId us912 table912 9552 = Fleet107.empty := by decide +kernel
private theorem sub912 : coversAll us912 ids912 = true := by decide +kernel
private theorem sample912 : ∀ j ∈ ids912, E107Copy91.Refuted j := by
  have h0 := start us912 table912
  have h1 : Certified us912 table912 9553 := extend h0 ok912_0
  exact E107SupportA639.lift us912 (finalize (k := 9552) h1 last912) ids912 sub912

private def us918 : List Nat := [550, 682, 1011, 1053]
private def ids918 : List Nat := [15, 16, 17, 18, 195, 196, 197, 198, 345, 346, 347, 348, 585, 586, 587, 588, 765, 766, 767, 768, 915, 916, 917, 918]
private def table918 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block918_0 : List Nat := [
  0x12a04a852a1ca892a28e6f1e22bacc88824b7f]
private theorem ok918_0 : checks us918 table918 9552 block918_0 = true := by decide +kernel

private theorem last918 : atId us918 table918 9552 = Fleet107.empty := by decide +kernel
private theorem sub918 : coversAll us918 ids918 = true := by decide +kernel
private theorem sample918 : ∀ j ∈ ids918, E107Copy91.Refuted j := by
  have h0 := start us918 table918
  have h1 : Certified us918 table918 9553 := extend h0 ok918_0
  exact E107SupportA639.lift us918 (finalize (k := 9552) h1 last918) ids918 sub918

private def us920 : List Nat := [395, 551, 683, 1011, 1053, 1114, 1120]
private def ids920 : List Nat := [919, 920]
private def table920 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block920_0 : List Nat := [
  0x4a7d29fca812a0ca852a1ca892a2ca8d2a3ca9024b9a466dac0f6d9f36a89efb3d4a9d9dec7913ed4fb6c8cb2338d2d25dc7db2269e2434034f6ca233530763ef4b87987e9f193b0c0f1b72d4249d2612aa443460d08fb929fe9f0a82e4e0895ebfb8f7ac430e8b16]
private theorem ok920_0 : checks us920 table920 9552 block920_0 = true := by decide +kernel

private theorem last920 : atId us920 table920 9552 = Fleet107.empty := by decide +kernel
private theorem sub920 : coversAll us920 ids920 = true := by decide +kernel
private theorem sample920 : ∀ j ∈ ids920, E107Copy91.Refuted j := by
  have h0 := start us920 table920
  have h1 : Certified us920 table920 9553 := extend h0 ok920_0
  exact E107SupportA639.lift us920 (finalize (k := 9552) h1 last920) ids920 sub920

private def us924 : List Nat := [3, 213, 395, 1011, 1053, 1114, 1120]
private def ids924 : List Nat := [903, 915, 924]
private def table924 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block924_0 : List Nat := [
  0x4a7d2a04a832a14a872a24a8b2a34a8f2a42c680019a46e98b67cdaa1e90cf522d677b36c6db3c8cb23384063b3443078903f051c2e1d1bcb722bff123e7a849d2296b508a9f0a0db9]
private theorem ok924_0 : checks us924 table924 9552 block924_0 = true := by decide +kernel

private theorem last924 : atId us924 table924 9552 = Fleet107.empty := by decide +kernel
private theorem sub924 : coversAll us924 ids924 = true := by decide +kernel
private theorem sample924 : ∀ j ∈ ids924, E107Copy91.Refuted j := by
  have h0 := start us924 table924
  have h1 : Certified us924 table924 9553 := extend h0 ok924_0
  exact E107SupportA639.lift us924 (finalize (k := 9552) h1 last924) ids924 sub924

private def us963 : List Nat := [3, 213, 395, 683, 793, 1011, 1082, 1114, 1120]
private def ids963 : List Nat := [903, 963]
private def table963 : Chunks := fun j =>
  if j = 0 then (0x2000, 0x18d) else
  (0, 0)

private def block963_0 : List Nat := [
  0x12a04a852a1ca892a2ca8d2a3ca912a4ca94001846611b1310e17b9fcba0343cd9f1e8c7a400108d8a08477b0002db300563e780a2e049ed103b2a7634b1e9411c36dedb8801a0c403187b9a14e309b908e4399cd24a39acd022178693903ca9f2d3c3252e14864923e0c78a5a1ce049a9561051f6,
  0x12a04a832a14a872a24a8b2a34a8f2a44a932a500061199310691c5c2ba03622d9f1e900042f34be89d5277b36c8db336d2db5131e4d98f9f0b643bd0c54520a21a8a8e04ada87b4113903b2a7634b4aa0265099e3f78fd8b1aac70dbec8db24a1e98cf7340827b89f07691a4ea5aaeaeeb6a6e8a9f1aa0296b4ba48fb460b8519e4b4f12088ab0f280d9370ee409e9c8538a340a22a1cab68df2172003615a9f3e009218a7c18294307906831718c64a]
private theorem ok963_0 : checks us963 table963 9552 block963_0 = true := by decide +kernel

private theorem last963 : atId us963 table963 9553 = Fleet107.empty := by decide +kernel
private theorem sub963 : coversAll us963 ids963 = true := by decide +kernel
private theorem sample963 : ∀ j ∈ ids963, E107Copy91.Refuted j := by
  have h0 := start us963 table963
  have h1 : Certified us963 table963 9554 := extend h0 ok963_0
  exact E107SupportA639.lift us963 (finalize (k := 9553) h1 last963) ids963 sub963

private def us975 : List Nat := [3, 213, 395, 550, 682, 1011, 1114, 1120]
private def ids975 : List Nat := [855, 915, 975]
private def table975 : Chunks := fun j =>
  if j = 0 then (0x0, 0x0) else
  (0, 0)

private def block975_0 : List Nat := [
  0x4a812a14a872a24a8b2a34a8f2a44a920018e6ee7f3622d9f1e90aeb220a7549decdb336d40e816ff1ea43bd14836f8c88b226b6a1e991e326e8a9f113876909f0babbadaa57296a27b9722296b26248fc870b8510d28752c1e3a7832a0c3b6de8519e947c109c200928fe15aaada1721006f9]
private theorem ok975_0 : checks us975 table975 9552 block975_0 = true := by decide +kernel

private theorem last975 : atId us975 table975 9552 = Fleet107.empty := by decide +kernel
private theorem sub975 : coversAll us975 ids975 = true := by decide +kernel
private theorem sample975 : ∀ j ∈ ids975, E107Copy91.Refuted j := by
  have h0 := start us975 table975
  have h1 : Certified us975 table975 9553 := extend h0 ok975_0
  exact E107SupportA639.lift us975 (finalize (k := 9552) h1 last975) ids975 sub975

theorem refuted : ∀ i ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19, 20, 23, 24, 28, 29, 50, 54, 60, 61, 62, 63, 75, 78, 80, 84, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191, 192, 195, 196, 197, 198, 200, 204, 209, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 336, 337, 345, 346, 347, 348, 354, 444, 453, 465, 510, 513, 530, 534, 560, 563, 564, 570, 571, 572, 573, 576, 578, 585, 586, 587, 588, 594, 750, 751, 752, 753, 754, 756, 757, 758, 759, 762, 765, 766, 767, 768, 770, 774, 813, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 843, 855, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 915, 916, 917, 918, 919, 920, 924, 963, 975] : List Nat), E107Copy91.Refuted i := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact sample902 0 (by decide)
  · exact sample902 1 (by decide)
  · exact sample902 2 (by decide)
  · exact sample903 3 (by decide)
  · exact sample4 4 (by decide)
  · exact sample5 5 (by decide)
  · exact sample6 6 (by decide)
  · exact sample7 7 (by decide)
  · exact sample8 8 (by decide)
  · exact sample9 9 (by decide)
  · exact sample11 11 (by decide)
  · exact sample14 14 (by decide)
  · exact sample918 15 (by decide)
  · exact sample918 16 (by decide)
  · exact sample918 17 (by decide)
  · exact sample918 18 (by decide)
  · exact sample19 19 (by decide)
  · exact sample20 20 (by decide)
  · exact sample23 23 (by decide)
  · exact sample84 24 (by decide)
  · exact sample28 28 (by decide)
  · exact sample29 29 (by decide)
  · exact sample50 50 (by decide)
  · exact sample84 54 (by decide)
  · exact sample60 60 (by decide)
  · exact sample61 61 (by decide)
  · exact sample62 62 (by decide)
  · exact sample63 63 (by decide)
  · exact sample75 75 (by decide)
  · exact sample78 78 (by decide)
  · exact sample80 80 (by decide)
  · exact sample84 84 (by decide)
  · exact sample902 180 (by decide)
  · exact sample902 181 (by decide)
  · exact sample902 182 (by decide)
  · exact sample903 183 (by decide)
  · exact sample184 184 (by decide)
  · exact sample185 185 (by decide)
  · exact sample186 186 (by decide)
  · exact sample187 187 (by decide)
  · exact sample188 188 (by decide)
  · exact sample759 189 (by decide)
  · exact sample191 191 (by decide)
  · exact sample192 192 (by decide)
  · exact sample918 195 (by decide)
  · exact sample918 196 (by decide)
  · exact sample918 197 (by decide)
  · exact sample918 198 (by decide)
  · exact sample200 200 (by decide)
  · exact sample774 204 (by decide)
  · exact sample209 209 (by decide)
  · exact sample839 259 (by decide)
  · exact sample839 260 (by decide)
  · exact sample839 261 (by decide)
  · exact sample839 262 (by decide)
  · exact sample839 263 (by decide)
  · exact sample839 264 (by decide)
  · exact sample839 265 (by decide)
  · exact sample839 266 (by decide)
  · exact sample839 267 (by decide)
  · exact sample839 268 (by decide)
  · exact sample839 269 (by decide)
  · exact sample902 330 (by decide)
  · exact sample902 331 (by decide)
  · exact sample902 332 (by decide)
  · exact sample903 333 (by decide)
  · exact sample336 336 (by decide)
  · exact sample337 337 (by decide)
  · exact sample918 345 (by decide)
  · exact sample918 346 (by decide)
  · exact sample918 347 (by decide)
  · exact sample918 348 (by decide)
  · exact sample354 354 (by decide)
  · exact sample444 444 (by decide)
  · exact sample453 453 (by decide)
  · exact sample465 465 (by decide)
  · exact sample510 510 (by decide)
  · exact sample513 513 (by decide)
  · exact sample530 530 (by decide)
  · exact sample564 534 (by decide)
  · exact sample560 560 (by decide)
  · exact sample563 563 (by decide)
  · exact sample564 564 (by decide)
  · exact sample902 570 (by decide)
  · exact sample902 571 (by decide)
  · exact sample902 572 (by decide)
  · exact sample903 573 (by decide)
  · exact sample576 576 (by decide)
  · exact sample578 578 (by decide)
  · exact sample918 585 (by decide)
  · exact sample918 586 (by decide)
  · exact sample918 587 (by decide)
  · exact sample918 588 (by decide)
  · exact sample594 594 (by decide)
  · exact sample902 750 (by decide)
  · exact sample902 751 (by decide)
  · exact sample902 752 (by decide)
  · exact sample903 753 (by decide)
  · exact sample754 754 (by decide)
  · exact sample756 756 (by decide)
  · exact sample757 757 (by decide)
  · exact sample758 758 (by decide)
  · exact sample759 759 (by decide)
  · exact sample762 762 (by decide)
  · exact sample918 765 (by decide)
  · exact sample918 766 (by decide)
  · exact sample918 767 (by decide)
  · exact sample918 768 (by decide)
  · exact sample770 770 (by decide)
  · exact sample774 774 (by decide)
  · exact sample813 813 (by decide)
  · exact sample839 829 (by decide)
  · exact sample839 830 (by decide)
  · exact sample839 831 (by decide)
  · exact sample839 832 (by decide)
  · exact sample839 833 (by decide)
  · exact sample839 834 (by decide)
  · exact sample839 835 (by decide)
  · exact sample839 836 (by decide)
  · exact sample839 837 (by decide)
  · exact sample839 838 (by decide)
  · exact sample839 839 (by decide)
  · exact sample843 843 (by decide)
  · exact sample975 855 (by decide)
  · exact sample902 900 (by decide)
  · exact sample902 901 (by decide)
  · exact sample902 902 (by decide)
  · exact sample963 903 (by decide)
  · exact sample904 904 (by decide)
  · exact sample905 905 (by decide)
  · exact sample906 906 (by decide)
  · exact sample907 907 (by decide)
  · exact sample908 908 (by decide)
  · exact sample909 909 (by decide)
  · exact sample910 910 (by decide)
  · exact sample911 911 (by decide)
  · exact sample912 912 (by decide)
  · exact sample975 915 (by decide)
  · exact sample918 916 (by decide)
  · exact sample918 917 (by decide)
  · exact sample918 918 (by decide)
  · exact sample920 919 (by decide)
  · exact sample920 920 (by decide)
  · exact sample924 924 (by decide)
  · exact sample963 963 (by decide)
  · exact sample975 975 (by decide)

end E107SupportShortA639
