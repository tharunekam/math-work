import AffineWireTree
import CompactAffineLeaf
import FlatCases

/-! Independent exact proofs for several complete Vega13 threshold regions. -/

namespace W22Vega13.C22
open QuadraticCertificate FlatCases
def t0 := roots 22 true
end W22Vega13.C22

namespace W22Vega13.C22.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 2 → Policy t0.length := ![PolicyRadix.policy f 51 0x101010001010001000101012a0a210a1f141e0a1c141a14140a135c10140f0a0d640c320b02b11b01290203004cbbbead8802,PolicyRadix.policy f 43 0x101010100010100000001270a210a1b0a1a0a150a120a0f340e0a0d019b130126020301014bc7ef8df802]
def pts : List (ProductTerm t0.length) := [(0x6045c468,10,11),(0x5b3bcac38,11,29),(0x4daf382c8,11,32),(0x2a4b17348,12,45),(0x8632524,13,13),(0x3c813e7c,13,23),(0x4c589ac,13,28),(0x2ec2bac2,14,39),(0x65f8cf4a,14,43),(0x6c48fa0,15,43),(0xabc5ada4,15,45),(0x35257e978,20,34),(0x3c0f4b00,23,42),(0xda7704680,27,36),(0xbc0b9c,27,43),(0x5b8a72ac,27,45),(0xe717a90c0,7,12),(0x15e9fa5ec,2,39),(0x2f8218d380,7,22),(0xd9cbbacc0,7,28),(0x3cc03be0,9,43),(0x2d03dc278,10,18),(0x450d87440,10,23),(0xd8c92970,10,27),(0x2bb28f9908,10,31),(0x1210c374,10,42),(0x2d33747b0,11,15),(0x17f8137300,11,28),(0x73580cd4f8,11,36),(0x46e57f18,11,39),(0x200129b500,12,23),(0x547581780,12,24),(0x547581780,12,25),(0xa960bcd0e0,12,34),(0x4280e3e00,13,18),(0xf5cf54e0,13,21),(0xb2166a18,13,32),(0xa1827faca,13,41),(0x1938464a,13,42),(0x3d9760b6,13,45),(0x583676280,14,14),(0x17e52df0a8,14,41),(0x13317168,14,45),(0x748ef188,15,24),(0xf9878f30,15,29),(0x2568130a,15,44),(0xb7e786660,16,36),(0x2e47a378,16,43),(0x3f94a1e4,18,39),(0x5e2b2920,18,42),(0xa081d09e,18,43),(0xf887df2c,18,45),(0x2ee338380,19,36),(0x1e96873c,19,39),(0x1053e35e,19,43),(0x985747eb0,21,34),(0x171fb28,21,39),(0x14aed06c,22,39),(0x11084de40,23,23),(0x242186e8,23,35),(0xf3b61f18,24,36),(0x1668aba8,24,43),(0x183da0a00,25,34),(0x1f17f6000,28,28),(0xbcd831c,28,39),(0x3fe9e8c0,28,42),(0x32715ac,28,43),(0x2aedf33f0,29,36),(0x1582c638,29,43),(0x9d2a1c8,30,45),(0x25ea1ca60,31,34),(0x12c01b08,32,43),(0x76a9b98,32,45),(0xc86e53c,33,45),(0xd29beb96,34,44),(0x3e82768de0,35,36),(0x39cf3e4,35,42),(0x1201d8118,35,45),(0x68cf8ace,36,44),(0x3f17df2,39,39),(0x66a0ffb2,39,40),(0x6396bfb,39,42),(0x1045b2cb,39,45),(0x36c0f7b,42,43),(0x120f8f78,43,45),(0x10d750b,44,45)]
def sqs : List (SquareTerm 13) := [(0xe717a90c0,![0,0,0,0,0,0,0,1,0,0,0,-1,0])]
def scale : ℕ := 4
def width : ℕ := 60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C22.N0

namespace W22Vega13.C22
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C22

namespace W22Vega13.C07
open QuadraticCertificate FlatCases
def t0 := roots 7 true
end W22Vega13.C07

namespace W22Vega13.C07.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 3 → Policy t0.length := ![PolicyRadix.policy f 143 0x10101011da62405ee1d05ee1b05ee1805ee1405ee120c1da624020301010004e3c3290ba8267190210186ba1d71901a0186ba1902fb880f150f0d2c020301c02d542707c01f781e07c016781408b812780d100c2c0203192b03f42103f41f03f41701fa1501fa1403f41305ee0f17b80e1202932c3acc2902ac2657f2247598220a03010130e1aee895b2c0807598,PolicyRadix.policy f 128 0x10100003280240206a02405d01d05d01b05d01805d01405d0120c0301000101a02c0a80190a801802c0130cc00f64800b0cc0070e38a02932802470c00a060363270201bd2d5a2107841f5a1707de1607841203c20b0e03012d2b0dcc2502a6210ba01d02a61a0ba0190ba01011ca0310632702030016b8fcc8dddd808070c0,PolicyRadix.policy f 51 0x1010100010100010001010321031e041c061a0117031503112610020f020e050d1e085a19012902030045a4a8a5a8a2808002]
def pts : List (ProductTerm t0.length) := [(0x1b0dcb84f294000,7,21),(0x3af0ae0ab7a0000,7,35),(0x176f8cf0308000,7,38),(0x3831130c196800,7,44),(0x1f982bc01a60000,10,31),(0x2ef15f06d7c000,10,45),(0x208debe1aa34000,12,23),(0x1e5b6abb3b34000,12,25),(0x54a4f093e416000,12,41),(0x154417224000,14,16),(0x9129d1c475c000,14,18),(0x41559d15d7c000,14,22),(0x16a30a2bc14000,14,31),(0x5898f2fde6cee,14,39),(0x18e7655d0b9600,14,44),(0x20c2cf84b4c8000,15,34),(0x108a533e51c800,15,44),(0x1954ced52f28000,16,36),(0x147998054c0600,16,44),(0x2cd427e3a8000,18,18),(0x2bde9fd8e1c8000,18,34),(0x1f0f4a026e26000,18,36),(0x111e88aea4f400,18,44),(0xfd802ed2ad0000,21,34),(0x55b0878e05912,21,39),(0x2158bfb52b4000,22,23),(0x7da68326c8000,23,35),(0xf828a33499d6,24,39),(0x131aa7c56dc00,24,44),(0xb53948dce74000,25,34),(0x166b555beec000,27,34),(0x1281e3822b8000,28,28),(0x32429adc50000,28,29),(0x537eed85498000,28,31),(0x19fff8a9d33d6,32,39),(0x207cd91e5fc000,36,38),(0x40e803ebcb58000,7,7),(0x4548bbd106c0000,7,12),(0x12cb28f7f5c000,10,11),(0x2d8cd8fd1adc000,7,22),(0x2193cde7590000,7,25),(0xb86eef9ee0000,7,45),(0x18ac125d2bdc000,10,27),(0xa40111259c000,11,22),(0x34ba81347e64000,11,29),(0x1d814cc323a6000,11,41),(0xe041269939800,11,44),(0xb1f677eb990000,12,22),(0x37edb82f27f8000,12,35),(0x6157a90fe44000,14,14),(0x1a1746789e8000,14,28),(0x10dd2aab51cc000,14,34),(0x2423d82fbce4000,14,36),(0x1f49c3f3c42a000,14,41),(0x41c52f6e0abfa,16,39),(0x7493ae43231000,17,36),(0x2503c704570000,18,28),(0xb9af6babca1fe,18,39),(0xa8cf10523cc00,19,44),(0x19c4e2253a58000,20,34),(0xbc4cefdf3114,20,39),(0xb277180171000,21,36),(0x3282636e24a000,22,36),(0x180352d9ed1d8,22,39),(0x13e052c6278000,23,23),(0x131aa7c56dc00,25,44),(0x41575acdd8c000,26,34),(0x101c8c6f8ed000,27,36),(0x546927069c1fe,27,39),(0x2e877b29ce4000,31,34),(0x13bc898a419e000,31,36),(0xf8c2c336275000,32,36),(0x779f2a5c56c000,33,34),(0xb5ca2c6c3df4000,34,36),(0x1ebd8ba6835f78,34,39),(0x174546efc51600,34,44),(0x138aff58781414,36,39),(0x93ea6d1afad1,38,39),(0x4a078e08ae000,38,41),(0x23e25f892000,38,45),(0xceca8826add1,39,44),(0x11274276d2000,42,45),(0x91a75fc7d300,44,44),(0x8a7226880d00,44,45)]
def sqs : List (SquareTerm 13) := []
def scale : ℕ := 0x1e2cc31000
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C07.N0

namespace W22Vega13.C07
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C07

namespace W22Vega13.C30
open QuadraticCertificate FlatCases
def t0 := roots 30 true
end W22Vega13.C30

namespace W22Vega13.C30.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 3 → Policy t0.length := ![PolicyRadix.policy f 30 0x1010001000001000100000129020c020b06012702030104a195e4bac002,PolicyRadix.policy f 47 0x10101010001010000000121041f031b011a0416031502130511030f120e060d3c1701260203010105fdf3f498c002,PolicyRadix.policy f 47 0x1010100010100010001010321011e011a02170215031401130e10020f010d140b281701290203000881a7be9fe002]
def pts : List (ProductTerm t0.length) := [(0x14a58c97f40,7,22),(0x115843d640,7,43),(0x1a8d40cd40,10,23),(0x74b5934d40,11,29),(0x136e1841700,11,32),(0x5f275d8b180,11,36),(0x1ba0375da00,11,41),(0x1c0a746640,11,43),(0x30c18cf40,11,44),(0x2019df46b40,12,24),(0x31e9d0913c0,12,35),(0x3f767c12c0,12,43),(0x53e6034a0,12,44),(0x47a6a88e80,13,14),(0x19c2e9ca60,13,41),(0x7d8463400,13,46),(0x1882263a00,14,18),(0x2fcc28e8c0,14,23),(0xf1c82a5c0,14,28),(0xfb22878ca0,14,41),(0x2e53607d00,16,16),(0x1a5beabf80,16,23),(0x2920b62580,16,28),(0x29284eec0,16,39),(0xebf53f35e,16,46),(0xdcf1d4c0,17,46),(0x22b087ac80,20,23),(0x6aff39c0,20,42),(0x1541bf9f40,23,23),(0x5e81ea9400,23,35),(0xaa1b3140,28,28),(0x25cd910800,28,31),(0x3d4293d80,30,42),(0x62041fc0,42,43),(0xa671a1cbc0,7,10),(0xf0354940,3,42),(0x467c703880,7,15),(0x204206b00,7,16),(0x191a8d6340,7,32),(0x12fa3d86ac0,7,35),(0x110dd212c0,9,42),(0x928f4a5ac0,10,27),(0x1313e3c1c00,10,31),(0x32882b2e00,11,28),(0x1e99fb0600,11,31),(0x230ba0fa36,11,46),(0x60f3f2400,12,22),(0x2777d527640,12,34),(0x22c40d480,14,42),(0xea7edd5e0,15,41),(0x60bd0bb80,16,42),(0x39c22d540,18,23),(0x16460bbb00,18,28),(0x2f9b9220,18,42),(0x31d095b80,20,28),(0x29c7e9e9e,21,46),(0x4eeb55840,23,28),(0x1623699e0,23,42),(0x42b20b6fe,23,46),(0x29c7e9e9e,29,46),(0x11861232b,37,46),(0x4e244540,42,42),(0xf97c8180,42,46),(0xae118fd,43,46),(0xe21070,45,46),(0xe7c87a40,46,46)]
def sqs : List (SquareTerm 13) := [(0x81f2a28b80,![0,1,0,0,-1,0,0,0,0,0,0,0,0])]
def scale : ℕ := 4
def width : ℕ := 64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C30.N0

namespace W22Vega13.C30
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C30

namespace W22Vega13.C06
open QuadraticCertificate FlatCases
def t0 := roots 6 true
end W22Vega13.C06

namespace W22Vega13.C06.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → Policy t0.length := ![PolicyRadix.policy f 239 0x10100015b2a078e1805ee0b065b2c29b4240e9c1d078e1701961405f8100c0300022a7d24040d2c01e1290827022601fa233c200a1c4617780d03bbe0060415030b2c06eb2906d22409b023099220039a1f06b419039a15039a1202de0e6e0d164c270784244bb22202de1708030cc0120201a02b38a02916c00f3ec00a3ec0070a030001d42c06de2a01959c291f872857d92507d42007c01c07d4184fce0f1bca0e0315432c752702c0170603212a38a02908d11d06e11806cd121cf91004830e10ff0c0b910b1201872c14a829022722c924258e23461914162bae0a32800712030102e693b6a1f2f8808070c0,PolicyRadix.policy f 50 0x1010100010100010001010321011e011a02170215031401130e10020f010d140b2817012902030019e0a28a97c18bfbe002,PolicyRadix.policy f 49 0x101000001010001042c012b01c824281928180a17320f03c20b01e1110129020a0403010100000cb4f8b987baca8d8002,PolicyRadix.policy f 69 0x1010101011d011b0118011401120a0b01240203000100012c37243c230221181d0c0d01820c410f012c19290126192432223207190d03000001010fbd8bf2cdd4818ca002]
def pts : List (ProductTerm t0.length) := [(0x4a39e8f6726e8860,7,23),(0x2a2020ec530b71060,7,35),(0xe51c758345fd760,7,38),(0xd1768f39b9445f0,10,39),(0x55dd3aa048b74c00,11,29),(0x1cc8a5dbdd51beba0,11,41),(0x6d3a401351b11880,12,23),(0x2aae1abdb4c248800,12,34),(0x1215c382b6f95eec0,12,35),(0x2609e77c31da501f0,12,41),(0x1b9153fe0cf6e0e0,13,13),(0x11fcb673e2849944,13,22),(0x4b14abc8ead72bc,14,22),(0x99215a56f0602550,15,36),(0x16f00fefbb08495,15,44),(0x8c774b886bc2ff40,16,34),(0x49c3259e6a0895e,16,44),(0x3ff0458c82d2abc0,18,34),(0x1b9f76885b996d20,18,36),(0x182b3b0e802fd66,18,42),(0x39d2a753cb9ac17,18,44),(0x56d9d36a319a980,22,23),(0x2bb6757f65f1a40,23,23),(0x6002bde6d0924dc0,23,35),(0x6c5304de254700,24,38),(0x4ef352f12782fc0,24,41),(0x252aded475f16a7,26,44),(0x64d6453099b6c20,28,28),(0x10fa28c51f66c480,28,29),(0x3ce5739721bce5a0,28,36),(0xc1ca4b60a02ffc,30,42),(0x36058c24151375d0,31,36),(0x142ed3f5eceeb76,31,42),(0x2bd55712d1a80ac,31,44),(0x38731799a4ce738,36,38),(0x93691ee3ed293c8,36,39),(0x16089c279632f78,36,42),(0x1935914c266db08,38,41),(0x19b40ebd367a5c,39,39),(0x119743df43e1ee2,40,42),(0xf552bd0a2d0086f0,0,34),(0x8951652ae94ce83,0,44),(0x11c822d3a5f99ff0,2,34),(0x19d26b90ed9231c0,7,18),(0xa5c5d16144ad4e30,7,36),(0x5205992a1733be4,7,42),(0x11f4b4af687353c0,10,18),(0x1baa556ad5193880,10,31),(0xafd9016457baa40,11,38),(0x92272fc7098902b,11,44),(0xa840eafd5e5d310,12,39),(0x75e3831ed596610,13,16),(0x7054c681e6ea4ea0,13,36),(0x4d2aa60070ece8,13,39),(0x312e9fb483b9f00,13,44),(0xf5b52d40b58f380,15,18),(0x3404397d6edc390,16,16),(0x110c93b537b39b40,16,31),(0x6713adde73cc4,16,42),(0x18690edf24b0700,18,20),(0x9a986e3bf7580,18,38),(0x11a7ca70e10dbd0,18,39),(0x72411b5eaef240,18,43),(0x27a716594ae43800,20,34),(0xf04032a23ef5980,23,24),(0x2d528b07313acd0,23,34),(0x295d8dbfaab9590,23,36),(0x613fd0023881a0,23,39),(0x306163f52dc2e80,24,35),(0x22662a78ebc2abc,24,42),(0x132051add01d27f,24,44),(0x1811c20e63c753a,25,44),(0xbdbdca172c8d250,26,34),(0x18bc9b6616c73b,27,44),(0xe75a387fc04a0a0,28,31),(0x21a84c774cd640,29,38),(0x3d064511bf3940,29,39),(0xbc4a7686cec5d78,34,38),(0x9a8a25b3bbe148d0,35,36),(0x4519d76661bd580,35,42),(0x231358739ca49c7,37,42),(0x35b5e70a5cf20,38,39),(0x869817c37ab31e,38,44),(0x1bef1e7a85dd8,39,41),(0x2716466ca35e51,42,43),(0x1a1998774e939,44,44)]
def sqs : List (SquareTerm 13) := [(0x5e90d90b13aaf8c0,![0,0,0,0,0,0,0,0,0,0,0,1,-1])]
def scale : ℕ := 0xc5c1000
def width : ℕ := 113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C06.N0

namespace W22Vega13.C06
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C06

namespace W22Vega13.C14
open QuadraticCertificate FlatCases
def t0 := roots 14 true
end W22Vega13.C14

namespace W22Vega13.C14.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → Policy t0.length := ![PolicyRadix.policy f 32 0x1010001000001000100000129020c020b06012702030101a99c81e7c5b0c402,PolicyRadix.policy f 169 0x101010102c51d02c51b02c51802c51401a2c0080a19b22402c5120403010101a92a0ddb271bb62335ea220ae2200a941c14f61902b81307dc1002b80f1401822d0386120403000014a82114a81f0f9e1a048c170a94150a9414058a120f9e110f9e0f7ffc0e031503a02d6ad22904a22601bbf22401d5a4222a170c03012a1705cb120402e52b01bd2a54210e8e1f2a1c541a0e8e1608c3122a0f2a0d140378b2d9e7f1f98001d5a4,PolicyRadix.policy f 46 0x101000001010001012d3724011a0a190a1801110b0f690b050737130129020a0403010100006cf9a4d4d39b9c02,PolicyRadix.policy f 51 0x1010100010100010001010121021e021c031a011501111010010f010e020d050c0f082819012902030001f6d68080aaf8d002]
def pts : List (ProductTerm t0.length) := [(0x4be22cea966b4,7,21),(0x16ecd08d3b978,7,22),(0x3c61cadfe66228,7,35),(0xa09f192ce79c0,10,16),(0xef0bcd814f64c,11,32),(0x3a95137c6243f0,11,41),(0x999982891fdf8,12,23),(0x30dd826ec4f50,12,25),(0xb42d58623d4e78,12,34),(0x702667a7f14f50,12,41),(0x9edfbcc93b88,12,43),(0x6ae5beb5d7c34,13,13),(0xa0c159330886,13,45),(0xa45dd06d5114,14,45),(0xcee17b079a00,15,23),(0x8f5caf5dd5c2,15,45),(0x4e28d5642b934,16,16),(0x20f7bb482d408,16,23),(0x2f450c3196ad0,16,28),(0x2ba91d3ee0f0,16,42),(0xb9085721fe08,16,45),(0x7760d963425f8,18,36),(0x3484b51ea28a,18,38),(0x485d68aae52a,18,45),(0x4cbfe41059c8,19,45),(0x4807bec020a20,22,23),(0x36e554151e20,23,23),(0x46ea7e944440,23,25),(0x7f0e6f9c18c10,23,35),(0x430fcd8b4186,23,38),(0x2c7f82bab598,23,45),(0x2902336284a24,24,34),(0x5bbaf954aa0,24,38),(0x1d46e1d60a44,26,42),(0x1d5cda629388,26,45),(0x659230e6fc94,28,28),(0x2312d22b3f650,28,29),(0x251062a190888,28,31),(0xa971232e4328,28,36),(0x1be01d50d5e4,30,42),(0x19e1d1f33b234,34,36),(0x10e0d484304c2,36,43),(0x13e9047169c2c,12,12),(0x3fb6749e1f3c,7,18),(0x84a0c1ab3aeac,7,20),(0x14cce73518b34,7,26),(0x649e55defd70,7,43),(0x6126ce2d46838,11,29),(0x53356687f23c,11,30),(0x369f41e93487c0,11,34),(0x4812601d19e948,11,36),(0x1590e411ea326,11,43),(0x91cb97d100020,12,24),(0xe5536f53a900,13,20),(0xd102bca85058,13,23),(0xc10a2dbc6033c,13,36),(0x5f36843ee8d8,13,42),(0x412514ac0c18,14,16),(0xc76947c87b804,16,36),(0xb362429a300,16,43),(0x2e4f6bb88a54,19,42),(0x3e55a7cc4d3c,20,42),(0x259c763e593a,20,45),(0xf903dcbc6ac,21,42),(0x8a65a22adfec8,23,36),(0x12ab4bd135c,23,42),(0x28556d6b126,24,45),(0x2c949e02015c,25,34),(0xd299d1a660c,25,42),(0x5bbaf954aa0,25,43),(0x187b2c7939f10,27,28),(0x303e7e1be104,31,42),(0x40e63ec1b3c0,31,45),(0x5f9b0494d5b4,34,35),(0x800a96ebdeaa,34,38),(0x310cde362920,34,43),(0x179b56ee32f6c,36,38),(0xe8d8f214f730,36,42),(0x1946f36d58d,38,38),(0x45047de638ce,38,41),(0x3acdbf0c4e1,38,45),(0x257c38311e5e,41,43),(0x119092d3dab,42,42),(0x2b82a32eecb,42,45)]
def sqs : List (SquareTerm 13) := [(0x19cec53e21110,![0,0,0,0,0,0,0,0,0,0,1,0,-1])]
def scale : ℕ := 0x2c6c3910
def width : ℕ := 104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C14.N0

namespace W22Vega13.C14
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C14

namespace W22Vega13.C21
open QuadraticCertificate FlatCases
def t0 := roots 21 true
end W22Vega13.C21

namespace W22Vega13.C21.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → Policy t0.length := ![PolicyRadix.policy f 38 0x10100000100000101010126020c020b06012a02030000018bc5d5f9c4a2e7c694fb97e2d002,PolicyRadix.policy f 115 0x1010101000101000002ad2d02a92701842116961f421c01841a4217169616169612420f420d018217022d0203212702ca2102ca1b02ca1a02ca1502ca1202ca0f0db40e02ca0d1f1301a5260203022d02022c022b0321171e031a17141713170d1003012ec4c0a0ac9e899ec7b8ca90e802ca,PolicyRadix.policy f 48 0x101010100000100012d2823101d02130a0e500c0a0a2d0f0126020704030000010139f6a380dcc6c3eea084b8ba9802,PolicyRadix.policy f 288 0x4a994a6020100010292f782242cf3ac1d27c3d81c05afd4120803f9fc2b03f9fc2701ae8ab62405afd41b54b7841805afd41427c3d80e0e0300010296d22b068291272cb39a2601eac3c42317c1e22211e1a41937bbb01849ece80e41a4d20b1201af932d03afa62b049ee7296a828f2602acead22401d1f5f6233c95aa1c41a4d20a10034de8f8120207e48c2c02de989c26018c89d80d03858cd80a03858cd8070a0304d1d62d0585bc2716feb61f0b9ab01806ccf61632b6d81205cd980e0e04f1c62d018fb82b1c81f8231bb8a21f20cfb2163883f00a0c030033ee8a2d33ee8a2c33ee8a2b55a3812903a2f1932154dfed1e03a2f1931a54dfed1454dfed1354dfed0d0b1507e0a32702030116caf6f6d7af8bc1edaff1eec005bcb0b8]
def pts : List (ProductTerm t0.length) := [(0x45fb06fb57806fba95e3f50,6,28),(0x2d6d7ce717ba4e35efcba220,6,34),(0x655f60924efa3f89b65c7850,10,35),(0x12bce91987c4d9aaba8c444,10,41),(0x18f22e5f6e20caf6d9e0ae8,10,43),(0x216c720ebdd70711529c730,11,29),(0x5dda1cecd6e42bd26059b298,11,36),(0x65a5203f1058d72c2865e60,12,24),(0xadaf6f4f55154bd9560738a0,12,35),(0xbad34ab9dd3d601ead696c,13,43),(0x2a744ab13d1230aaa00b80,14,23),(0x356d62d24e3647e2f61a590,14,27),(0x616179f7d92d668b6187170,14,28),(0xa0f24c363f4b275c3ebb00,14,31),(0x5b889d07c78f7d015d9ef0,15,45),(0x4dfefe0482df831947187f0,18,25),(0x25a245c26275a80bba81770,18,27),(0x4108f3d70b843baf22b9c10,18,29),(0x8cfe7f67db40e6ff224b950,18,38),(0xe088ad17f3751e092d4e188,18,42),(0x8d8592e8252669e95a31b0,18,45),(0x98e26c1244a7f03a9abb98,20,43),(0x608d7e9ae33ae516642168,21,43),(0x29a9c44770713dbdc1fbe00,23,24),(0x252a3dd9ac8c6c92d64c84,24,41),(0x13d5e1b704c9a46fc7b7d438,27,36),(0x2fa7a61c780346f1f5a68e0,28,29),(0xe49f18598a8d535af41120,28,31),(0xf8b55d1684419ff52ade880,29,35),(0x12dc5f9ceefc5aa3369b1fd0,29,36),(0x27feaad78db4ce24216fa0,29,41),(0x2d1598d5485af2fa77bf0,29,43),(0x48e4c6b9d60be5462e3478,29,45),(0x6833d1bb7c8a510910646,32,39),(0xbcc3c2f94212bfc6502e0,32,45),(0x5059faf9f4416a88f5ba0528,34,38),(0x109fc57029b9ab20877fa78,34,45),(0x887e58463eebbb9e16afc04,36,38),(0x4a74ce6ad2d07ed8b50da4,38,41),(0x1e675998b2c6bc96d93e26,39,40),(0x26244b8ee127c057cab7c04,39,42),(0x5f20f878367959802748c,45,45),(0x11ccd9903215110dea6ca960,10,10),(0x47ccd3671cd2b233788e2960,12,12),(0x6ef99986193a0e885d8bb30,10,13),(0x48885a58b9bbca8286ef4a8,10,36),(0x6eae989a92de57f02e6eb30,11,27),(0xa6431794edf2ec14396760,11,38),(0x4374fd670c8fd89d67ae588,11,45),(0x55276379027346e53c8f1b0,12,20),(0x23e6bb59e63e8a21fe43fa0,12,21),(0x38771569feebd6d13b31590,12,25),(0xed55443b960147aad6f0550,12,38),(0x58635a126bff815c57eb0,12,43),(0x3e058cae86c04f951bd98d0,12,45),(0x38c08be7eb50ad07300f90,13,28),(0x3ce0dc0197ba97210191d0,14,22),(0x264bbe07967f09dda855eb0,14,24),(0xa1dc3323ab33596fbc7484,14,43),(0x5be1625555ad426776e430,18,24),(0x690ea4d402ea268ca70144,18,39),(0x5fb6665115e387f0825930,18,43),(0x319649d69980013fb568a4,20,41),(0x4cf8563d167dd5998a1b24,21,39),(0xdfaa8a1927de444ab48710,23,23),(0x11d8b5b4e2d8c667c4623a60,23,34),(0x12c5752bb8ad63b29bba000,27,31),(0x7106e1632940c18c67afec0,28,36),(0x40a8d139e15b1ef18c42ae,28,39),(0x42f69925d5a2e00a4e38f0,28,45),(0x26696ed25d4ee9556f189e0,29,34),(0x40f7327b80adb47996d682,29,39),(0xce648ed9f650579d631e088,32,36),(0x1eaa7cdd37905cb824d128,32,43),(0x665011efccfc3cf40af7a,33,39),(0x11ee6bc256657816062d90,33,43),(0x5455657d596e2dc789cf2bc8,34,36),(0x2b62ef23ebee48d22957034,36,45),(0x8c53efe7d0332f863a654e,38,39),(0xbed8b09a1c4e28a53bf8b0,38,45),(0x6b3f8624884917d7794c1,39,39),(0x2c16b533e1bc7cdb5314a,39,43),(0x915abc1f8b9bc654946bf,39,45),(0x49776633ca4f19668f748,43,43),(0x294a7e9a662e0eebfd1f6,43,45)]
def sqs : List (SquareTerm 13) := [(0x53d97d5dfb3e860c0db50770,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x1cf7e49515d2f3856c608e0,![4,-2,0,1,-3,3,2,2,-1,0,3,-2,-1])]
def scale : ℕ := 0x389ac0954c4a40
def width : ℕ := 168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C21.N0

namespace W22Vega13.C21
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C21

namespace W22Vega13.C25
open QuadraticCertificate FlatCases
def t0 := roots 25 true
end W22Vega13.C25

namespace W22Vega13.C25.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → Policy t0.length := ![PolicyRadix.policy f 27 0x10100000100000101010126020c020b06012a020300003bc9b602,PolicyRadix.policy f 48 0x1010101000101000229022819210a1e051b191a05150a140f11050f0a0e01800d02c01901260203000001011ef99002,PolicyRadix.policy f 223 0x155d8e002010049b5a22403c3b41b02eae81803c3b41403c3b4120a03c3b41d58cc1826939a09060301001cf3292b9e282efbdc230ba4f62202eae81d04ccc21402baa6100bd3aa0e07aad6091236802b2fd6292f862827d6a926099da02406ac8e2304ccc21e02eae81904ccc21209b2ac0614030059c8ba0201818c2d0cb6bc100405ecea2a4fc32855b3eb26069b9e1d03efda1b069b9e1903efda15069b9e122294de0e120301019ac92c2b9e2b0e8ba92604839e1f04839e1b04839e1604839e150886bc1204839e1005d1aa0e141cf32b489128040314bdcd6cd7aa,PolicyRadix.policy f 42 0x1010100000101000000042d012c03902401c8230a1e01820e320c01e10f012602090403010110ffed02]
def pts : List (ProductTerm t0.length) := [(0x316e16,7,12),(0xa2e63,7,16),(0x20cb1e,7,20),(0x1995c3,10,30),(0x4a7e2c,11,29),(0x4c9064,11,36),(0x1f6c7d,11,38),(0x91c37,11,45),(0x46bde1,12,25),(0x6fd6c2,12,35),(0x79814,12,45),(37599,13,40),(0x1c6e7,13,43),(0xab848,14,14),(0x9410e,14,16),(0xa86d8,14,20),(0x438ab,14,29),(0xaad35,14,30),(0x254f4,14,32),(0xf865e,14,35),(16291,14,43),(39780,15,40),(18033,15,43),(30245,15,45),(0x134613,16,38),(0xcae3b,16,42),(24204,16,45),(0x1b89dc,17,38),(0x9d483,18,42),(0x618c4,20,25),(5881,21,40),(76113,21,43),(27225,24,43),(0x4ff22,25,35),(0xbd67f,25,38),(9624,27,29),(8018,27,43),(0x7b05d,29,30),(0x41bb3,30,32),(37339,30,43),(5903,32,43),(10722,33,40),(0x427e95,35,36),(26701,36,40),(0x20369,36,43),(27596,36,45),(77779,39,40),(0x2a323,40,42),(756,40,44),(4052,41,45),(43900,8,45),(0x639bb,9,36),(0x2a424,10,18),(28882,10,40),(0x166a2a,12,24),(0x258408,12,42),(91288,12,44),(0x26926,16,24),(0x7d952,16,39),(18133,17,43),(78857,18,29),(0x6c1dd,18,36),(1882,18,45),(40833,20,20),(25452,20,30),(0x5d40a,20,36),(4890,24,45),(27483,25,40),(1626,25,43),(13327,29,29),(14113,29,45),(29981,30,40),(0x65b30,30,42),(40404,31,43),(779,32,40),(0x48d8e9,34,36),(35990,34,45),(163,40,41)]
def sqs : List (SquareTerm 13) := [(0x4818b8,![0,0,0,0,0,0,0,0,0,1,0,0,-1]),(0x30d4b9,![0,0,0,0,0,0,1,0,-1,0,0,0,0]),(0x2487fd,![0,0,0,1,0,0,0,-1,0,0,0,0,0]),(0x315abc,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(43,![21,39,21,35,-182,172,256,-25,59,104,-28,-108,-91]),(7088,![13,-16,13,16,-4,-7,-1,-7,4,-7,-16,4,-5]),(22,![15,-39,15,-1,139,54,-32,-93,-189,240,-237,-236,256]),(30,![45,-20,45,-206,119,-177,256,-147,-69,118,-31,223,-44]),(46,![10,-15,10,-110,57,-120,103,-16,-69,-129,50,256,-50])]
def scale : ℕ := 0x2e23d4e8ce4
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C25.N0

namespace W22Vega13.C25
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C25

namespace W22Vega13.C15
open QuadraticCertificate FlatCases
def t0 := roots 15 true
end W22Vega13.C15

namespace W22Vega13.C15.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 5 → Policy t0.length := ![PolicyRadix.policy f 35 0x1010001000001000100000129020c020b0601270203010df2e1a2beb9f6a981f3ba02,PolicyRadix.policy f 70 0x10100000112023224051d051b0518051404120c03010001092d012c03c2240a1f641964186e0f07b60b0a113229011c050c5f0a080301010000059a8e8b93bdb18c9289d064,PolicyRadix.policy f 56 0x1010100010100010001010321011e021c021b031a021702150114011302111a10020f030d3c1b0129020300249881e4adf7ebfffc9fcc02,PolicyRadix.policy f 131 0x23022d0200010524011d031b011803120a1924021d02180314080300011929012632241423322202150a12040e02110a271423011b0110010e0a03021202092c092b01e12701f525162101d220781d161a781901d218780f02ac0d2d190314020014290221021e021a021402130610020d1002100203011184c0eb85e393d189b6e03c,PolicyRadix.policy f 44 0x10101000101000000012a020b04012d1929012632243222320c190d03010115c09cb7849be4c6e6b98002]
def pts : List (ProductTerm t0.length) := [(0xadd824d360069bd1dd48,7,10),(0x12b2dc66169dd9ae1abb4,7,12),(0x1de7af932ac883d541c,7,22),(0x1d582cad367d3c84c684,7,34),(0x496b8b696902955e0d8,10,16),(0x7a8726dff4cb4b5ed8,10,46),(0x108edd3a5b06e93fe4e8,11,29),(0x5b23e4167b377e18a6,11,43),(0x45c685f00ea15919c4,13,43),(0x52acf522c991ae455d0,14,22),(0x26190aede810702d6e0,14,23),(0x4cd3e3cadf8ba30cef8,14,31),(0x265b38861153d16e0fde,14,41),(0x222cf8c625cff3cb2,14,45),(0xdb1eaf04e245ebacca,15,45),(0x13e66336c42a2ee30818,16,34),(0x25736a371edcf91a6524,16,36),(0x150e57afa963f21dbfa,16,45),(0x9d77a725e80fa848620,17,36),(0x935a2b1fe543b2847d8,18,35),(0x4c716ddaab608264bb0,18,36),(0x52c1df70c75ba0e048,18,38),(0x52e4dfa1b65eb5c328,18,43),(0x934301d7e6e7600572,18,45),(0x10244c251d596f230,19,45),(0xc1f3fcc9e3e6ce9890c,20,34),(0x565a0d54e253d11c90,20,38),(0x146b68dfa1c22fe8340,22,23),(0x1e6adfb6f05b31e1f7d4,23,34),(0x28dcedd9edb9416e7e,23,38),(0x1442aa2b5730163c8c4,24,25),(0x1c33a4a3b63220f96e60,24,35),(0x50420d21b703571df88,24,41),(0x6a26b3613ad440779e,24,45),(0x93357161af7b7cc78b0,27,36),(0x58c45789078960b762,27,38),(0x908ccd24f0acf75a44,27,45),(0x8681462b4915a4c0eb4,28,31),(0x1ff7f731d45e5f82c8,28,38),(0x1cd21c4064c35823098,29,29),(0xaff37acf4b5f73aa274,29,36),(0x8876b1b345043068974,30,36),(0x7af01ef02fdb94820,31,38),(0x7c6c5a8bb53e0a317730,34,36),(0x966ec3d90ff81d6c08,34,38),(0xdb6b7d870490eea8,34,45),(0x1794dd2e58ba03fe0d8,36,38),(0x2a596dd910764ed08,38,45),(0x2eee7e1c1a1881550,43,43),(0x470a6d6a2536a95eb0e0,10,11),(0x1de27f243829175432e4,12,12),(0x3ffa86537bce8faf6d4,7,14),(0x5bb214670e91dc0b0d0,7,28),(0x1a43eb02a40f7d3c6974,7,35),(0x198417402290c4e2da8,7,45),(0x2fcc836f0c60219104c,11,28),(0x4957e8ae5c4f1a156050,11,35),(0xb47ecf440cac0b29cfb0,11,36),(0x1c8186542c4b3afdeb82,11,41),(0x2ac6b48038ac9ae26eae,11,42),(0xef3a2f40098ddb74fc,11,45),(0x42f730ada954803af20,12,20),(0x6aa487add377d84944,13,45),(0x1dc3ce22b22c951a12,13,46),(0x9c7e32b121e94cf9dc,14,28),(0xd978a9425da0425403c,14,35),(0x189c89cd68a550015e,14,43),(0x91df0aae0baf5dd14,14,46),(0x1c97063440e5bff9884,16,22),(0x1b22a302d91230561f4,16,35),(0x779ff70a42f63e3eb8,21,24),(0x19d2129782f2a6a5af8,24,34),(0x2bdb014869548cf4dcc,27,27),(0x70a64557bdf3e3cd160,27,34),(0x47b9107dd0d78b28894,27,35),(0x6423ae189a9ee01bac,29,38),(0x326397cc633f682d34,29,43),(0x32716df3fbb77b4d60,30,34),(0x12d75d8e986c0487558,32,36),(0x50ba6b7a6a4645efdd0,35,36),(0xebfba7a698ccb84606,36,45),(0x7827a7c50a4fd2a995,38,41),(0x7774f3521b8d880bcd,41,43)]
def sqs : List (SquareTerm 13) := [(0xf5c43e48a7fb3344db4,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0xaefcad2005147326e188,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x3a491d4a540b668b0,![4,18,-6,30,-64,39,15,19,39,39,13,-24,-12])]
def scale : ℕ := 90000
def width : ℕ := 116
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C15.N0

namespace W22Vega13.C15
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C15

namespace W22Vega13.C31
open QuadraticCertificate FlatCases
def t0 := roots 31 true
end W22Vega13.C31

namespace W22Vega13.C31.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 7 → Policy t0.length := ![PolicyRadix.policy f 31 0x10100000100000101010126020c020b06012a020300002fb1e9f8ea96a302,PolicyRadix.policy f 31 0x1010001000001000100000129020c020b06012702030102cdc2f0aaaf9b02,PolicyRadix.policy f 42 0x1010100010100010001010527021f0216021302110810020f020d1911012902030049bb97c2f5faff02,PolicyRadix.policy f 44 0x101010100010100000005280121011e011a01140113020f0c0e010d19130126020301013e99a2b79c9ba802,PolicyRadix.policy f 50 0x101010100000100092e012d03c2230a2001be1d0a160a126e0d07b60c03f4130126020704030000010114e4aae6f3b0b702,PolicyRadix.policy f 137 0x190223020001021d021b0118021208142401180214060300010a240a23052201200119011802120e0a230522011e011d011b011501140e03011402000d2f0d2d0d2b01a529242101a61e241a01a61401a61301a60d4215011002030312010e04052e052c052b2d2a01dc2401dc22141c061b141706152e0e01960a019607121b0343ffdfdbe48fc028,PolicyRadix.policy f 52 0x1010100010100010321021e011c021b031a0117021502140113021201111b0f030d3c1b01290203010100000b8e8f9a8db98402]
def pts : List (ProductTerm t0.length) := [(0x37a52e8bc6e94,3,14),(0x1fb6d35b6c8298,7,10),(0x8d5b593be8116,7,12),(0x50e756f71820,7,16),(0x117b201284a6c,7,23),(0x12c324e19f0e3a,7,34),(0x52cbec88e9eb,7,46),(0xdbbf9279cb0a,9,29),(0x1ddefb478377c,10,16),(0xe3c833fc7b48,10,18),(0x2770b957ec2fe,10,23),(0x12506c09e3bc0,11,28),(0x4be107117f5f4,11,29),(0x36547b003a6a0a,11,36),(0x8e455094dcce0,11,38),(0xdf3baaf5e9497,11,41),(0xc26d6d9c9201,11,46),(0x470ea21f8847,11,47),(0x4cf52e05a891a,12,23),(0x3a967a31ea57a,12,24),(0x3076f4977bb460,12,34),(0x19c8f5fd6a394a,12,41),(0x6f7a146ff29f,12,43),(0x7e19049e88d3,12,46),(0x516f1e55bdea,12,47),(0x145b37cc3c11,13,43),(0x10491b356396,13,46),(0x215dbaa3ffa,13,47),(0x18132efa315de,14,14),(0xa53fa9b26234,14,23),(0xf737c9df68a,14,28),(0x38bd770a32ec,14,30),(0x602bc986d986,14,41),(0xebbed549a68,14,43),(0x51bc332b2456,15,16),(0xa34cf496c3f2,15,36),(0x18bd6940f982,15,46),(0x13b38a026302,15,47),(0x13ed2e01687b,16,16),(0x910cdc9b48ce,16,28),(0x198bc9be2f5d0,16,34),(0x23ffd3d1453a8,16,35),(0x5e04478289608,16,36),(0x24efbfbc3440,16,46),(0x1c71ca08df358,18,35),(0xdd2abd3b209,18,46),(0x3e4a30594f6,18,47),(0x66584cb60746,20,30),(0x57bc08f9c66e,23,23),(0x1c501075329b4,23,34),(0x1146ed5e44810,23,35),(0x3587c65b6dd6,24,24),(0x61c711c1dede,24,25),(0x71038cfbe004,24,34),(0x2f60f0397ec66,24,35),(0x21a4f711e215c,24,36),(0x8bc28770d49e,27,28),(0xc2183e7096d,28,28),(0xe82b56a016de,28,31),(0x7c407f4a51be,29,32),(0x2e2b36ce98e0a,32,36),(0xd666f9e49184,7,18),(0x10d358833e4d,11,43),(0x31266c8850f2c,12,35),(0x7f04a91be4d7,13,13),(0x855ed8deabe,13,23),(0x38729de30718,13,34),(0x1c394ef1838c,14,35),(0x180291560864,15,18),(0x18cc35233f06,16,30)]
def sqs : List (SquareTerm 13) := [(0x26205e93f4690,![0,0,0,0,0,0,0,0,0,1,0,0,-1]),(0x20c6eaf85f0a3,![0,0,0,0,0,0,0,1,0,-1,0,0,0]),(0x2c71a7897e558,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xd532d910e7cb,![1,-1,-2,-1,3,-1,1,-2,-1,-2,2,4,-3])]
def scale : ℕ := 1600
def width : ℕ := 84
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C31.N0

namespace W22Vega13.C31
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C31
#print axioms W22Vega13.C22.solve0
#print axioms W22Vega13.C07.solve0
#print axioms W22Vega13.C30.solve0
#print axioms W22Vega13.C06.solve0
#print axioms W22Vega13.C14.solve0
#print axioms W22Vega13.C21.solve0
#print axioms W22Vega13.C25.solve0
#print axioms W22Vega13.C15.solve0
#print axioms W22Vega13.C31.solve0
