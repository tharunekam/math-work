import FlatCases
import AffineWireTree
import CompactAffineLeaf

/-! Full joined certificate for one finite threshold region. -/

namespace W22Vega13.C23
open QuadraticCertificate FlatCases
def t0 := roots 23 true
end W22Vega13.C23

namespace W22Vega13.C23.N0
open QuadraticCertificate FlatCases AffineCodec CompactAffineLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 6 → Policy t0.length := ![PolicyRadix.policy f 65 0x101010001010001290126020b020a02070a020c02030001270a21051c051b0a1a0517051505130a0f3e0e050d019b170126020301011ccdfdf2dfe7aac4ec02,PolicyRadix.policy f 33 0x10100000100000101010126020c020b06012a0203000048c0bcb2e9e782e78c02,PolicyRadix.policy f 112 0x1010100010100052202052901270a240a231220081f1019021708150812020e02b6065a190303271e210f1c0f1b1e1a0f170f150f1301d80f0f0d019b1503290203010101c3290c277d2501fa240c2114201c1f14180c170c0e460d018c0c5a19052202030025d4fe8691c194cba406,PolicyRadix.policy f 59 0x10102010001010001192a012702f726192532240a190a180a172a0f05ee0c06d20a05bc073c1908290f0b0403010100004dab95e0f0edf1f6c010,PolicyRadix.policy f 127 0x60201010001010037220237290b276e246e2301c620581f01b019161758155812160e1ad2065a1903192a02b129012701fa2619253223141d0a1c2a0f03c20b03900a04a6070a193c0c02030101422704a62508cc244221372001d11f3718421701a50f420e02930d08950c2d192129372204030007fefa89d1ba8c80cc42,PolicyRadix.policy f 49 0x10101010001010001270a21051c051b0a1a0517051505130a0f430d019b15012602030000010149d4e0a8a4d5a4b7ee02]
def pts : List (ProductTerm t0.length) := [(0x13677e13284806e6,1,39),(0xdc83fbaad471ab250,7,10),(0x95d2fcc1d140ca7b8,7,12),(0xb90111f96419dbe0,7,16),(0xa6fe566e9c394430,7,23),(0x635c9f8701c97fb0,7,34),(0x13de0548e93eb8b2,7,43),(0x235bac2c53d28a2c8,10,11),(0x22cdf71893077e230,10,14),(0x202984cea8746a90,10,15),(0xdce0310105c892a0,10,31),(0x2a7e044492e4bdac,11,12),(0x10542d95d31d8ac6,11,43),(0x3b345368cef3d9b0,12,14),(0x92a30dff75145bb90,12,35),(0x43c23ffb3f587d4,12,46),(0x1d7d76d403cec3fc,13,14),(0x7096b961189bbc4,13,39),(0xbd54341ba91ea54,13,43),(0xdb9888b0368d958,13,46),(0x2956b4f9c1e5d02c,14,14),(0x8e4b38bbc47b1b04,14,16),(0x770fdab869d1fa28,14,23),(0x857d3f34ebe8d3e,14,45),(0xc90400d1174de0c,15,15),(0x438378c4ef5304b4,15,23),(0x57f5e83d6c2347c4,15,28),(0x266cf260005647874,15,34),(0x18abc5fae01f7b00,15,36),(0x50ecea767515f7c,15,45),(0x6f0a4aa20564a08,16,28),(0xb25991d3d5ce2588,16,34),(0x924b03e881f834,16,43),(0xb103dbdc08c1fc8,16,45),(0x64b861dbacf07664,17,36),(0x72adebbf2caccb8,17,45),(0x3f38001c42263448,18,18),(0xcdb0d095f8f205c,18,29),(0xcdb0d095f8f205c,18,32),(0x839b35ff8b148a18,18,36),(0xb41a2779a5c8a342,18,38),(0x2d7739b8d45e3704a,18,41),(0x53d8542e94da3a2,18,46),(0xc92be44ac98ece,20,39),(0x3662dc4683ba61e,20,45),(0x2cc1bbdff3661534,21,23),(0x3d8d540fb529b24,21,45),(0x6473794a4aabb108,22,23),(0x4bbaa80910080fa8,22,36),(0x3db7382000b5516,22,43),(0xbe7eb6e3f1b148,22,45),(0x3503e8608444f88,23,24),(0x308cc826425e77b4,23,34),(0x16f2502cb30ee6e,23,45),(0x72a77c9316f506,24,45),(0x881bbef07e216ca,25,39),(0x1eaca6538c9e7cc,26,43),(0x29717d59eb21c5ac,27,28),(0xf146616ae180c9c,27,34),(0x6251e665273b976,27,43),(0x5618d566c71d92b0,28,31),(0x2d0a276f0647a56c,28,36),(0x80eeecfd03963ea,29,39),(0x65d7c4403b35d5e,29,43),(0xf146616ae180c9c,30,34),(0x565ec51320dbee,30,39),(0x40b177271dccf94,31,39),(0x3a8e54cc24b0f6e,31,45),(0x17d5141afe618e848,33,36),(0x25abcc2e44ed5fc,33,39),(0x84ba0d8589c445a4,34,34),(0x1f4682a9d761b912,35,43),(0x1a228418467643cc,36,46),(0x1a94708d876208d9,39,40),(0x2ba5f81b3797268,39,42),(0x229fd9044b7e8d,39,46),(0xb1815550079fa94,41,43),(0x1de1ea82d486a4,45,45),(0x7ba6d28d315590,46,46)]
def sqs : List (SquareTerm 13) := [(0x5cf73f59a331d6760,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x462fdf9d3383331b8,![0,0,0,0,0,0,0,1,0,0,0,-1,0])]
def scale : ℕ := 0x44100
def width : ℕ := 105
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
end W22Vega13.C23.N0

namespace W22Vega13.C23
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C23
#print axioms W22Vega13.C23.solve0
