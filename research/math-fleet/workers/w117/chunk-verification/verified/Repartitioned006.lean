import PureCut
namespace GreenHitting
set_option maxHeartbeats 100000000
set_option maxRecDepth 200000
def s6 : State := ⟨[214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823004038c0c29400ba24345c8bc07aed974fbfe4e5055f20c740fa10d5d0903070040420201010000002200001⟩
private def statec6r0 : State := ⟨[187,223,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008a000268238040b8c0dab408be26b6dc8bcc7eed9f7fbfe4ff17df3dc7e0fbb0d5d09a3875040420201010000002200009⟩
private theorem badc6r0 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r0.OK f) :=
  refuteChunk statec6r0 [] [0x56806e11daa448b8490940614603645c848e174d2121b259b13bce0ab36272ac9966cd365000ae077c0aa] (by decide +kernel) hn hp trivial
private def statec6r1 : State := ⟨[242,157,247,240,214,95,230,169,204,203,190,165,229,248,261,278],0x200000000800000280aa00006823004a3ae8deb5a0fe273cdf9bde7aff9fdfbfe4e71d7f39dfc0fa14f5d090f0750d3c252c1030001202200001⟩
private theorem badc6r1 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r1.OK f) :=
  refuteChunk statec6r1 [] [0x15a006c122a2b20d802ad0126f61d2417944c1a051d0ef855891515902ac360a14] (by decide +kernel) hn hp trivial
private def statec6r2 : State := ⟨[196,172,247,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002808b0000692340403af4dab516bf753c5fcbce7aff9fdfbfe7e7b57fa9cfe5fb70fdd09c31770c0c20241010000002240001⟩
private theorem badc6r2 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r2.OK f) :=
  refuteChunk statec6r2 [] [0x415a2c150a06492003bc05697212485c84800a38b902c14008ed453ea140c90b0415a093] (by decide +kernel) hn hp trivial
private def statec6r3 : State := ⟨[221,172,247,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002808b000068234840baf4dab520bf653e5f8bde7aff9fdfbfe6ff9f7fa9d7e4fa30f5d8bc31770c0c20241010000002240001⟩
private theorem badc6r3 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r3.OK f) :=
  refuteChunk statec6r3 [] [0x4de407e03b9bd94285c82e4133076a2c137481c82eca144818b0566c3c9160a84d2380ad] (by decide +kernel) hn hp trivial
private def statec6r4 : State := ⟨[157,247,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002808a00006823004a3ae8dab5a0be253cdf8bce7aef9fdfbfe4e7157f29cfc0fa10f5d090f0740c3c242c1030001202200001⟩
private theorem badc6r4 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r4.OK f) :=
  refuteChunk statec6r4 [statec6r1] [0x338804486c80ee0aa404a3e857080937b02a8b841b25a00b050126f60569bc964cb263792024da20772d52d00da23b11d882b49f24fa] (by decide +kernel) hn hp ⟨badc6r1 hn hp,trivial⟩
private def statec6r5 : State := ⟨[172,247,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002808b0000682340403af4dab500bf653c5f8bce7aff9fdfbfe6e7157fa9c7e4fa30f5d09c31770c0c20241010000002240001⟩
private theorem badc6r5 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r5.OK f) :=
  refuteChunk statec6r5 [statec6r2,statec6r3] [0x19c4ce218660ad2e42851868b3614f82b5238b2a6a30a7c15af42048822c1144f9] (by decide +kernel) hn hp ⟨badc6r2 hn hp,badc6r3 hn hp,trivial⟩
private def statec6r6 : State := ⟨[223,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008a00006823804038c0da9408be26365c8bcc7eed9f5fbfe4f517df21c7e0fa10d5d0983874040420201010000002200001⟩
private theorem badc6r6 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r6.OK f) :=
  refuteChunk statec6r6 [statec6r0] [0x67106f203f01dcfaa5c82e4133076a2c1509a47015a5094849460b90b2a6a3022c11451848902b4a104f5] (by decide +kernel) hn hp ⟨badc6r0 hn hp,trivial⟩
private def statec6r7 : State := ⟨[247,240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002808a0000682300403ae0dab500be253c5f8bce7aef9fdfbfe4e5157f29c7c0fa10f5d09030740c0c20201010000002200001⟩
private theorem badc6r7 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r7.OK f) :=
  refuteChunk statec6r7 [statec6r4,statec6r5] [0x4e0a4ef5931395ea0a002f70ef89de0aa49217212484f903e0b058660aa0d94e267104f5] (by decide +kernel) hn hp ⟨badc6r4 hn hp,badc6r5 hn hp,trivial⟩
private def statec6r8 : State := ⟨[236,227,249,214,95,230,169,204,203,190,165,229,248,261,278],0x200000000800000a0088020068a300403ac1c29c80fa7436fddfccffef97dfbfe6f70d7f34c7e2fb10ddd090b0f0460620201010000002200001⟩
private theorem badc6r8 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r8.OK f) :=
  refuteChunk statec6r8 [] [0x20aa38220b01544ef47313a924891c27502a89ca91c1561bb12482c11d4a398dacc40696a0050584e6] (by decide +kernel) hn hp trivial
private def statec6r9 : State := ⟨[187,249,214,95,230,169,204,203,190,165,229,248,261,278],0x200000000800000a0088000268230040bac0c2bc00fa34b6fc8bc4fbed977fbfe4ef055f3cc7e0fbb0ddf0923071060620201010000002200009⟩
private theorem badc6r9 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r9.OK f) :=
  refuteChunk statec6r9 [] [0x23be408a0447727055950ee5c8e4ac04506c815490182b86643264f92088ed502281428c247011e0aa61f93bc8225180d914608220e7] (by decide +kernel) hn hp trivial
private def statec6r10 : State := ⟨[251,242,252,214,95,230,169,204,203,190,165,229,248,261,278],0x200000000800028200a800006823004ab8c0cf973cff273fdedbe6fbff9fefbfe4e5055f20d77cfa14d7d090307105c4e0201010000002200001⟩
private theorem badc6r10 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r10.OK f) :=
  refuteChunk statec6r10 [] [0x498809304516d876ca143822cac56408f40206c05820932d2238c30c18050a1380bdca0a40235183200936a328e98504f5] (by decide +kernel) hn hp trivial
private def statec6r11 : State := ⟨[191,247,252,214,95,230,169,204,203,190,165,229,248,261,278],0x20000000080002028088000068230048bae0c6b7b0bea53c7f8bc67fff976fbfe4e5257f29c7d7fa98f5d29031700c4c60201010000002200001⟩
private theorem badc6r11 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r11.OK f) :=
  refuteChunk statec6r11 [] [0x4bac1a840a28e877282c2f106890280ad48d93e877c1aa03c824c0ee3be1cd30d0126924056ac7c77c1aa6a30ec587e91b0c6824d66c091] (by decide +kernel) hn hp trivial
private def statec6r12 : State := ⟨[242,252,214,95,230,169,204,203,190,165,229,248,261,278],0x200000000800020200a8000068230048b8c0ce9530fe273c5edbc6fbff97efbfe4e5055f20d754fa14d5d0903071054460201010000002200001⟩
private theorem badc6r12 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r12.OK f) :=
  refuteChunk statec6r12 [statec6r10] [0x8218b90a144089bd853e39a6a32850a100ad51d93d671039a14c02b54283be047280182105e049a8e8a10411] (by decide +kernel) hn hp ⟨badc6r10 hn hp,trivial⟩
private def statec6r13 : State := ⟨[240,214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008a00006823004038c0da9400be24345c8bcc7aed9f5fbfe4e5155f21c740fa10d5d0903074040420201010000002200001⟩
private theorem badc6r13 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r13.OK f) :=
  refuteChunk statec6r13 [statec6r6,statec6r7] [0x477839a146865520009369c82450226f650a0e8812608b044942015aa3b27ace26710411] (by decide +kernel) hn hp ⟨badc6r6 hn hp,badc6r7 hn hp,trivial⟩
private def statec6r14 : State := ⟨[249,214,95,230,169,204,203,190,165,229,248,261,278],0x200000000800000a00880000682300403ac0c29c00fa34367c8bc4fbed975fbfe4e5055f30c7e0fa10ddd0903070060620201010000002200001⟩
private theorem badc6r14 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r14.OK f) :=
  refuteChunk statec6r14 [statec6r9,statec6r8] [0x5a8cd46160b51857c0ac36b0ae0126b2a04881e41582b80d91b58a104e69c4839e7104f5] (by decide +kernel) hn hp ⟨badc6r9 hn hp,badc6r8 hn hp,trivial⟩
private def statec6r15 : State := ⟨[214,95,230,169,204,203,190,165,229,248,261,278],0x2000000008000002008800006823004038c0c29400ba24345c8bc07aed974fbfe4e5055f20c740fa10d5d0903070040420201010000002200001⟩
private theorem badc6r15 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(statec6r15.OK f) :=
  refuteChunk statec6r15 [statec6r13,statec6r14,statec6r12,statec6r11] [0x26f625f8ee45820aa40a2d009f4b4005693e8e0938b277ce294003be59b310036082c073ce267102fb] (by decide +kernel) hn hp ⟨badc6r13 hn hp,badc6r14 hn hp,badc6r12 hn hp,badc6r11 hn hp,trivial⟩
theorem repartitioned6 {f : Nat → Bool} (hn : NoTriple f) (hp : HasEdges f) : ¬(s6.OK f) := badc6r15 hn hp
end GreenHitting
#print axioms GreenHitting.repartitioned6
