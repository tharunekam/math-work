import MathFleet.W114.Forest47

/-! A certificate for the 847-state zero subtree whose lower prime is 6007.
Each local proof checks at most 24 visited states. The bit and exception
readers use a single 512-byte word each. The soundness theorem for the zero
checker accepts any packet that supplies valid local prices. -/

namespace MathFleet.W406.SplitFirstCut

open MathFleet.W114.Forest47 MathFleet.W114.Stream47 MathFleet.W114.ZeroThree

private def packet : Packet :=
  ⟨.word 0xba753ebfefd77fa836285c67fffe09582a4020424b44a80d6009d617cfa7a2f5fc27eaa1ce9ff3cf3fbf7fff818a65834850b1a522a2a80804c49605a008950ed0597769022f9437016c019688006d59207d6d53146e898a805b8a26ea569c104503bde743c40250d4d8b70471702788adeff777082201cd12a0a86c09a229f2dbdeddbd1451144b22168896256aba106196c8698a4aa001624b8208bb25fb6e932816a0287ae942546d9d324591ef042034dba80002b6906ec1f52e54b7260451996f220a2a108426224a4d2a376e3e3f51108188449026a4311f80d050a1ea5eeaf3fb81ec7f3e642842b1540241d1ba437d29c99fdfe71b08aa58b6de0b15294a650a8aa522a200287a4b44d0b6ee3622604b100b140b69dbbb862012c4120891040b95a87ad3f9add97a8722450194ec1620886e6b0288856e0b4003892255076e20f63edfbd0b44b7dddd0e10c55613a20096858662091189220da4228840d552b60bb4e1b44d55400a8ad6960020b6a572bbe0c44ed09212b17c875aeae513452839c1ba3bdf058a9088fa22a40321402d5427d63bb451a0026dfe0ec9fbfe40844843504b519ab00181a5273d00d4429490294e500922815b02099134922851a513dfcfff7c828658a83fc4e6094a587e4324a8a6d77f7e8ac4fdfcf1faefa140405b589b48e4520275878a9e04a0ffe71660db12e53bfff9e77b7fef,
   .word 0xbc0bf49107030502007f81d341de9929aff9758ab217031579813999923ef98901fecd8c0fdeea3ffa896ade8701fd03011ee0b67ee0c63df3cc01858f8014929a5ff7e801989cc768da880c9d8503ff03137e89a953d0b10294f1cc0284f8e9779cca5703390258012a29b6e63fc5ec0182fa975495880f031404fc8674c21fd6c35487d401c09eaf1f036f0203027b018003397eb1ea23afd41eb1ea06e4da53f8fd03d6a8e6770324042402577ee6bc03b6f664c0830180e8bd17e28a01d6b0b93f035302003f8aca01aa98f1408bca0cfb9701b7d5d92f036b36eaca01fea1a601d196d054acff01d6ced157030194023001a9ab9041b4887e9cef01809ef01a85e602efb38d01eb030002003e9dc70184cc8903a5e488260353020224cab1018593c779aa9201b1cef14fb0ed0ca1cc3f030301800301f20272021f02050201020302070215022802000201022702000237020f021a3ec8aa11feb701d7f0bf1303000184faf27ecd990ecb9918a59803beb1e05b032e039b9801fed7bf028bb4b401ad9b8801930301f401018502263eead401a4f1a555fcdd160302011f3084d25e9fc202a9f1da1cb0b10f031c4003010100020201067ab701fef1ab01a88b8f09e6f21b878c3e030540036a020d0180030640031a2df4de02bcb4e802f9cfe007035001050185acca55f0f011e5b86ad2d425f7af01eb9ad83f0301,
   46351, ⟨[0, 2, 3, 1, 1, 0, 2, 2, 2, 2, 1, 3, 3, 2, 4, 6, 4], #[0, 3, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 1, 23, 24, 25, 27, 32, 26, 28, 29, 30, 31, 39, 33, 35, 36, 44]⟩⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private def state0 : State := (30, 536866807, 10633823966279326983230456482242756608, [536866807, 49209343, 499423, 28927, 43, 103, 1048447])
private def before0 : Position := ⟨2166, 169, 797, 819⟩
private def previous0 : List ZeroCut := []
private theorem check0 :
    (runZero state0 previous0 packet 536866808 before0).1 = true := by
  decide +kernel
private def cut0 : ZeroCut :=
  ⟨⟨state0, verifyZeroChunk state0 previous0 packet 536866808 before0 check0⟩, ⟨2198, 169, 810, 819⟩⟩

private def state1 : State := (32, 49209343, 2596148429267413814265248164610048, [49209343, 499423, 28927, 43, 103, 131071, 1048447])
private def before1 : Position := ⟨2143, 136, 789, 791⟩
private def previous1 : List ZeroCut := [cut0]
private theorem check1 :
    (runZero state1 previous1 packet 67108352 before1).1 = true := by
  decide +kernel
private def cut1 : ZeroCut :=
  ⟨⟨state1, verifyZeroChunk state1 previous1 packet 67108352 before1 check1⟩, ⟨2198, 169, 810, 819⟩⟩

private def state2 : State := (32, 54001663, 166153499473114484112975882535043072, [54001663, 499423, 28927, 43, 6007, 131071, 1048447])
private def before2 : Position := ⟨2198, 169, 810, 819⟩
private def previous2 : List ZeroCut := []
private theorem check2 :
    (runZero state2 previous2 packet 67108352 before2).1 = true := by
  decide +kernel
private def cut2 : ZeroCut :=
  ⟨⟨state2, verifyZeroChunk state2 previous2 packet 67108352 before2 check2⟩, ⟨2222, 171, 820, 835⟩⟩

private def state3 : State := (33, 1048447, 316912650057057350374175801344, [1048447, 131071, 6007, 103, 43, 28927, 499423])
private def before3 : Position := ⟨2131, 136, 787, 791⟩
private def previous3 : List ZeroCut := [cut1, cut2]
private theorem check3 :
    (runZero state3 previous3 packet 4194272 before3).1 = true := by
  decide +kernel
private def cut3 : ZeroCut :=
  ⟨⟨state3, verifyZeroChunk state3 previous3 packet 4194272 before3 check3⟩, ⟨2233, 171, 825, 835⟩⟩

private def state4 : State := (31, 21475231, 85070591730234615865843651857942052864, [21475231, 1048447, 131071, 6007, 103, 524287, 14810623])
private def before4 : Position := ⟨2300, 173, 841, 891⟩
private def previous4 : List ZeroCut := []
private theorem check4 :
    (runZero state4 previous4 packet 54001664 before4).1 = true := by
  decide +kernel
private def cut4 : ZeroCut :=
  ⟨⟨state4, verifyZeroChunk state4 previous4 packet 54001664 before4 check4⟩, ⟨2328, 173, 852, 891⟩⟩

private def state5 : State := (31, 39803551, 5316911983139663491615228241121378304, [39803551, 1048447, 131071, 15607, 6007, 103, 16777183])
private def before5 : Position := ⟨2370, 173, 867, 891⟩
private def previous5 : List ZeroCut := []
private theorem check5 :
    (runZero state5 previous5 packet 54001664 before5).1 = true := by
  decide +kernel
private def cut5 : ZeroCut :=
  ⟨⟨state5, verifyZeroChunk state5 previous5 packet 54001664 before5 check5⟩, ⟨2392, 173, 876, 891⟩⟩

private def state6 : State := (32, 14810623, 2658455991569831745807614120560689152, [14810623, 524287, 43, 103, 6007, 15607, 131071, 1048447])
private def before6 : Position := ⟨2279, 173, 836, 891⟩
private def previous6 : List ZeroCut := [cut4]
private theorem check6 :
    (runZero state6 previous6 packet 39803552 before6).1 = true := by
  decide +kernel
private def cut6 : ZeroCut :=
  ⟨⟨state6, verifyZeroChunk state6 previous6 packet 39803552 before6 check6⟩, ⟨2347, 173, 860, 891⟩⟩

private def state7 : State := (32, 16777183, 166153499473114484112975882535043072, [16777183, 28927, 43, 103, 6007, 15607, 131071, 1048447])
private def before7 : Position := ⟨2347, 173, 860, 891⟩
private def previous7 : List ZeroCut := [cut5]
private theorem check7 :
    (runZero state7 previous7 packet 39803552 before7).1 = true := by
  decide +kernel
private def cut7 : ZeroCut :=
  ⟨⟨state7, verifyZeroChunk state7 previous7 packet 39803552 before7 check7⟩, ⟨2407, 173, 883, 891⟩⟩

private def state8 : State := (31, 21475231, 1329227995784915872903807060280344576, [21475231, 1048573, 131071, 6007, 103, 8191, 14810623])
private def before8 : Position := ⟨2450, 177, 897, 932⟩
private def previous8 : List ZeroCut := []
private theorem check8 :
    (runZero state8 previous8 packet 54001664 before8).1 = true := by
  decide +kernel
private def cut8 : ZeroCut :=
  ⟨⟨state8, verifyZeroChunk state8 previous8 packet 54001664 before8 check8⟩, ⟨2465, 177, 903, 932⟩⟩

private def state9 : State := (31, 45083263, 5316911983139663491615228241121378304, [45083263, 1048573, 131071, 15607, 6007, 103, 14810623])
private def before9 : Position := ⟨2465, 177, 903, 932⟩
private def previous9 : List ZeroCut := []
private theorem check9 :
    (runZero state9 previous9 packet 54001664 before9).1 = true := by
  decide +kernel
private def cut9 : ZeroCut :=
  ⟨⟨state9, verifyZeroChunk state9 previous9 packet 54001664 before9 check9⟩, ⟨2493, 177, 915, 932⟩⟩

private def state10 : State := (32, 14810623, 41538374868278621028243970633760768, [14810623, 8191, 43, 103, 6007, 15607, 131071, 1048573])
private def before10 : Position := ⟨2434, 177, 893, 932⟩
private def previous10 : List ZeroCut := [cut8, cut9]
private theorem check10 :
    (runZero state10 previous10 packet 45083264 before10).1 = true := by
  decide +kernel
private def cut10 : ZeroCut :=
  ⟨⟨state10, verifyZeroChunk state10 previous10 packet 45083264 before10 check10⟩, ⟨2514, 177, 924, 932⟩⟩

private def state11 : State := (33, 925663, 1298074214633706907132624082305024, [925663, 131071, 15607, 6007, 103, 43, 8191, 524287])
private def before11 : Position := ⟨2249, 171, 830, 835⟩
private def previous11 : List ZeroCut := []
private theorem check11 :
    (runZero state11 previous11 packet 4194272 before11).1 = true := by
  decide +kernel
private def cut11 : ZeroCut :=
  ⟨⟨state11, verifyZeroChunk state11 previous11 packet 4194272 before11 check11⟩, ⟨2271, 171, 835, 835⟩⟩

private def state12 : State := (33, 1048447, 5192296858534827628530496329220096, [1048447, 131071, 15607, 6007, 103, 43, 28927, 524287])
private def before12 : Position := ⟨2271, 171, 835, 835⟩
private def previous12 : List ZeroCut := [cut6, cut7]
private theorem check12 :
    (runZero state12 previous12 packet 4194272 before12).1 = true := by
  decide +kernel
private def cut12 : ZeroCut :=
  ⟨⟨state12, verifyZeroChunk state12 previous12 packet 4194272 before12 check12⟩, ⟨2426, 175, 892, 892⟩⟩

private def state13 : State := (33, 1237441, 81129638414606681695789005144064, [1237441, 131071, 15607, 43, 8191, 28927, 524287])
private def before13 : Position := ⟨2537, 181, 935, 935⟩
private def previous13 : List ZeroCut := []
private theorem check13 :
    (runZero state13 previous13 packet 4194272 before13).1 = true := by
  decide +kernel
private def cut13 : ZeroCut :=
  ⟨⟨state13, verifyZeroChunk state13 previous13 packet 4194272 before13 check13⟩, ⟨2568, 183, 947, 976⟩⟩

private def state14 : State := (32, 2096893, 633825300114114700748351602688, [2096893, 925663, 43, 103, 6007, 15607, 131071])
private def before14 : Position := ⟨2615, 183, 964, 976⟩
private def previous14 : List ZeroCut := []
private theorem check14 :
    (runZero state14 previous14 packet 4194272 before14).1 = true := by
  decide +kernel
private def cut14 : ZeroCut :=
  ⟨⟨state14, verifyZeroChunk state14 previous14 packet 4194272 before14 check14⟩, ⟨2653, 185, 979, 998⟩⟩

private def state15 : State := (34, 524287, 40564819207303340847894502572032, [524287, 28927, 8191, 43, 103, 6007, 15607, 131071])
private def before15 : Position := ⟨2242, 171, 829, 835⟩
private def previous15 : List ZeroCut := [cut11, cut12, cut10, cut13]
private theorem check15 :
    (runZero state15 previous15 packet 1048448 before15).1 = true := by
  decide +kernel
private def cut15 : ZeroCut :=
  ⟨⟨state15, verifyZeroChunk state15 previous15 packet 1048448 before15 check15⟩, ⟨2570, 183, 948, 976⟩⟩

private def state16 : State := (34, 566911, 9903520314283042199192993792, [566911, 28927, 8191, 6007, 15607, 131071])
private def before16 : Position := ⟨2570, 183, 948, 976⟩
private def previous16 : List ZeroCut := []
private theorem check16 :
    (runZero state16 previous16 packet 1048448 before16).1 = true := by
  decide +kernel
private def cut16 : ZeroCut :=
  ⟨⟨state16, verifyZeroChunk state16 previous16 packet 1048448 before16 check16⟩, ⟨2594, 183, 957, 976⟩⟩

private def state17 : State := (34, 925663, 2475880078570760549798248448, [925663, 8191, 43, 103, 6007, 15607, 131071])
private def before17 : Position := ⟨2594, 183, 957, 976⟩
private def previous17 : List ZeroCut := [cut14]
private theorem check17 :
    (runZero state17 previous17 packet 1048448 before17).1 = true := by
  decide +kernel
private def cut17 : ZeroCut :=
  ⟨⟨state17, verifyZeroChunk state17 previous17 packet 1048448 before17 check17⟩, ⟨2663, 185, 984, 998⟩⟩

private def state18 : State := (34, 1048447, 9903520314283042199192993792, [1048447, 28927, 43, 103, 6007, 15607, 131071])
private def before18 : Position := ⟨2663, 185, 984, 998⟩
private def previous18 : List ZeroCut := []
private theorem check18 :
    (runZero state18 previous18 packet 1048448 before18).1 = true := by
  decide +kernel
private def cut18 : ZeroCut :=
  ⟨⟨state18, verifyZeroChunk state18 previous18 packet 1048448 before18 check18⟩, ⟨2693, 185, 996, 998⟩⟩

private def state19 : State := (33, 524287, 20282409603651670423947251286016, [524287, 210943, 15607, 6007, 43, 28927, 262111])
private def before19 : Position := ⟨2731, 189, 1010, 1010⟩
private def previous19 : List ZeroCut := []
private theorem check19 :
    (runZero state19 previous19 packet 925664 before19).1 = true := by
  decide +kernel
private def cut19 : ZeroCut :=
  ⟨⟨state19, verifyZeroChunk state19 previous19 packet 925664 before19 check19⟩, ⟨2756, 195, 1020, 1050⟩⟩

private def state20 : State := (34, 262111, 38685626227668133590597632, [262111, 28927, 43, 6007, 15607, 210943])
private def before20 : Position := ⟨2696, 185, 997, 998⟩
private def previous20 : List ZeroCut := [cut19]
private theorem check20 :
    (runZero state20 previous20 packet 524288 before20).1 = true := by
  decide +kernel
private def cut20 : ZeroCut :=
  ⟨⟨state20, verifyZeroChunk state20 previous20 packet 524288 before20 check20⟩, ⟨2758, 195, 1021, 1050⟩⟩

private def state21 : State := (34, 499423, 38685626227668133590597632, [499423, 28927, 8191, 43, 6007, 210943])
private def before21 : Position := ⟨2758, 195, 1021, 1050⟩
private def previous21 : List ZeroCut := []
private theorem check21 :
    (runZero state21 previous21 packet 524288 before21).1 = true := by
  decide +kernel
private def cut21 : ZeroCut :=
  ⟨⟨state21, verifyZeroChunk state21 previous21 packet 524288 before21 check21⟩, ⟨2795, 195, 1036, 1050⟩⟩

private def state22 : State := (30, 49209343, 10384593717069655257060992658440192, [49209343, 499423, 28927, 43, 103, 524221, 1048573])
private def before22 : Position := ⟨2834, 195, 1049, 1050⟩
private def previous22 : List ZeroCut := []
private theorem check22 :
    (runZero state22 previous22 packet 63926144 before22).1 = true := by
  decide +kernel
private def cut22 : ZeroCut :=
  ⟨⟨state22, verifyZeroChunk state22 previous22 packet 63926144 before22 check22⟩, ⟨2865, 197, 1062, 1165⟩⟩

private def state23 : State := (31, 1048573, 1267650600228229401496703205376, [1048573, 524221, 6007, 103, 43, 28927, 499423])
private def before23 : Position := ⟨2824, 195, 1047, 1050⟩
private def previous23 : List ZeroCut := [cut22]
private theorem check23 :
    (runZero state23 previous23 packet 1237442 before23).1 = true := by
  decide +kernel
private def cut23 : ZeroCut :=
  ⟨⟨state23, verifyZeroChunk state23 previous23 packet 1237442 before23 check23⟩, ⟨2887, 197, 1071, 1165⟩⟩

private def state24 : State := (33, 524287, 316912650057057350374175801344, [524287, 262111, 6007, 103, 43, 28927, 499423])
private def before24 : Position := ⟨2913, 197, 1082, 1165⟩
private def previous24 : List ZeroCut := []
private theorem check24 :
    (runZero state24 previous24 packet 566912 before24).1 = true := by
  decide +kernel
private def cut24 : ZeroCut :=
  ⟨⟨state24, verifyZeroChunk state24 previous24 packet 566912 before24 check24⟩, ⟨2950, 197, 1097, 1165⟩⟩

private def state25 : State := (34, 499423, 604462909807314587353088, [499423, 28927, 43, 103, 6007, 262111])
private def before25 : Position := ⟨2814, 195, 1044, 1050⟩
private def previous25 : List ZeroCut := [cut23, cut24]
private theorem check25 :
    (runZero state25 previous25 packet 524288 before25).1 = true := by
  decide +kernel
private def cut25 : ZeroCut :=
  ⟨⟨state25, verifyZeroChunk state25 previous25 packet 524288 before25 check25⟩, ⟨2952, 197, 1098, 1165⟩⟩

private def state26 : State := (34, 524221, 37778931862957161709568, [524221, 28927, 43, 103, 6007, 15607])
private def before26 : Position := ⟨2952, 197, 1098, 1165⟩
private def previous26 : List ZeroCut := []
private theorem check26 :
    (runZero state26 previous26 packet 524288 before26).1 = true := by
  decide +kernel
private def cut26 : ZeroCut :=
  ⟨⟨state26, verifyZeroChunk state26 previous26 packet 524288 before26 check26⟩, ⟨2995, 197, 1115, 1165⟩⟩

private def state27 : State := (35, 131071, 77371252455336267181195264, [131071, 15607, 6007, 103, 43, 8191, 28927])
private def before27 : Position := ⟨2117, 136, 785, 791⟩
private def previous27 : List ZeroCut := [cut3, cut15, cut16, cut17, cut18]
private theorem check27 :
    (runZero state27 previous27 packet 524288 before27).1 = true := by
  decide +kernel
private def cut27 : ZeroCut :=
  ⟨⟨state27, verifyZeroChunk state27 previous27 packet 524288 before27 check27⟩, ⟨2693, 185, 996, 998⟩⟩

private def state28 : State := (35, 210943, 1208925819614629174706176, [210943, 15607, 6007, 43, 8191, 28927])
private def before28 : Position := ⟨2693, 185, 996, 998⟩
private def previous28 : List ZeroCut := [cut20, cut21]
private theorem check28 :
    (runZero state28 previous28 packet 524288 before28).1 = true := by
  decide +kernel
private def cut28 : ZeroCut :=
  ⟨⟨state28, verifyZeroChunk state28 previous28 packet 524288 before28 check28⟩, ⟨2811, 195, 1043, 1050⟩⟩

private def state29 : State := (36, 28927, 590295810358705651712, [28927, 8191, 43, 103, 6007, 15607])
private def before29 : Position := ⟨2110, 136, 784, 791⟩
private def previous29 : List ZeroCut := [cut27, cut28, cut25, cut26]
private theorem check29 :
    (runZero state29 previous29 packet 77744 before29).1 = true := by
  decide +kernel
private def cut29 : ZeroCut :=
  ⟨⟨state29, verifyZeroChunk state29 previous29 packet 77744 before29 check29⟩, ⟨3034, 197, 1132, 1165⟩⟩

private def state30 : State := (30, 49209343, 170141183460469231731687303715884105728, [49209343, 7405303, 210943, 1951, 43, 131071, 33548287])
private def before30 : Position := ⟨3067, 197, 1142, 1165⟩
private def previous30 : List ZeroCut := []
private theorem check30 :
    (runZero state30 previous30 packet 72564392 before30).1 = true := by
  decide +kernel
private def cut30 : ZeroCut :=
  ⟨⟨state30, verifyZeroChunk state30 previous30 packet 72564392 before30 check30⟩, ⟨3103, 197, 1155, 1165⟩⟩

private def state31 : State := (31, 33548287, 20769187434139310514121985316880384, [33548287, 131071, 6007, 43, 1951, 210943, 7405303])
private def before31 : Position := ⟨3064, 197, 1141, 1165⟩
private def previous31 : List ZeroCut := [cut30]
private theorem check31 :
    (runZero state31 previous31 packet 67108352 before31).1 = true := by
  decide +kernel
private def cut31 : ZeroCut :=
  ⟨⟨state31, verifyZeroChunk state31 previous31 packet 67108352 before31 check31⟩, ⟨3131, 200, 1167, 1408⟩⟩

private def state32 : State := (33, 925663, 1267650600228229401496703205376, [925663, 131071, 16381, 6007, 43, 1951, 210943])
private def before32 : Position := ⟨3055, 197, 1139, 1165⟩
private def previous32 : List ZeroCut := [cut31]
private theorem check32 :
    (runZero state32 previous32 packet 3995648 before32).1 = true := by
  decide +kernel
private def cut32 : ZeroCut :=
  ⟨⟨state32, verifyZeroChunk state32 previous32 packet 3995648 before32 check32⟩, ⟨3167, 200, 1182, 1408⟩⟩

private def state33 : State := (31, 33548287, 1361129467683753853853498429727072845824, [33548287, 524287, 131071, 6007, 103, 43, 249727, 14810623])
private def before33 : Position := ⟨3189, 200, 1186, 1408⟩
private def previous33 : List ZeroCut := []
private theorem check33 :
    (runZero state33 previous33 packet 108003122 before33).1 = true := by
  decide +kernel
private def cut33 : ZeroCut :=
  ⟨⟨state33, verifyZeroChunk state33 previous33 packet 108003122 before33 check33⟩, ⟨3213, 200, 1195, 1408⟩⟩

private def state34 : State := (31, 49209343, 5444517870735015415413993718908291383296, [49209343, 524287, 131071, 16381, 103, 43, 249727, 14810623])
private def before34 : Position := ⟨3213, 200, 1195, 1408⟩
private def previous34 : List ZeroCut := []
private theorem check34 :
    (runZero state34 previous34 packet 108003122 before34).1 = true := by
  decide +kernel
private def cut34 : ZeroCut :=
  ⟨⟨state34, verifyZeroChunk state34 previous34 packet 108003122 before34 check34⟩, ⟨3240, 200, 1205, 1408⟩⟩

private def state35 : State := (31, 54001663, 348449143727040986586495598010130648530944, [54001663, 524287, 131071, 16381, 6007, 43, 249727, 14810623])
private def before35 : Position := ⟨3240, 200, 1205, 1408⟩
private def previous35 : List ZeroCut := []
private theorem check35 :
    (runZero state35 previous35 packet 108003122 before35).1 = true := by
  decide +kernel
private def cut35 : ZeroCut :=
  ⟨⟨state35, verifyZeroChunk state35 previous35 packet 108003122 before35 check35⟩, ⟨3278, 200, 1220, 1408⟩⟩

private def state36 : State := (31, 33548287, 85070591730234615865843651857942052864, [33548287, 131071, 6007, 103, 43, 28927, 249727, 16777183])
private def before36 : Position := ⟨3301, 200, 1228, 1408⟩
private def previous36 : List ZeroCut := []
private theorem check36 :
    (runZero state36 previous36 packet 67108352 before36).1 = true := by
  decide +kernel
private def cut36 : ZeroCut :=
  ⟨⟨state36, verifyZeroChunk state36 previous36 packet 67108352 before36 check36⟩, ⟨3336, 200, 1241, 1408⟩⟩

private def state37 : State := (31, 39803551, 1329227995784915872903807060280344576, [39803551, 131071, 16381, 6007, 103, 249727, 16777183])
private def before37 : Position := ⟨3336, 200, 1241, 1408⟩
private def previous37 : List ZeroCut := []
private theorem check37 :
    (runZero state37 previous37 packet 67108352 before37).1 = true := by
  decide +kernel
private def cut37 : ZeroCut :=
  ⟨⟨state37, verifyZeroChunk state37 previous37 packet 67108352 before37 check37⟩, ⟨3365, 200, 1252, 1408⟩⟩

private def state38 : State := (31, 49209343, 340282366920938463463374607431768211456, [49209343, 131071, 16381, 103, 43, 28927, 249727, 16777183])
private def before38 : Position := ⟨3365, 200, 1252, 1408⟩
private def previous38 : List ZeroCut := []
private theorem check38 :
    (runZero state38 previous38 packet 67108352 before38).1 = true := by
  decide +kernel
private def cut38 : ZeroCut :=
  ⟨⟨state38, verifyZeroChunk state38 previous38 packet 67108352 before38 check38⟩, ⟨3392, 200, 1263, 1408⟩⟩

private def state39 : State := (30, 49209343, 696898287454081973172991196020261297061888, [49209343, 33548287, 249727, 103, 131071, 524287, 39803551])
private def before39 : Position := ⟨3436, 200, 1282, 1408⟩
private def previous39 : List ZeroCut := []
private theorem check39 :
    (runZero state39 previous39 packet 67108352 before39).1 = true := by
  decide +kernel
private def cut39 : ZeroCut :=
  ⟨⟨state39, verifyZeroChunk state39 previous39 packet 67108352 before39 check39⟩, ⟨3480, 200, 1298, 1408⟩⟩

private def state40 : State := (32, 14810623, 664613997892457936451903530140172288, [14810623, 249727, 43, 103, 6007, 16381, 131071, 524287])
private def before40 : Position := ⟨3182, 200, 1185, 1408⟩
private def previous40 : List ZeroCut := [cut33, cut34, cut35]
private theorem check40 :
    (runZero state40 previous40 packet 49209344 before40).1 = true := by
  decide +kernel
private def cut40 : ZeroCut :=
  ⟨⟨state40, verifyZeroChunk state40 previous40 packet 49209344 before40 check40⟩, ⟨3294, 200, 1227, 1408⟩⟩

private def state41 : State := (32, 16777183, 41538374868278621028243970633760768, [16777183, 249727, 28927, 43, 103, 6007, 16381, 131071])
private def before41 : Position := ⟨3294, 200, 1227, 1408⟩
private def previous41 : List ZeroCut := [cut36, cut37, cut38]
private theorem check41 :
    (runZero state41 previous41 packet 49209344 before41).1 = true := by
  decide +kernel
private def cut41 : ZeroCut :=
  ⟨⟨state41, verifyZeroChunk state41 previous41 packet 49209344 before41 check41⟩, ⟨3407, 200, 1270, 1408⟩⟩

private def state42 : State := (32, 19799071, 41538374868278621028243970633760768, [19799071, 249727, 28927, 43, 16381, 131071, 524287])
private def before42 : Position := ⟨3407, 200, 1270, 1408⟩
private def previous42 : List ZeroCut := []
private theorem check42 :
    (runZero state42 previous42 packet 49209344 before42).1 = true := by
  decide +kernel
private def cut42 : ZeroCut :=
  ⟨⟨state42, verifyZeroChunk state42 previous42 packet 49209344 before42 check42⟩, ⟨3430, 200, 1280, 1408⟩⟩

private def state43 : State := (32, 33548287, 2658455991569831745807614120560689152, [33548287, 249727, 28927, 43, 103, 6007, 131071, 524287])
private def before43 : Position := ⟨3430, 200, 1280, 1408⟩
private def previous43 : List ZeroCut := [cut39]
private theorem check43 :
    (runZero state43 previous43 packet 49209344 before43).1 = true := by
  decide +kernel
private def cut43 : ZeroCut :=
  ⟨⟨state43, verifyZeroChunk state43 previous43 packet 49209344 before43 check43⟩, ⟨3503, 200, 1308, 1408⟩⟩

private def state44 : State := (33, 524287, 1298074214633706907132624082305024, [524287, 131071, 16381, 6007, 103, 43, 28927, 249727])
private def before44 : Position := ⟨3173, 200, 1184, 1408⟩
private def previous44 : List ZeroCut := [cut40, cut41, cut42, cut43]
private theorem check44 :
    (runZero state44 previous44 packet 1237442 before44).1 = true := by
  decide +kernel
private def cut44 : ZeroCut :=
  ⟨⟨state44, verifyZeroChunk state44 previous44 packet 1237442 before44 check44⟩, ⟨3522, 200, 1316, 1408⟩⟩

private def state45 : State := (30, 3995647, 170141183460469231731687303715884105728, [3995647, 925663, 6007, 16381, 131071, 566911, 1048573])
private def before45 : Position := ⟨3565, 200, 1332, 1408⟩
private def previous45 : List ZeroCut := []
private theorem check45 :
    (runZero state45 previous45 packet 7405304 before45).1 = true := by
  decide +kernel
private def cut45 : ZeroCut :=
  ⟨⟨state45, verifyZeroChunk state45 previous45 packet 7405304 before45 check45⟩, ⟨3588, 200, 1340, 1408⟩⟩

private def state46 : State := (33, 566911, 1298074214633706907132624082305024, [566911, 131071, 16381, 6007, 1951, 28927, 524287])
private def before46 : Position := ⟨3556, 200, 1329, 1408⟩
private def previous46 : List ZeroCut := [cut45]
private theorem check46 :
    (runZero state46 previous46 packet 1048574 before46).1 = true := by
  decide +kernel
private def cut46 : ZeroCut :=
  ⟨⟨state46, verifyZeroChunk state46 previous46 packet 1048574 before46 check46⟩, ⟨3621, 200, 1354, 1408⟩⟩

private def state47 : State := (34, 249727, 2475880078570760549798248448, [249727, 28927, 43, 103, 6007, 16381, 131071])
private def before47 : Position := ⟨3169, 200, 1183, 1408⟩
private def previous47 : List ZeroCut := [cut44]
private theorem check47 :
    (runZero state47 previous47 packet 566912 before47).1 = true := by
  decide +kernel
private def cut47 : ZeroCut :=
  ⟨⟨state47, verifyZeroChunk state47 previous47 packet 566912 before47 check47⟩, ⟨3553, 200, 1328, 1408⟩⟩

private def state48 : State := (35, 131071, 19342813113834066795298816, [131071, 16381, 6007, 103, 43, 1951, 28927])
private def before48 : Position := ⟨3047, 197, 1137, 1165⟩
private def previous48 : List ZeroCut := [cut32, cut47, cut46]
private theorem check48 :
    (runZero state48 previous48 packet 249728 before48).1 = true := by
  decide +kernel
private def cut48 : ZeroCut :=
  ⟨⟨state48, verifyZeroChunk state48 previous48 packet 249728 before48 check48⟩, ⟨3652, 200, 1367, 1408⟩⟩

private def state49 : State := (37, 13183, 36893488147419103232, [13183, 6007, 113, 43, 1951, 8191])
private def before49 : Position := ⟨2067, 136, 767, 791⟩
private def previous49 : List ZeroCut := []
private theorem check49 :
    (runZero state49 previous49 packet 28928 before49).1 = true := by
  decide +kernel
private def cut49 : ZeroCut :=
  ⟨⟨state49, verifyZeroChunk state49 previous49 packet 28928 before49 check49⟩, ⟨2107, 136, 783, 791⟩⟩

private def state50 : State := (38, 8191, 288230376151711744, [8191, 1951, 43, 103, 113, 6007])
private def before50 : Position := ⟨2063, 136, 766, 791⟩
private def previous50 : List ZeroCut := [cut49, cut29, cut48]
private theorem check50 :
    (runZero state50 previous50 packet 13184 before50).1 = true := by
  decide +kernel
private def cut50 : ZeroCut :=
  ⟨⟨state50, verifyZeroChunk state50 previous50 packet 13184 before50 check50⟩, ⟨3677, 200, 1379, 1408⟩⟩

private def state51 : State := (39, 6007, 35184372088832, [6007, 113, 103, 43, 1951])
private def before51 : Position := ⟨2060, 136, 765, 791⟩
private def previous51 : List ZeroCut := [cut50]
private theorem check51 :
    (runZero state51 previous51 packet 8192 before51).1 = true := by
  decide +kernel
private def cut51 : ZeroCut :=
  ⟨⟨state51, verifyZeroChunk state51 previous51 packet 8192 before51 check51⟩, ⟨3685, 200, 1383, 1408⟩⟩

theorem firstCut_valid :
    StateValid (39, 6007, 35184372088832, [6007, 113, 103, 43, 1951]) :=
  cut51.certified.proof

end MathFleet.W406.SplitFirstCut
