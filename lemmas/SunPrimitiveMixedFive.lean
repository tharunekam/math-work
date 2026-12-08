import lemmas.SunPrimitiveTerminalCertificates

namespace SunPrimitiveTerminals.MixedTwentyFive

open SunPrimitiveTerminalCertificates

private def row00 : Row := ⟨3, 0, [1, 0], [1]⟩
private theorem row00_ok : valid 1 4 2 row00 = true := by decide +kernel
private def row01 : Row := ⟨7, 0, [1, 2, 4], [1, 4, 2]⟩
private theorem row01_ok : valid 1 4 2 row01 = true := by decide +kernel
private def row02 : Row := ⟨11, 0, [1, 9, 4, 3, 5], [1, 3, 9, 5, 4]⟩
private theorem row02_ok : valid 1 4 2 row02 = true := by decide +kernel
private def row03 : Row := ⟨19, 0, [1, 9, 5, 7, 6, 16, 11, 4, 17], [1, 6, 17, 7, 4, 5, 11, 9, 16]⟩
private theorem row03_ok : valid 1 4 2 row03 = true := by decide +kernel
private def row04 : Row := ⟨21, 5, [1, 9, 18, 15], [1, 4, 16]⟩
private theorem row04_ok : valid 1 4 2 row04 = true := by decide +kernel
private def row05 : Row := ⟨21, 11, [1, 9, 18, 15], [1, 4, 16]⟩
private theorem row05_ok : valid 1 4 2 row05 = true := by decide +kernel
private def row06 : Row := ⟨21, 17, [1, 9, 18, 15], [1, 4, 16]⟩
private theorem row06_ok : valid 1 4 2 row06 = true := by decide +kernel
private def row07 : Row := ⟨23, 0, [1, 9, 12, 16, 6, 8, 3, 4, 13, 2, 18], [1, 2, 4, 8, 16, 9, 18, 13, 3, 6, 12]⟩
private theorem row07_ok : valid 1 4 2 row07 = true := by decide +kernel
private def row08 : Row := ⟨31, 0, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩
private theorem row08_ok : valid 1 4 2 row08 = true := by decide +kernel
private def row09 : Row := ⟨31, 6, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩
private theorem row09_ok : valid 1 4 2 row09 = true := by decide +kernel
private def row10 : Row := ⟨31, 26, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩
private theorem row10_ok : valid 1 4 2 row10 = true := by decide +kernel
private def row11 : Row := ⟨31, 30, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩
private theorem row11_ok : valid 1 4 2 row11 = true := by decide +kernel
private def row12 : Row := ⟨33, 2, [1, 9, 15, 3, 27, 12], [1, 25, 31, 16, 4]⟩
private theorem row12_ok : valid 1 4 2 row12 = true := by decide +kernel
private def row13 : Row := ⟨33, 5, [1, 9, 15, 3, 27, 12], [1, 25, 31, 16, 4]⟩
private theorem row13_ok : valid 1 4 2 row13 = true := by decide +kernel
private def row14 : Row := ⟨57, 23, [1, 9, 24, 45, 6, 54, 30, 42, 36, 39], [1, 25, 55, 7, 4, 43, 49, 28, 16]⟩
private theorem row14_ok : valid 1 4 2 row14 = true := by decide +kernel
private def row15 : Row := ⟨57, 41, [1, 9, 24, 45, 6, 54, 30, 42, 36, 39], [1, 25, 55, 7, 4, 43, 49, 28, 16]⟩
private theorem row15_ok : valid 1 4 2 row15 = true := by decide +kernel
private def row16 : Row := ⟨69, 17, [1, 9, 12, 39, 6, 54, 3, 27, 36, 48, 18, 24], [1, 25, 4, 31, 16, 55, 64, 13, 49, 52, 58]⟩
private theorem row16_ok : valid 1 4 2 row16 = true := by decide +kernel
private def row17 : Row := ⟨69, 38, [1, 9, 12, 39, 6, 54, 3, 27, 36, 48, 18, 24], [1, 25, 4, 31, 16, 55, 64, 13, 49, 52, 58]⟩
private theorem row17_ok : valid 1 4 2 row17 = true := by decide +kernel
private def row18 : Row := ⟨69, 47, [1, 9, 12, 39, 6, 54, 3, 27, 36, 48, 18, 24], [1, 25, 4, 31, 16, 55, 64, 13, 49, 52, 58]⟩
private theorem row18_ok : valid 1 4 2 row18 = true := by decide +kernel
private def row19 : Row := ⟨93, 8, [1, 9, 81, 78, 51, 87, 39, 72, 90, 66, 36, 45, 33, 18, 69, 63], [1, 25, 67]⟩
private theorem row19_ok : valid 1 4 2 row19 = true := by decide +kernel
private def row20 : Row := ⟨93, 20, [1, 9, 81, 78, 51, 87, 39, 72, 90, 66, 36, 45, 33, 18, 69, 63], [1, 25, 67]⟩
private theorem row20_ok : valid 1 4 2 row20 = true := by decide +kernel
private def row21 : Row := ⟨93, 80, [1, 9, 81, 78, 51, 87, 39, 72, 90, 66, 36, 45, 33, 18, 69, 63], [1, 25, 67]⟩
private theorem row21_ok : valid 1 4 2 row21 = true := by decide +kernel
private def row22 : Row := ⟨133, 8, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row22_ok : valid 1 4 2 row22 = true := by decide +kernel
private def row23 : Row := ⟨133, 39, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row23_ok : valid 1 4 2 row23 = true := by decide +kernel
private def row24 : Row := ⟨133, 40, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row24_ok : valid 1 4 2 row24 = true := by decide +kernel
private def row25 : Row := ⟨133, 41, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row25_ok : valid 1 4 2 row25 = true := by decide +kernel
private def row26 : Row := ⟨133, 62, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row26_ok : valid 1 4 2 row26 = true := by decide +kernel
private def row27 : Row := ⟨133, 108, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row27_ok : valid 1 4 2 row27 = true := by decide +kernel
private def row28 : Row := ⟨133, 113, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row28_ok : valid 1 4 2 row28 = true := by decide +kernel
private def row29 : Row := ⟨133, 118, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row29_ok : valid 1 4 2 row29 = true := by decide +kernel
private def row30 : Row := ⟨133, 125, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row30_ok : valid 1 4 2 row30 = true := by decide +kernel
private def row31 : Row := ⟨217, 2, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row31_ok : valid 1 4 2 row31 = true := by decide +kernel
private def row32 : Row := ⟨217, 82, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row32_ok : valid 1 4 2 row32 = true := by decide +kernel
private def row33 : Row := ⟨217, 85, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row33_ok : valid 1 4 2 row33 = true := by decide +kernel
private def row34 : Row := ⟨217, 134, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row34_ok : valid 1 4 2 row34 = true := by decide +kernel
private def row35 : Row := ⟨217, 142, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row35_ok : valid 1 4 2 row35 = true := by decide +kernel
private def row36 : Row := ⟨217, 200, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row36_ok : valid 1 4 2 row36 = true := by decide +kernel
private def row37 : Row := ⟨341, 153, [1, 9, 81, 47, 82, 56, 163, 103, 245, 159, 67, 262, 312, 80, 38], [1, 25, 284, 280, 180, 67, 311, 273, 5, 125, 56, 36, 218, 335, 191]⟩
private theorem row37_ok : valid 1 4 2 row37 = true := by decide +kernel
private def row38 : Row := ⟨2387, 1802, [1, 9, 81, 729, 1787, 1761, 1527, 1808, 1950, 841, 408, 1285, 2017, 1444, 1061], [1, 25, 625, 1303, 1544, 408, 652, 1978, 1710, 2171, 1761, 1059, 218, 676, 191]⟩
private theorem row38_ok : valid 1 4 2 row38 = true := by decide +kernel
private def row39 : Row := ⟨2387, 2235, [1, 9, 81, 729, 1787, 1761, 1527, 1808, 1950, 841, 408, 1285, 2017, 1444, 1061], [1, 25, 625, 1303, 1544, 408, 652, 1978, 1710, 2171, 1761, 1059, 218, 676, 191]⟩
private theorem row39_ok : valid 1 4 2 row39 = true := by decide +kernel

private def rows : List Row := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17, row18, row19, row20, row21, row22, row23, row24, row25, row26, row27, row28, row29, row30, row31, row32, row33, row34, row35, row36, row37, row38, row39]

private theorem checkedRows : rows.all (valid 1 4 2) = true := by
  simp only [rows, List.all_cons, List.all_nil, Bool.true_and, row00_ok, row01_ok, row02_ok, row03_ok, row04_ok, row05_ok, row06_ok, row07_ok, row08_ok, row09_ok, row10_ok, row11_ok, row12_ok, row13_ok, row14_ok, row15_ok, row16_ok, row17_ok, row18_ok, row19_ok, row20_ok, row21_ok, row22_ok, row23_ok, row24_ok, row25_ok, row26_ok, row27_ok, row28_ok, row29_ok, row30_ok, row31_ok, row32_ok, row33_ok, row34_ok, row35_ok, row36_ok, row37_ok, row38_ok, row39_ok]

private def word : Nat → Nat
  | 0 => 0x28a40000000ca6000032d16b08aa000072b08b4000000012d00b4000
  | 1 => 0x2ae3a900002ea01ae00000ae40840001ab0000309c00010b4000
  | 2 => 0xbcaaa00004ae00000000000000000092b18b43ae1eb00003894000
  | 3 => 0x10bcf25000000030a400028ac32f00005ae000000008bc72d000012f
  | 4 => 0xb2b0ac0000000000006c052f02c000026b0baa00006ae20b4000
  | 5 => 0xc40004094caa12c11232ab000000000000000d290ec092d00007ae
  | 6 => 0x10c4000000000000000003aa0331000000016c0f2708c40000000131
  | 7 => 0x1ec02b2469000000001b200000b20000daa000000000009ae1ac0000
  | 8 => 0x22c000000004b20000000000000032b0aae00003b218c4000000092f
  | 9 => 0x20c40000000bae000033338ac00000005b208cc00028bc13300cc731
  | 10 => 0x6d000002d05330000b2f42a0000000112700006b210cc000
  | 11 => 0x12d00003ab0000000000000000000ed0f2b18cccae00000000ad07b2
  | 12 => 0x33500011292ec000008d4000489c13500d400028c473300008b2
  | 13 => 0x53500000003eb00000000b31000000010d400000009b220cd0aa
  | 14 => 0x30c40004aa03b60000eae18d400000002b600000001ed01b600000b6
  | 15 => 0x8dc5b636c013700dc0000000000000073528cc4b622d11aa0000000
  | 16 => 0x10dc6b60000d31000000020d4337000000040b4000
  | 17 => 0x18dc0000ae0000000000006e07b602e093500005374ea00000000f2f
  | 18 => 0x2ed0db2000073712e000028d48b6000000000000000ee112d30cc000
  | 19 => 0xb35000033920dc9b6000000008e400016e013900e40000000000
  | 20 => 0x1ee0ab600005390000eb2000000032d000048b400010e40001ae0f31
  | 21 => 0x22e000000003ba0000000000000018e42ba30d400000001ba00000ba
  | 22 => 0x13b00ec000000132d0000fb24eb000050ac4ba000000036d0000
  | 23 => 0x10eccb600006ba46c0000000033b0000b3720e4f3308ec000
  | 24 => 0x52b152b06f000002f000038d47ba000053b2ae093900000000001131
  | 25 => 0x12f073b4ac00002ee000000008ba0ef0db600013ae00000000af0000
  | 26 => 0x8f4b39000013d00f40000000f350000d3748c40000000000
  | 27 => 0x38dc93b00014ae42d152d10f400000000001af000032e033d0000000
  | 28 => 0x2be18f400000001be00000be000000040d40001ef053d0000000
  | 29 => 0x46d04be000073d0000000000000048cc3be22f000028ecfb6
  | 30 => 0x50c40000000cba08fc00020f413f00fc5be26f000000000000000000
  | 31 => 0x30ec00040dc93d2af000010fc00000013b200006be000033f
  | 32 => 0x2ef00000b0000018fc00007000000300dba000000000000004ad053f
  | 33 => 0x11371300000000073f0000d3b56c0f390f011b600008be
  | 34 => 0x13350000000090400000001410104000170000000009be50cc000
  | 35 => 0x1f000000000000000000030f493f1104abe000000040e40001b00341
  | 36 => 0x23002c20000bbe19041c246e00c200015b2000000058c400036f0541
  | 37 => 0x3af04c200000000000741000000050d43c20000d3d0000000
  | 38 => 0x5ec0000090c0000000143010c00021045c20000cbe00000002700b3f
  | 39 => 0xdbe00000003ef0000110c94130fc0002b0000000003430001731
  | 40 => 0x113b07100000310f3d0000000000000000014b6000054300007c2
  | 41 => 0x1310000000133942f074300000000f1000000000004ee00000b108c2
  | 42 => 0x145011400038fc000171000000012ba5ad000033009c20000b41
  | 43 => 0x111400052e09430000fbe31043451b1153700000000914000
  | 44 => 0x290cbc2000113d0000f3f000054500000001f100000000000
  | 45 => 0x58dc74500003c600016b63b010be00002c6000000023101c619140c6
  | 46 => 0x5c621155393904000000000040fc00027104c60000b434af0000
  | 47 => 0x94550ec34700006c62b10000091c0000000147011c0000000000
  | 48 => 0x2f100000000547000000000007c64ef000060d4000111d9330000000
  | 49 => 0x12be0b200000000ec207208c6032000000000000000d432914000
  | 50 => 0x52f0000390c00013209c600000003310b4500007470f200000000000
  | 51 => 0x924ac6311414901240004700fc200019351720000211c0000000000
  | 52 => 0x1f2000000000001124f4300011410000000000034900000001b20000
  | 53 => 0x19240003b10000000000056f10c2291cd450000549000000058ed33f
  | 54 => 0x62e000000003ca49059b6410c00000002ca000000000001ca00000ca
  | 55 => 0x5ca000000021251c200017ba50fc00000004ca60e40002720000
  | 56 => 0x34b58f494900006ca092c000000014b012c000311c0000000000
  | 57 => 0x292454b0000d472f2000000007ca00015be112c00000000000001341
  | 58 => 0x7300000330000192c8ca000000000019390000ec666e153f
  | 59 => 0x1330000471000000009ca00000000f3074b0000b4933200000b30000
  | 60 => 0xaca3720000312400017300000000000212d3c200016be0000fc6
  | 61 => 0x193b0000000000034d000000068e494b0934f47000014d0134000
  | 62 => 0x14c2000054d292c00000000000000bca1f3000011350c6
  | 63 => 0x39242ce0000cca00001ce510c0ce00000001934000233000049157be
  | 64 => 0x1aba00004ce590400000000003f2000027303ce000074d5b00000
  | 65 => 0x13c0000000f49000193d2b3000000005ce312d14700000002134000
  | 66 => 0x113cd4b00000000000000000034f43212c60000000093c6ce000014f
  | 67 => 0x51140004124000000054f491c00029340000000eca00007ce
  | 68 => 0xb413c60000b4d07400000341b3b0001bba193d6c200008ce
  | 69 => 0x213c00000011491340000571193f000000000000000f409ce000074f
  | 70 => 0x1440004b20000000000000000006104ace174000000000003134000
  | 71 => 0x11440003b30bce0000d4d0000351000000000014c609440001b40151
  | 72 => 0x2340000000000068fc00000005510001abe412c000293db3d0000000
  | 73 => 0x2d200000003f301d200000d200000003934cce19451ca5914000
  | 74 => 0x2144dce00004d20000000610c000000114b00003d200000002740751
  | 75 => 0x17450001bbe433000070f400072f05d22b400005f10f4d0000000
  | 76 => 0x2f40353492cd4f0000000094c0000000153014c951
  | 77 => 0x47313ca00005530000000591c000000000029459c2114c7d2
  | 78 => 0x134b075000003500000000b510000000194c000334000000008d2
  | 79 => 0x135000037400006f0000000017c60f50000000154900007530b50000
  | 80 => 0x690c000000000017510ce0000ad200014ca0000000214cf4f
  | 81 => 0x413c3550000bd200000000954d510000155015400000009535b20000
  | 82 => 0x55578f400000011ce00018c64f3000011540001f500000000000
  | 83 => 0x5f2154b0001bc20000b5319540003f400000000cd223500000001d3f
  | 84 => 0x5330dd200003d600000006b1000000002d6275000000001d600000d6
  | 85 => 0x5d6000000000016ca2b50000434000021544d60000000314cf51
  | 86 => 0x95c0007700157015c6d6592c00000009550001947493c0005134000
  | 87 => 0x6f100000000000115c00029547d60000000000035700000000001d41
  | 88 => 0x195cb550000000000154d00008d63351b45394c55700000000000000
  | 89 => 0xb6075700009d60760000036174b000000000000000001151
  | 90 => 0x513cad6000194913600007b010d2000000031540000f60f533750000
  | 91 => 0xd553b50957000000000018ca731000017600004945d430000000
  | 92 => 0x1f60000000035900011d2000000009655ce612c15901640001b60000
  | 93 => 0x236000000005593f50000395535100000006b2000011640000000000
  | 94 => 0x12d2790c00053419ca0001f4119640000000b5700011530000000
  | 95 => 0x2da000075900001da27600da
  | _ => 0
private def pair (k : Nat) : Nat × Nat :=
  let v := word (k/16) >>> (14 * (k%16))
  (v%128,(v/128)%128)

private def entry (k : Nat) : Bool :=
  let r := 4*(k+505)+1
  decide (1529 ≤ k) || decide (pairGood r (pair k)) || rows.any (fun w => decide (r%w.m=w.residue))

private def block (t : Nat) : Bool := (List.range 16).all (fun j => entry (16*t+j))

private theorem block00 : block 0 = true := by decide +kernel
private theorem block01 : block 1 = true := by decide +kernel
private theorem block02 : block 2 = true := by decide +kernel
private theorem block03 : block 3 = true := by decide +kernel
private theorem block04 : block 4 = true := by decide +kernel
private theorem block05 : block 5 = true := by decide +kernel
private theorem block06 : block 6 = true := by decide +kernel
private theorem block07 : block 7 = true := by decide +kernel
private theorem block08 : block 8 = true := by decide +kernel
private theorem block09 : block 9 = true := by decide +kernel
private theorem block10 : block 10 = true := by decide +kernel
private theorem block11 : block 11 = true := by decide +kernel
private theorem block12 : block 12 = true := by decide +kernel
private theorem block13 : block 13 = true := by decide +kernel
private theorem block14 : block 14 = true := by decide +kernel
private theorem block15 : block 15 = true := by decide +kernel
private theorem block16 : block 16 = true := by decide +kernel
private theorem block17 : block 17 = true := by decide +kernel
private theorem block18 : block 18 = true := by decide +kernel
private theorem block19 : block 19 = true := by decide +kernel
private theorem block20 : block 20 = true := by decide +kernel
private theorem block21 : block 21 = true := by decide +kernel
private theorem block22 : block 22 = true := by decide +kernel
private theorem block23 : block 23 = true := by decide +kernel
private theorem block24 : block 24 = true := by decide +kernel
private theorem block25 : block 25 = true := by decide +kernel
private theorem block26 : block 26 = true := by decide +kernel
private theorem block27 : block 27 = true := by decide +kernel
private theorem block28 : block 28 = true := by decide +kernel
private theorem block29 : block 29 = true := by decide +kernel
private theorem block30 : block 30 = true := by decide +kernel
private theorem block31 : block 31 = true := by decide +kernel
private theorem block32 : block 32 = true := by decide +kernel
private theorem block33 : block 33 = true := by decide +kernel
private theorem block34 : block 34 = true := by decide +kernel
private theorem block35 : block 35 = true := by decide +kernel
private theorem block36 : block 36 = true := by decide +kernel
private theorem block37 : block 37 = true := by decide +kernel
private theorem block38 : block 38 = true := by decide +kernel
private theorem block39 : block 39 = true := by decide +kernel
private theorem block40 : block 40 = true := by decide +kernel
private theorem block41 : block 41 = true := by decide +kernel
private theorem block42 : block 42 = true := by decide +kernel
private theorem block43 : block 43 = true := by decide +kernel
private theorem block44 : block 44 = true := by decide +kernel
private theorem block45 : block 45 = true := by decide +kernel
private theorem block46 : block 46 = true := by decide +kernel
private theorem block47 : block 47 = true := by decide +kernel
private theorem block48 : block 48 = true := by decide +kernel
private theorem block49 : block 49 = true := by decide +kernel
private theorem block50 : block 50 = true := by decide +kernel
private theorem block51 : block 51 = true := by decide +kernel
private theorem block52 : block 52 = true := by decide +kernel
private theorem block53 : block 53 = true := by decide +kernel
private theorem block54 : block 54 = true := by decide +kernel
private theorem block55 : block 55 = true := by decide +kernel
private theorem block56 : block 56 = true := by decide +kernel
private theorem block57 : block 57 = true := by decide +kernel
private theorem block58 : block 58 = true := by decide +kernel
private theorem block59 : block 59 = true := by decide +kernel
private theorem block60 : block 60 = true := by decide +kernel
private theorem block61 : block 61 = true := by decide +kernel
private theorem block62 : block 62 = true := by decide +kernel
private theorem block63 : block 63 = true := by decide +kernel
private theorem block64 : block 64 = true := by decide +kernel
private theorem block65 : block 65 = true := by decide +kernel
private theorem block66 : block 66 = true := by decide +kernel
private theorem block67 : block 67 = true := by decide +kernel
private theorem block68 : block 68 = true := by decide +kernel
private theorem block69 : block 69 = true := by decide +kernel
private theorem block70 : block 70 = true := by decide +kernel
private theorem block71 : block 71 = true := by decide +kernel
private theorem block72 : block 72 = true := by decide +kernel
private theorem block73 : block 73 = true := by decide +kernel
private theorem block74 : block 74 = true := by decide +kernel
private theorem block75 : block 75 = true := by decide +kernel
private theorem block76 : block 76 = true := by decide +kernel
private theorem block77 : block 77 = true := by decide +kernel
private theorem block78 : block 78 = true := by decide +kernel
private theorem block79 : block 79 = true := by decide +kernel
private theorem block80 : block 80 = true := by decide +kernel
private theorem block81 : block 81 = true := by decide +kernel
private theorem block82 : block 82 = true := by decide +kernel
private theorem block83 : block 83 = true := by decide +kernel
private theorem block84 : block 84 = true := by decide +kernel
private theorem block85 : block 85 = true := by decide +kernel
private theorem block86 : block 86 = true := by decide +kernel
private theorem block87 : block 87 = true := by decide +kernel
private theorem block88 : block 88 = true := by decide +kernel
private theorem block89 : block 89 = true := by decide +kernel
private theorem block90 : block 90 = true := by decide +kernel
private theorem block91 : block 91 = true := by decide +kernel
private theorem block92 : block 92 = true := by decide +kernel
private theorem block93 : block 93 = true := by decide +kernel
private theorem block94 : block 94 = true := by decide +kernel
private theorem block95 : block 95 = true := by decide +kernel

private theorem verified (t : Nat) (ht : t < 96) : block t = true := by
  match t with
  | 0 => exact block00
  | 1 => exact block01
  | 2 => exact block02
  | 3 => exact block03
  | 4 => exact block04
  | 5 => exact block05
  | 6 => exact block06
  | 7 => exact block07
  | 8 => exact block08
  | 9 => exact block09
  | 10 => exact block10
  | 11 => exact block11
  | 12 => exact block12
  | 13 => exact block13
  | 14 => exact block14
  | 15 => exact block15
  | 16 => exact block16
  | 17 => exact block17
  | 18 => exact block18
  | 19 => exact block19
  | 20 => exact block20
  | 21 => exact block21
  | 22 => exact block22
  | 23 => exact block23
  | 24 => exact block24
  | 25 => exact block25
  | 26 => exact block26
  | 27 => exact block27
  | 28 => exact block28
  | 29 => exact block29
  | 30 => exact block30
  | 31 => exact block31
  | 32 => exact block32
  | 33 => exact block33
  | 34 => exact block34
  | 35 => exact block35
  | 36 => exact block36
  | 37 => exact block37
  | 38 => exact block38
  | 39 => exact block39
  | 40 => exact block40
  | 41 => exact block41
  | 42 => exact block42
  | 43 => exact block43
  | 44 => exact block44
  | 45 => exact block45
  | 46 => exact block46
  | 47 => exact block47
  | 48 => exact block48
  | 49 => exact block49
  | 50 => exact block50
  | 51 => exact block51
  | 52 => exact block52
  | 53 => exact block53
  | 54 => exact block54
  | 55 => exact block55
  | 56 => exact block56
  | 57 => exact block57
  | 58 => exact block58
  | 59 => exact block59
  | 60 => exact block60
  | 61 => exact block61
  | 62 => exact block62
  | 63 => exact block63
  | 64 => exact block64
  | 65 => exact block65
  | 66 => exact block66
  | 67 => exact block67
  | 68 => exact block68
  | 69 => exact block69
  | 70 => exact block70
  | 71 => exact block71
  | 72 => exact block72
  | 73 => exact block73
  | 74 => exact block74
  | 75 => exact block75
  | 76 => exact block76
  | 77 => exact block77
  | 78 => exact block78
  | 79 => exact block79
  | 80 => exact block80
  | 81 => exact block81
  | 82 => exact block82
  | 83 => exact block83
  | 84 => exact block84
  | 85 => exact block85
  | 86 => exact block86
  | 87 => exact block87
  | 88 => exact block88
  | 89 => exact block89
  | 90 => exact block90
  | 91 => exact block91
  | 92 => exact block92
  | 93 => exact block93
  | 94 => exact block94
  | 95 => exact block95
  | i+96 => omega

/-- Every smaller normalized residual at this offset shape provides both norm identities. -/
theorem terminal {n b d r : Nat} (hn : SunTerminalInterval.modulus ∣ n)
    (seven : n%8=7) (split : n=1*9^b+4*25^d+2*r) (bound : r<8137) :
    ∃ x y : Nat, r=x^2+y^2 ∧ 2*r=(x+y)^2+(x-y)^2 := by
  have h9 := nineMod b
  have h25 := twentyFiveMod d
  have hm : r%4=1 := by omega
  have hp : ∃ p : Nat × Nat, pairGood r p := by
    by_cases hsmall : r<2021
    · apply below (a:=0) (b:=b) (c:=1) (d:=d) (K:=2) hn _ hm hsmall
      simpa only [offsetForm] using split
    let k := r/4-505
    have hk : k < 1529 := by dsimp [k]; omega
    have form : 4*(k+505)+1=r := by dsimp [k]; omega
    have ht : k/16 < 96 := by omega
    have good := List.all_eq_true.mp (verified (k/16) ht) (k%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    change entry (16*(k/16)+k%16) = true at good
    rw [show 16*(k/16)+k%16=k by omega] at good
    have blocked := noRow rows hn seven split checkedRows
    unfold entry at good
    simp only [form, blocked, Bool.or_false] at good
    exact ⟨pair k,by simpa [Nat.not_le.mpr hk] using good⟩
  obtain ⟨⟨x,y⟩,h⟩ := hp
  exact ⟨x,y,h⟩

set_option exponentiation.threshold 512 in
/-- The first failing residual occurs for an actual input in the seven-mod-eight stratum. -/
theorem endpoint :
    let n := 1*9^128+4*25^117+2*8137
    SunTerminalInterval.modulus ∣ n ∧ n%8=7 ∧ ∀ x y : Nat, 2*8137 ≠ x^2+y^2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact SunPrimitiveFinite.excludesNorm (p:=79) (mask:=89932533647391829339959) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SunPrimitiveTerminals.MixedTwentyFive
