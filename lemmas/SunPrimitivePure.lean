import lemmas.SunPrimitiveTerminalCertificates

namespace SunPrimitiveTerminals.Pure

open SunPrimitiveTerminalCertificates

private def row00 : Row := ⟨3, 0, [1, 0], [1]⟩
private theorem row00_ok : valid 1 1 1 row00 = true := by decide +kernel
private def row01 : Row := ⟨7, 0, [1, 2, 4], [1, 4, 2]⟩
private theorem row01_ok : valid 1 1 1 row01 = true := by decide +kernel
private def row02 : Row := ⟨8, 1, [1], [1]⟩
private theorem row02_ok : valid 1 1 1 row02 = true := by decide +kernel
private def row03 : Row := ⟨11, 0, [1, 9, 4, 3, 5], [1, 3, 9, 5, 4]⟩
private theorem row03_ok : valid 1 1 1 row03 = true := by decide +kernel
private def row04 : Row := ⟨19, 0, [1, 9, 5, 7, 6, 16, 11, 4, 17], [1, 6, 17, 7, 4, 5, 11, 9, 16]⟩
private theorem row04_ok : valid 1 1 1 row04 = true := by decide +kernel
private def row05 : Row := ⟨21, 1, [1, 9, 18, 15], [1, 4, 16]⟩
private theorem row05_ok : valid 1 1 1 row05 = true := by decide +kernel
private def row06 : Row := ⟨21, 10, [1, 9, 18, 15], [1, 4, 16]⟩
private theorem row06_ok : valid 1 1 1 row06 = true := by decide +kernel
private def row07 : Row := ⟨21, 13, [1, 9, 18, 15], [1, 4, 16]⟩
private theorem row07_ok : valid 1 1 1 row07 = true := by decide +kernel
private def row08 : Row := ⟨23, 0, [1, 9, 12, 16, 6, 8, 3, 4, 13, 2, 18], [1, 2, 4, 8, 16, 9, 18, 13, 3, 6, 12]⟩
private theorem row08_ok : valid 1 1 1 row08 = true := by decide +kernel
private def row09 : Row := ⟨31, 0, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩
private theorem row09_ok : valid 1 1 1 row09 = true := by decide +kernel
private def row10 : Row := ⟨31, 15, [1, 9, 19, 16, 20, 25, 8, 10, 28, 4, 5, 14, 2, 18, 7], [1, 25, 5]⟩
private theorem row10_ok : valid 1 1 1 row10 = true := by decide +kernel
private def row11 : Row := ⟨57, 25, [1, 9, 24, 45, 6, 54, 30, 42, 36, 39], [1, 25, 55, 7, 4, 43, 49, 28, 16]⟩
private theorem row11_ok : valid 1 1 1 row11 = true := by decide +kernel
private def row12 : Row := ⟨57, 34, [1, 9, 24, 45, 6, 54, 30, 42, 36, 39], [1, 25, 55, 7, 4, 43, 49, 28, 16]⟩
private theorem row12_ok : valid 1 1 1 row12 = true := by decide +kernel
private def row13 : Row := ⟨93, 58, [1, 9, 81, 78, 51, 87, 39, 72, 90, 66, 36, 45, 33, 18, 69, 63], [1, 25, 67]⟩
private theorem row13_ok : valid 1 1 1 row13 = true := by decide +kernel
private def row14 : Row := ⟨133, 6, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row14_ok : valid 1 1 1 row14 = true := by decide +kernel
private def row15 : Row := ⟨133, 90, [1, 9, 81, 64, 44, 130, 106, 23, 74], [1, 25, 93, 64, 4, 100, 106, 123, 16]⟩
private theorem row15_ok : valid 1 1 1 row15 = true := by decide +kernel
private def row16 : Row := ⟨217, 68, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row16_ok : valid 1 1 1 row16 = true := by decide +kernel
private def row17 : Row := ⟨217, 200, [1, 9, 81, 78, 51, 25, 8, 72, 214, 190, 191, 200, 64, 142, 193], [1, 25, 191]⟩
private theorem row17_ok : valid 1 1 1 row17 = true := by decide +kernel

private def rows : List Row := [row00, row01, row02, row03, row04, row05, row06, row07, row08, row09, row10, row11, row12, row13, row14, row15, row16, row17]

private theorem checkedRows : rows.all (valid 1 1 1) = true := by
  simp only [rows, List.all_cons, List.all_nil, Bool.true_and, row00_ok, row01_ok, row02_ok, row03_ok, row04_ok, row05_ok, row06_ok, row07_ok, row08_ok, row09_ok, row10_ok, row11_ok, row12_ok, row13_ok, row14_ok, row15_ok, row16_ok, row17_ok]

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
  | 63 => 0x1934000233000049157be
  | _ => 0
private def pair (k : Nat) : Nat × Nat :=
  let v := word (k/16) >>> (14 * (k%16))
  (v%128,(v/128)%128)

private def entry (k : Nat) : Bool :=
  let r := 4*(k+505)+1
  decide (1014 ≤ k) || decide (pairGood r (pair k)) || rows.any (fun w => decide (r%w.m=w.residue))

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

private theorem verified (t : Nat) (ht : t < 64) : block t = true := by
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
  | i+64 => omega

/-- Every smaller normalized residual at this offset shape provides both norm identities. -/
theorem terminal {n b d r : Nat} (hn : SunTerminalInterval.modulus ∣ n)
    (seven : n%8=7) (split : n=1*9^b+1*25^d+1*r) (bound : r<6077) :
    ∃ x y : Nat, r=x^2+y^2 ∧ 2*r=(x+y)^2+(x-y)^2 := by
  have h9 := nineMod b
  have h25 := twentyFiveMod d
  have hm : r%4=1 := by omega
  have hp : ∃ p : Nat × Nat, pairGood r p := by
    by_cases hsmall : r<2021
    · apply below (a:=0) (b:=b) (c:=0) (d:=d) (K:=1) hn _ hm hsmall
      simpa only [offsetForm] using split
    let k := r/4-505
    have hk : k < 1014 := by dsimp [k]; omega
    have form : 4*(k+505)+1=r := by dsimp [k]; omega
    have ht : k/16 < 64 := by omega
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
    let n := 1*9^80+1*25^23+1*6077
    SunTerminalInterval.modulus ∣ n ∧ n%8=7 ∧ ∀ x y : Nat, 1*6077 ≠ x^2+y^2 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact SunPrimitiveFinite.excludesNorm (p:=59) (mask:=156326468341437115) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end SunPrimitiveTerminals.Pure
