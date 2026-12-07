import PrimeBitmap
import EdgeBlock00
import EdgeBlock01
import EdgeBlock02
import EdgeBlock03
import EdgeBlock04
import EdgeBlock05
import EdgeBlock06
import EdgeBlock07
import EdgeBlock08
import EdgeBlock09
import EdgeBlock10
import EdgeBlock11
import EdgeBlock12
import EdgeBlock13
import EdgeBlock14
import EdgeBlock15
import EdgeBlock16
import EdgeBlock17
import EdgeBlock18
import EdgeBlock19
import EdgeBlock20
import EdgeBlock21
import EdgeBlock22
import EdgeBlock23
import EdgeBlock24
namespace A257926Finite.ByteData
open Legendre
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem ac1024_2048 : allOK edgeOK 2048 1024 = true := joinOK 1024 1024 1024 chunk01 chunk02
private theorem ac0_3072 : allOK edgeOK 3072 0 = true := joinOK 1024 2048 0 chunk00 ac1024_2048
private theorem ac4096_2048 : allOK edgeOK 2048 4096 = true := joinOK 1024 1024 4096 chunk04 chunk05
private theorem ac3072_3072 : allOK edgeOK 3072 3072 = true := joinOK 1024 2048 3072 chunk03 ac4096_2048
private theorem ac0_6144 : allOK edgeOK 6144 0 = true := joinOK 3072 3072 0 ac0_3072 ac3072_3072
private theorem ac7168_2048 : allOK edgeOK 2048 7168 = true := joinOK 1024 1024 7168 chunk07 chunk08
private theorem ac6144_3072 : allOK edgeOK 3072 6144 = true := joinOK 1024 2048 6144 chunk06 ac7168_2048
private theorem ac10240_2048 : allOK edgeOK 2048 10240 = true := joinOK 1024 1024 10240 chunk10 chunk11
private theorem ac9216_3072 : allOK edgeOK 3072 9216 = true := joinOK 1024 2048 9216 chunk09 ac10240_2048
private theorem ac6144_6144 : allOK edgeOK 6144 6144 = true := joinOK 3072 3072 6144 ac6144_3072 ac9216_3072
private theorem ac0_12288 : allOK edgeOK 12288 0 = true := joinOK 6144 6144 0 ac0_6144 ac6144_6144
private theorem ac13312_2048 : allOK edgeOK 2048 13312 = true := joinOK 1024 1024 13312 chunk13 chunk14
private theorem ac12288_3072 : allOK edgeOK 3072 12288 = true := joinOK 1024 2048 12288 chunk12 ac13312_2048
private theorem ac16384_2048 : allOK edgeOK 2048 16384 = true := joinOK 1024 1024 16384 chunk16 chunk17
private theorem ac15360_3072 : allOK edgeOK 3072 15360 = true := joinOK 1024 2048 15360 chunk15 ac16384_2048
private theorem ac12288_6144 : allOK edgeOK 6144 12288 = true := joinOK 3072 3072 12288 ac12288_3072 ac15360_3072
private theorem ac19456_2048 : allOK edgeOK 2048 19456 = true := joinOK 1024 1024 19456 chunk19 chunk20
private theorem ac18432_3072 : allOK edgeOK 3072 18432 = true := joinOK 1024 2048 18432 chunk18 ac19456_2048
private theorem ac21504_2048 : allOK edgeOK 2048 21504 = true := joinOK 1024 1024 21504 chunk21 chunk22
private theorem ac23552_1448 : allOK edgeOK 1448 23552 = true := joinOK 1024 424 23552 chunk23 chunk24
private theorem ac21504_3496 : allOK edgeOK 3496 21504 = true := joinOK 2048 1448 21504 ac21504_2048 ac23552_1448
private theorem ac18432_6568 : allOK edgeOK 6568 18432 = true := joinOK 3072 3496 18432 ac18432_3072 ac21504_3496
private theorem ac12288_12712 : allOK edgeOK 12712 12288 = true := joinOK 6144 6568 12288 ac12288_6144 ac18432_6568
private theorem ac0_25000 : allOK edgeOK 25000 0 = true := joinOK 12288 12712 0 ac0_12288 ac12288_12712
private theorem edges (q : ℕ) (hq : q < 25000) : base (q+1) = base q + BytePrefix.pop (BytePrefix.byteAt bits q) :=
  of_decide_eq_true (getOK 25000 0 q (Nat.zero_le _) (by omega) ac0_25000)
private theorem verified_bits : bits = BitSieve.primeBits := by decide +kernel
end A257926Finite.ByteData
namespace A257926Finite
abbrev primePrefix := ByteData.primePrefix
theorem primePrefix_correct {n : ℕ} (h : n ≤ 200000) : Nat.count Nat.Prime n = primePrefix n :=
  BytePrefix.count_eq (base := ByteData.base) (bits := ByteData.bits) (by decide)
    ByteData.edges (fun i hi => by simpa only [ByteData.verified_bits] using BitSieve.primeBits_correct i hi) h
end A257926Finite
