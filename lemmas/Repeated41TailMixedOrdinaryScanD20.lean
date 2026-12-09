import Repeated41Tail1913Certificates

/-! Exact modular checks for possible ordinary primes at the mixed index.
There are 12000 positive steps, grouped into blocks of 100. -/

namespace Repeated41TailMixedOrdinaryScanD20
open Repeated41Tail1913Certificates

set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option exponentiation.threshold 7100000

private def m := 2657*2659
private def checked (k : Nat) : Bool :=
  let q := 12*m*k+1
  powLoop q 4 24 m != q-1
private def scan (off : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checked (off+n+1) && scan off n

private theorem scan_sound (off count i : Nat) (ok : scan off count = true)
    (hi : i < count) : checked (off+i+1) = true := by
  induction count with
  | zero => omega
  | succ n ih =>
    simp only [scan, Bool.and_eq_true] at ok
    by_cases eq : i = n
    · simpa [eq] using ok.1
    · exact ih ok.2 (by omega)

private theorem b0 : scan (100*0) 100 = true := by rfl
private theorem b1 : scan (100*1) 100 = true := by rfl
private theorem b2 : scan (100*2) 100 = true := by rfl
private theorem b3 : scan (100*3) 100 = true := by rfl
private theorem b4 : scan (100*4) 100 = true := by rfl
private theorem b5 : scan (100*5) 100 = true := by rfl
private theorem b6 : scan (100*6) 100 = true := by rfl
private theorem b7 : scan (100*7) 100 = true := by rfl
private theorem b8 : scan (100*8) 100 = true := by rfl
private theorem b9 : scan (100*9) 100 = true := by rfl
private theorem b10 : scan (100*10) 100 = true := by rfl
private theorem b11 : scan (100*11) 100 = true := by rfl
private theorem b12 : scan (100*12) 100 = true := by rfl
private theorem b13 : scan (100*13) 100 = true := by rfl
private theorem b14 : scan (100*14) 100 = true := by rfl
private theorem b15 : scan (100*15) 100 = true := by rfl
private theorem b16 : scan (100*16) 100 = true := by rfl
private theorem b17 : scan (100*17) 100 = true := by rfl
private theorem b18 : scan (100*18) 100 = true := by rfl
private theorem b19 : scan (100*19) 100 = true := by rfl
private theorem b20 : scan (100*20) 100 = true := by rfl
private theorem b21 : scan (100*21) 100 = true := by rfl
private theorem b22 : scan (100*22) 100 = true := by rfl
private theorem b23 : scan (100*23) 100 = true := by rfl
private theorem b24 : scan (100*24) 100 = true := by rfl
private theorem b25 : scan (100*25) 100 = true := by rfl
private theorem b26 : scan (100*26) 100 = true := by rfl
private theorem b27 : scan (100*27) 100 = true := by rfl
private theorem b28 : scan (100*28) 100 = true := by rfl
private theorem b29 : scan (100*29) 100 = true := by rfl
private theorem b30 : scan (100*30) 100 = true := by rfl
private theorem b31 : scan (100*31) 100 = true := by rfl
private theorem b32 : scan (100*32) 100 = true := by rfl
private theorem b33 : scan (100*33) 100 = true := by rfl
private theorem b34 : scan (100*34) 100 = true := by rfl
private theorem b35 : scan (100*35) 100 = true := by rfl
private theorem b36 : scan (100*36) 100 = true := by rfl
private theorem b37 : scan (100*37) 100 = true := by rfl
private theorem b38 : scan (100*38) 100 = true := by rfl
private theorem b39 : scan (100*39) 100 = true := by rfl
private theorem b40 : scan (100*40) 100 = true := by rfl
private theorem b41 : scan (100*41) 100 = true := by rfl
private theorem b42 : scan (100*42) 100 = true := by rfl
private theorem b43 : scan (100*43) 100 = true := by rfl
private theorem b44 : scan (100*44) 100 = true := by rfl
private theorem b45 : scan (100*45) 100 = true := by rfl
private theorem b46 : scan (100*46) 100 = true := by rfl
private theorem b47 : scan (100*47) 100 = true := by rfl
private theorem b48 : scan (100*48) 100 = true := by rfl
private theorem b49 : scan (100*49) 100 = true := by rfl
private theorem b50 : scan (100*50) 100 = true := by rfl
private theorem b51 : scan (100*51) 100 = true := by rfl
private theorem b52 : scan (100*52) 100 = true := by rfl
private theorem b53 : scan (100*53) 100 = true := by rfl
private theorem b54 : scan (100*54) 100 = true := by rfl
private theorem b55 : scan (100*55) 100 = true := by rfl
private theorem b56 : scan (100*56) 100 = true := by rfl
private theorem b57 : scan (100*57) 100 = true := by rfl
private theorem b58 : scan (100*58) 100 = true := by rfl
private theorem b59 : scan (100*59) 100 = true := by rfl
private theorem b60 : scan (100*60) 100 = true := by rfl
private theorem b61 : scan (100*61) 100 = true := by rfl
private theorem b62 : scan (100*62) 100 = true := by rfl
private theorem b63 : scan (100*63) 100 = true := by rfl
private theorem b64 : scan (100*64) 100 = true := by rfl
private theorem b65 : scan (100*65) 100 = true := by rfl
private theorem b66 : scan (100*66) 100 = true := by rfl
private theorem b67 : scan (100*67) 100 = true := by rfl
private theorem b68 : scan (100*68) 100 = true := by rfl
private theorem b69 : scan (100*69) 100 = true := by rfl
private theorem b70 : scan (100*70) 100 = true := by rfl
private theorem b71 : scan (100*71) 100 = true := by rfl
private theorem b72 : scan (100*72) 100 = true := by rfl
private theorem b73 : scan (100*73) 100 = true := by rfl
private theorem b74 : scan (100*74) 100 = true := by rfl
private theorem b75 : scan (100*75) 100 = true := by rfl
private theorem b76 : scan (100*76) 100 = true := by rfl
private theorem b77 : scan (100*77) 100 = true := by rfl
private theorem b78 : scan (100*78) 100 = true := by rfl
private theorem b79 : scan (100*79) 100 = true := by rfl
private theorem b80 : scan (100*80) 100 = true := by rfl
private theorem b81 : scan (100*81) 100 = true := by rfl
private theorem b82 : scan (100*82) 100 = true := by rfl
private theorem b83 : scan (100*83) 100 = true := by rfl
private theorem b84 : scan (100*84) 100 = true := by rfl
private theorem b85 : scan (100*85) 100 = true := by rfl
private theorem b86 : scan (100*86) 100 = true := by rfl
private theorem b87 : scan (100*87) 100 = true := by rfl
private theorem b88 : scan (100*88) 100 = true := by rfl
private theorem b89 : scan (100*89) 100 = true := by rfl
private theorem b90 : scan (100*90) 100 = true := by rfl
private theorem b91 : scan (100*91) 100 = true := by rfl
private theorem b92 : scan (100*92) 100 = true := by rfl
private theorem b93 : scan (100*93) 100 = true := by rfl
private theorem b94 : scan (100*94) 100 = true := by rfl
private theorem b95 : scan (100*95) 100 = true := by rfl
private theorem b96 : scan (100*96) 100 = true := by rfl
private theorem b97 : scan (100*97) 100 = true := by rfl
private theorem b98 : scan (100*98) 100 = true := by rfl
private theorem b99 : scan (100*99) 100 = true := by rfl
private theorem b100 : scan (100*100) 100 = true := by rfl
private theorem b101 : scan (100*101) 100 = true := by rfl
private theorem b102 : scan (100*102) 100 = true := by rfl
private theorem b103 : scan (100*103) 100 = true := by rfl
private theorem b104 : scan (100*104) 100 = true := by rfl
private theorem b105 : scan (100*105) 100 = true := by rfl
private theorem b106 : scan (100*106) 100 = true := by rfl
private theorem b107 : scan (100*107) 100 = true := by rfl
private theorem b108 : scan (100*108) 100 = true := by rfl
private theorem b109 : scan (100*109) 100 = true := by rfl
private theorem b110 : scan (100*110) 100 = true := by rfl
private theorem b111 : scan (100*111) 100 = true := by rfl
private theorem b112 : scan (100*112) 100 = true := by rfl
private theorem b113 : scan (100*113) 100 = true := by rfl
private theorem b114 : scan (100*114) 100 = true := by rfl
private theorem b115 : scan (100*115) 100 = true := by rfl
private theorem b116 : scan (100*116) 100 = true := by rfl
private theorem b117 : scan (100*117) 100 = true := by rfl
private theorem b118 : scan (100*118) 100 = true := by rfl
private theorem b119 : scan (100*119) 100 = true := by rfl

private theorem blocks : ∀ b, b < 120 → scan (100*b) 100 = true
  | 0, _ => b0
  | 1, _ => b1
  | 2, _ => b2
  | 3, _ => b3
  | 4, _ => b4
  | 5, _ => b5
  | 6, _ => b6
  | 7, _ => b7
  | 8, _ => b8
  | 9, _ => b9
  | 10, _ => b10
  | 11, _ => b11
  | 12, _ => b12
  | 13, _ => b13
  | 14, _ => b14
  | 15, _ => b15
  | 16, _ => b16
  | 17, _ => b17
  | 18, _ => b18
  | 19, _ => b19
  | 20, _ => b20
  | 21, _ => b21
  | 22, _ => b22
  | 23, _ => b23
  | 24, _ => b24
  | 25, _ => b25
  | 26, _ => b26
  | 27, _ => b27
  | 28, _ => b28
  | 29, _ => b29
  | 30, _ => b30
  | 31, _ => b31
  | 32, _ => b32
  | 33, _ => b33
  | 34, _ => b34
  | 35, _ => b35
  | 36, _ => b36
  | 37, _ => b37
  | 38, _ => b38
  | 39, _ => b39
  | 40, _ => b40
  | 41, _ => b41
  | 42, _ => b42
  | 43, _ => b43
  | 44, _ => b44
  | 45, _ => b45
  | 46, _ => b46
  | 47, _ => b47
  | 48, _ => b48
  | 49, _ => b49
  | 50, _ => b50
  | 51, _ => b51
  | 52, _ => b52
  | 53, _ => b53
  | 54, _ => b54
  | 55, _ => b55
  | 56, _ => b56
  | 57, _ => b57
  | 58, _ => b58
  | 59, _ => b59
  | 60, _ => b60
  | 61, _ => b61
  | 62, _ => b62
  | 63, _ => b63
  | 64, _ => b64
  | 65, _ => b65
  | 66, _ => b66
  | 67, _ => b67
  | 68, _ => b68
  | 69, _ => b69
  | 70, _ => b70
  | 71, _ => b71
  | 72, _ => b72
  | 73, _ => b73
  | 74, _ => b74
  | 75, _ => b75
  | 76, _ => b76
  | 77, _ => b77
  | 78, _ => b78
  | 79, _ => b79
  | 80, _ => b80
  | 81, _ => b81
  | 82, _ => b82
  | 83, _ => b83
  | 84, _ => b84
  | 85, _ => b85
  | 86, _ => b86
  | 87, _ => b87
  | 88, _ => b88
  | 89, _ => b89
  | 90, _ => b90
  | 91, _ => b91
  | 92, _ => b92
  | 93, _ => b93
  | 94, _ => b94
  | 95, _ => b95
  | 96, _ => b96
  | 97, _ => b97
  | 98, _ => b98
  | 99, _ => b99
  | 100, _ => b100
  | 101, _ => b101
  | 102, _ => b102
  | 103, _ => b103
  | 104, _ => b104
  | 105, _ => b105
  | 106, _ => b106
  | 107, _ => b107
  | 108, _ => b108
  | 109, _ => b109
  | 110, _ => b110
  | 111, _ => b111
  | 112, _ => b112
  | 113, _ => b113
  | 114, _ => b114
  | 115, _ => b115
  | 116, _ => b116
  | 117, _ => b117
  | 118, _ => b118
  | 119, _ => b119
  | b+120, h => by omega

/-- The first 12000 positive candidate ordinary-prime steps are excluded. -/
theorem no_small_step {k : Nat} (pos : 1 ≤ k) (bound : k ≤ 12000) :
    ¬(12*(2657*2659)*k+1) ∣ 4^(2657*2659)+1 := by
  intro hd
  let b := (k-1)/100
  let i := (k-1)%100
  have hb : b < 120 := by dsimp [b]; omega
  have hi : i < 100 := Nat.mod_lt _ (by decide)
  have clean := scan_sound (100*b) 100 i (blocks b hb) hi
  have ix : 100*b+i+1=k := by dsimp [b,i]; omega
  rw [ix] at clean
  let q := 12*m*k+1
  have qgt : 1 < q := by dsimp [q,m]; omega
  have rem := Nat.mod_lt (4^m) (by omega : 0 < q)
  have h0 : (4^m+1)%q = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mod_eq_of_lt qgt] at h0
  have eq : 4^m%q = q-1 := by
    by_cases small : 4^m%q+1 < q
    · rw [Nat.mod_eq_of_lt small] at h0
      omega
    · omega
  have notRoot : powLoop q 4 24 m ≠ q-1 := by simpa only [checked, bne_iff_ne, q] using clean
  exact notRoot ((powLoop_correct q 4 24 m (by decide)).trans eq)

end Repeated41TailMixedOrdinaryScanD20
#print axioms Repeated41TailMixedOrdinaryScanD20.no_small_step
