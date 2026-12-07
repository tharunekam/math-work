import W9061584.PrimeTableData

namespace W9061584.Search

def strideRow (k : ℕ) : Bool :=
  if k < 901 then decide (primeAt k ∣ strideProduct (k/16)) else true

private theorem strideRow0 : tableRange strideRow 0 16 = true := by decide +kernel
private theorem strideRow1 : tableRange strideRow 16 16 = true := by decide +kernel
private theorem strideRow2 : tableRange strideRow 32 16 = true := by decide +kernel
private theorem strideRow3 : tableRange strideRow 48 16 = true := by decide +kernel
private theorem strideRow4 : tableRange strideRow 64 16 = true := by decide +kernel
private theorem strideRow5 : tableRange strideRow 80 16 = true := by decide +kernel
private theorem strideRow6 : tableRange strideRow 96 16 = true := by decide +kernel
private theorem strideRow7 : tableRange strideRow 112 16 = true := by decide +kernel
private theorem strideRow8 : tableRange strideRow 128 16 = true := by decide +kernel
private theorem strideRow9 : tableRange strideRow 144 16 = true := by decide +kernel
private theorem strideRow10 : tableRange strideRow 160 16 = true := by decide +kernel
private theorem strideRow11 : tableRange strideRow 176 16 = true := by decide +kernel
private theorem strideRow12 : tableRange strideRow 192 16 = true := by decide +kernel
private theorem strideRow13 : tableRange strideRow 208 16 = true := by decide +kernel
private theorem strideRow14 : tableRange strideRow 224 16 = true := by decide +kernel
private theorem strideRow15 : tableRange strideRow 240 16 = true := by decide +kernel
private theorem strideRow16 : tableRange strideRow 256 16 = true := by decide +kernel
private theorem strideRow17 : tableRange strideRow 272 16 = true := by decide +kernel
private theorem strideRow18 : tableRange strideRow 288 16 = true := by decide +kernel
private theorem strideRow19 : tableRange strideRow 304 16 = true := by decide +kernel
private theorem strideRow20 : tableRange strideRow 320 16 = true := by decide +kernel
private theorem strideRow21 : tableRange strideRow 336 16 = true := by decide +kernel
private theorem strideRow22 : tableRange strideRow 352 16 = true := by decide +kernel
private theorem strideRow23 : tableRange strideRow 368 16 = true := by decide +kernel
private theorem strideRow24 : tableRange strideRow 384 16 = true := by decide +kernel
private theorem strideRow25 : tableRange strideRow 400 16 = true := by decide +kernel
private theorem strideRow26 : tableRange strideRow 416 16 = true := by decide +kernel
private theorem strideRow27 : tableRange strideRow 432 16 = true := by decide +kernel
private theorem strideRow28 : tableRange strideRow 448 16 = true := by decide +kernel
private theorem strideRow29 : tableRange strideRow 464 16 = true := by decide +kernel
private theorem strideRow30 : tableRange strideRow 480 16 = true := by decide +kernel
private theorem strideRow31 : tableRange strideRow 496 16 = true := by decide +kernel
private theorem strideRow32 : tableRange strideRow 512 16 = true := by decide +kernel
private theorem strideRow33 : tableRange strideRow 528 16 = true := by decide +kernel
private theorem strideRow34 : tableRange strideRow 544 16 = true := by decide +kernel
private theorem strideRow35 : tableRange strideRow 560 16 = true := by decide +kernel
private theorem strideRow36 : tableRange strideRow 576 16 = true := by decide +kernel
private theorem strideRow37 : tableRange strideRow 592 16 = true := by decide +kernel
private theorem strideRow38 : tableRange strideRow 608 16 = true := by decide +kernel
private theorem strideRow39 : tableRange strideRow 624 16 = true := by decide +kernel
private theorem strideRow40 : tableRange strideRow 640 16 = true := by decide +kernel
private theorem strideRow41 : tableRange strideRow 656 16 = true := by decide +kernel
private theorem strideRow42 : tableRange strideRow 672 16 = true := by decide +kernel
private theorem strideRow43 : tableRange strideRow 688 16 = true := by decide +kernel
private theorem strideRow44 : tableRange strideRow 704 16 = true := by decide +kernel
private theorem strideRow45 : tableRange strideRow 720 16 = true := by decide +kernel
private theorem strideRow46 : tableRange strideRow 736 16 = true := by decide +kernel
private theorem strideRow47 : tableRange strideRow 752 16 = true := by decide +kernel
private theorem strideRow48 : tableRange strideRow 768 16 = true := by decide +kernel
private theorem strideRow49 : tableRange strideRow 784 16 = true := by decide +kernel
private theorem strideRow50 : tableRange strideRow 800 16 = true := by decide +kernel
private theorem strideRow51 : tableRange strideRow 816 16 = true := by decide +kernel
private theorem strideRow52 : tableRange strideRow 832 16 = true := by decide +kernel
private theorem strideRow53 : tableRange strideRow 848 16 = true := by decide +kernel
private theorem strideRow54 : tableRange strideRow 864 16 = true := by decide +kernel
private theorem strideRow55 : tableRange strideRow 880 16 = true := by decide +kernel
private theorem strideRow56 : tableRange strideRow 896 16 = true := by decide +kernel

private theorem strideBlocks : ∀ j, j < 57 → tableRange strideRow (j*16) 16 = true
  | 0, _ => strideRow0
  | 1, _ => strideRow1
  | 2, _ => strideRow2
  | 3, _ => strideRow3
  | 4, _ => strideRow4
  | 5, _ => strideRow5
  | 6, _ => strideRow6
  | 7, _ => strideRow7
  | 8, _ => strideRow8
  | 9, _ => strideRow9
  | 10, _ => strideRow10
  | 11, _ => strideRow11
  | 12, _ => strideRow12
  | 13, _ => strideRow13
  | 14, _ => strideRow14
  | 15, _ => strideRow15
  | 16, _ => strideRow16
  | 17, _ => strideRow17
  | 18, _ => strideRow18
  | 19, _ => strideRow19
  | 20, _ => strideRow20
  | 21, _ => strideRow21
  | 22, _ => strideRow22
  | 23, _ => strideRow23
  | 24, _ => strideRow24
  | 25, _ => strideRow25
  | 26, _ => strideRow26
  | 27, _ => strideRow27
  | 28, _ => strideRow28
  | 29, _ => strideRow29
  | 30, _ => strideRow30
  | 31, _ => strideRow31
  | 32, _ => strideRow32
  | 33, _ => strideRow33
  | 34, _ => strideRow34
  | 35, _ => strideRow35
  | 36, _ => strideRow36
  | 37, _ => strideRow37
  | 38, _ => strideRow38
  | 39, _ => strideRow39
  | 40, _ => strideRow40
  | 41, _ => strideRow41
  | 42, _ => strideRow42
  | 43, _ => strideRow43
  | 44, _ => strideRow44
  | 45, _ => strideRow45
  | 46, _ => strideRow46
  | 47, _ => strideRow47
  | 48, _ => strideRow48
  | 49, _ => strideRow49
  | 50, _ => strideRow50
  | 51, _ => strideRow51
  | 52, _ => strideRow52
  | 53, _ => strideRow53
  | 54, _ => strideRow54
  | 55, _ => strideRow55
  | 56, _ => strideRow56
  | j+57, h => by omega

private theorem field_divides (k : Fin 901) : primeAt k.val ∣ strideProduct (k.val / 16) := by
  have hk := k.isLt
  have h := strideBlocks (k.val/16) (by omega)
  have hm := tableRange_hit (j := k.val%16) h (Nat.mod_lt _ (by decide))
  have he : k.val/16*16+k.val%16 = k.val := by omega
  simpa [he,strideRow,hk] using hm

/-- A skipped block has gcd one with r. Every listed prime in the block divides its
stored product, so no divisor p > 1 of r can be skipped. -/
theorem stride_before {r p i : ℕ} (hd : p ∣ r) (hp : 1 < p)
    (before : ∀ j < i, primeAt j ≠ p) (miss : r % primeAt i ≠ 0) :
    ∀ j < i+primeStride r i, primeAt j ≠ p := by
  intro j hj
  by_cases early : j < i
  · exact before j early
  by_cases good : i%16=0 ∧ i+16 ≤ primes.size ∧ Nat.gcd r (strideProduct (i/16))=1
  · have cap : j < i+16 := by simpa [primeStride,good] using hj
    have jv : j < 901 := by
      have h901 : primes.size=901 := by decide +kernel
      have bound := good.2.1
      omega
    have block : j/16=i/16 := by have h0:=good.1; omega
    intro eqp
    have hdiv := field_divides ⟨j,jv⟩
    change primeAt j ∣ strideProduct (j/16) at hdiv
    rw [eqp,block] at hdiv
    have h := Nat.dvd_gcd hd hdiv
    rw [good.2.2] at h
    exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) h)
  · have cap : j < i+1 := by simpa [primeStride,good] using hj
    have he : j=i := by omega
    subst j
    intro eqp
    exact miss (Nat.mod_eq_zero_of_dvd (eqp ▸ hd))

end W9061584.Search
