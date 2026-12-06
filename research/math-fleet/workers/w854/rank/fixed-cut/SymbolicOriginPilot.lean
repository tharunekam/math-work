import SparseWindowCore

/-! Isolate the large-origin interval from the W854 sparse pilot. The finite
sieve and its prefix bit counts use the original donor’s exact definitions.
The absolute prefix never has to reduce when these symbolic lemmas are applied. -/

namespace W854.SymbolicOrigin
open H2SegT W854.SparseWindows W854.SparseRanks

theorem seed (origin width mask : ℕ) (rows : List (ℕ × ℕ))
    (cap : width ≤ 524286) (physical : segTab origin width smallPrimes = mask)
    (counts : checkRows mask width 0 rows = true) : Valid origin origin rows := by
  apply segment (start := origin) (S := width) (initial := 0) rows cap
  · exact (Nat.add_zero (Fc 8192 origin)).symm
  · rw [physical]
    exact counts

theorem at_endpoint {origin start stop off v : ℕ} {rows : List (ℕ × ℕ)}
    (valid : Valid origin start rows) (member : (off,v) ∈ rows) (pos : start+off=stop) :
    Fc 8192 stop = Fc 8192 origin+v := by
  rw [← pos]
  exact valid (off,v) member

theorem lower_at {origin start off last left right a b r value : ℕ} {rows : List (ℕ × ℕ)}
    (valid : Valid origin start rows) (atLeft : (off,left) ∈ rows)
    (atRight : (last,right) ∈ rows) (leftPos : a/2=start+off)
    (rightPos : b/2=start+last) (low : 8192 ≤ a) (order : a ≤ b)
    (result : value = r - (right-left)) (anchor : r ≤ Nat.primeCounting' b) :
    value ≤ Nat.primeCounting' a := by
  rw [result]
  apply lower_from_relative (k := 8192) (start := Fc 8192 origin) (left := left)
    (right := right) (by decide) low order anchor
  · exact (congrArg (Fc 8192) leftPos).trans (valid (off,left) atLeft)
  · exact (congrArg (Fc 8192) rightPos).trans (valid (last,right) atRight)

private def rows : List (ℕ × ℕ) := [(0,0), (9,2), (26,5), (51,9), (85,12), (111,13), (119,14), (128,16), (145,19), (170,20), (179,21), (187,22), (341,38)]
private def mask : ℕ := 0x11040010400000400200200000089418202000008082000000012409080000400280008002600080018411

set_option maxRecDepth 250000 in
set_option maxHeartbeats 60000000 in
theorem physical : segTab 47042525 341 smallPrimes = mask := by decide +kernel

set_option maxRecDepth 250000 in
set_option maxHeartbeats 60000000 in
theorem counts : checkRows mask 341 0 rows = true := by decide +kernel

theorem certified : Valid 47042525 47042525 rows :=
  seed 47042525 341 mask rows (by decide) physical counts

theorem endpoint_increment : Fc 8192 47042866 = Fc 8192 47042525 + 38 :=
  at_endpoint (off := 341) certified (by decide) (by decide)

theorem lower_94085050 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439808 ≤ Nat.primeCounting' 94085051 :=
  lower_at (off := 0) (last := 341) (left := 0) (right := 38)
    (a := 94085051) (b := 94085732) (r := 5439846) (value := 5439808)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085067 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439810 ≤ Nat.primeCounting' 94085068 :=
  lower_at (off := 9) (last := 341) (left := 2) (right := 38)
    (a := 94085068) (b := 94085732) (r := 5439846) (value := 5439810)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085101 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439813 ≤ Nat.primeCounting' 94085102 :=
  lower_at (off := 26) (last := 341) (left := 5) (right := 38)
    (a := 94085102) (b := 94085732) (r := 5439846) (value := 5439813)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085152 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439817 ≤ Nat.primeCounting' 94085153 :=
  lower_at (off := 51) (last := 341) (left := 9) (right := 38)
    (a := 94085153) (b := 94085732) (r := 5439846) (value := 5439817)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085220 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439820 ≤ Nat.primeCounting' 94085221 :=
  lower_at (off := 85) (last := 341) (left := 12) (right := 38)
    (a := 94085221) (b := 94085732) (r := 5439846) (value := 5439820)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085271 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439821 ≤ Nat.primeCounting' 94085272 :=
  lower_at (off := 111) (last := 341) (left := 13) (right := 38)
    (a := 94085272) (b := 94085732) (r := 5439846) (value := 5439821)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085288 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439822 ≤ Nat.primeCounting' 94085289 :=
  lower_at (off := 119) (last := 341) (left := 14) (right := 38)
    (a := 94085289) (b := 94085732) (r := 5439846) (value := 5439822)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085305 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439824 ≤ Nat.primeCounting' 94085306 :=
  lower_at (off := 128) (last := 341) (left := 16) (right := 38)
    (a := 94085306) (b := 94085732) (r := 5439846) (value := 5439824)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085339 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439827 ≤ Nat.primeCounting' 94085340 :=
  lower_at (off := 145) (last := 341) (left := 19) (right := 38)
    (a := 94085340) (b := 94085732) (r := 5439846) (value := 5439827)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085390 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439828 ≤ Nat.primeCounting' 94085391 :=
  lower_at (off := 170) (last := 341) (left := 20) (right := 38)
    (a := 94085391) (b := 94085732) (r := 5439846) (value := 5439828)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085407 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439829 ≤ Nat.primeCounting' 94085408 :=
  lower_at (off := 179) (last := 341) (left := 21) (right := 38)
    (a := 94085408) (b := 94085732) (r := 5439846) (value := 5439829)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

theorem lower_94085424 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439830 ≤ Nat.primeCounting' 94085425 :=
  lower_at (off := 187) (last := 341) (left := 22) (right := 38)
    (a := 94085425) (b := 94085732) (r := 5439846) (value := 5439830)
    certified (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) anchor

end W854.SymbolicOrigin

#print axioms W854.SymbolicOrigin.physical
#print axioms W854.SymbolicOrigin.counts
#print axioms W854.SymbolicOrigin.certified
#print axioms W854.SymbolicOrigin.endpoint_increment
#print axioms W854.SymbolicOrigin.lower_94085050
#print axioms W854.SymbolicOrigin.lower_94085067
#print axioms W854.SymbolicOrigin.lower_94085101
#print axioms W854.SymbolicOrigin.lower_94085152
#print axioms W854.SymbolicOrigin.lower_94085220
#print axioms W854.SymbolicOrigin.lower_94085271
#print axioms W854.SymbolicOrigin.lower_94085288
#print axioms W854.SymbolicOrigin.lower_94085305
#print axioms W854.SymbolicOrigin.lower_94085339
#print axioms W854.SymbolicOrigin.lower_94085390
#print axioms W854.SymbolicOrigin.lower_94085407
#print axioms W854.SymbolicOrigin.lower_94085424
