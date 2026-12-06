import SparseWindowCore

namespace W854.SparseWindowPilot
open H2SegT W854.SparseWindows W854.SparseRanks

set_option maxRecDepth 250000
set_option maxHeartbeats 60000000

private def rows_small_0 : List (ℕ × ℕ) := [(524286, 80997)]

private theorem cert_small_0 : Valid 0 0 rows_small_0 :=
  segment (origin := 0) (start := 0) (S := 524286) (initial := 0)
    rows_small_0 (by decide) (by simp) (by decide +kernel)

private def rows_small_1 : List (ℕ × ℕ) := [(62301, 89964), (279880, 120706), (346725, 130012), (524286, 154584)]

private theorem cert_small_1 : Valid 0 524286 rows_small_1 :=
  segment (origin := 0) (start := 524286) (S := 524286) (initial := 80997)
    rows_small_1 (by decide) (cert_small_0 (524286, 80997) (by decide)) (by decide +kernel)

private def rows_a94085731_0 : List (ℕ × ℕ) := [(9, 2), (26, 5), (51, 9), (85, 12), (111, 13), (119, 14), (128, 16), (145, 19), (170, 20), (179, 21), (187, 22), (341, 38)]

private theorem cert_a94085731_0 : Valid 47042525 47042525 rows_a94085731_0 :=
  segment (origin := 47042525) (start := 47042525) (S := 341) (initial := 0)
    rows_a94085731_0 (by decide) (by simp) (by decide +kernel)

theorem prime_1173174 : Nat.primeCounting 1173174 = 90991 :=
  bootstrap (x := 1173174) (c := 89964) (by decide) (by decide)
    (cert_small_1 (62301, 89964) (by decide))

theorem prime_1608331 : Nat.primeCounting 1608331 = 121733 :=
  bootstrap (x := 1608331) (c := 120706) (by decide) (by decide)
    (cert_small_1 (279880, 120706) (by decide))

theorem prime_1742022 : Nat.primeCounting 1742022 = 131039 :=
  bootstrap (x := 1742022) (c := 130012) (by decide) (by decide)
    (cert_small_1 (346725, 130012) (by decide))

theorem endpoint_increment : Fc 8192 47042866 = Fc 8192 47042525 + 38 :=
  cert_a94085731_0 (341, 38) (by decide)

theorem lower_94085050 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439808 ≤ Nat.primeCounting' 94085051 :=
  lower_from_relative (k := 8192) (a := 94085051) (b := 94085732)
    (start := Fc 8192 47042525) (left := 0) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (by simp) endpoint_increment

theorem lower_94085067 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439810 ≤ Nat.primeCounting' 94085068 :=
  lower_from_relative (k := 8192) (a := 94085068) (b := 94085732)
    (start := Fc 8192 47042525) (left := 2) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (9, 2) (by decide)) endpoint_increment

theorem lower_94085101 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439813 ≤ Nat.primeCounting' 94085102 :=
  lower_from_relative (k := 8192) (a := 94085102) (b := 94085732)
    (start := Fc 8192 47042525) (left := 5) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (26, 5) (by decide)) endpoint_increment

theorem lower_94085152 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439817 ≤ Nat.primeCounting' 94085153 :=
  lower_from_relative (k := 8192) (a := 94085153) (b := 94085732)
    (start := Fc 8192 47042525) (left := 9) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (51, 9) (by decide)) endpoint_increment

theorem lower_94085220 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439820 ≤ Nat.primeCounting' 94085221 :=
  lower_from_relative (k := 8192) (a := 94085221) (b := 94085732)
    (start := Fc 8192 47042525) (left := 12) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (85, 12) (by decide)) endpoint_increment

theorem lower_94085271 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439821 ≤ Nat.primeCounting' 94085272 :=
  lower_from_relative (k := 8192) (a := 94085272) (b := 94085732)
    (start := Fc 8192 47042525) (left := 13) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (111, 13) (by decide)) endpoint_increment

theorem lower_94085288 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439822 ≤ Nat.primeCounting' 94085289 :=
  lower_from_relative (k := 8192) (a := 94085289) (b := 94085732)
    (start := Fc 8192 47042525) (left := 14) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (119, 14) (by decide)) endpoint_increment

theorem lower_94085305 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439824 ≤ Nat.primeCounting' 94085306 :=
  lower_from_relative (k := 8192) (a := 94085306) (b := 94085732)
    (start := Fc 8192 47042525) (left := 16) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (128, 16) (by decide)) endpoint_increment

theorem lower_94085339 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439827 ≤ Nat.primeCounting' 94085340 :=
  lower_from_relative (k := 8192) (a := 94085340) (b := 94085732)
    (start := Fc 8192 47042525) (left := 19) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (145, 19) (by decide)) endpoint_increment

theorem lower_94085390 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439828 ≤ Nat.primeCounting' 94085391 :=
  lower_from_relative (k := 8192) (a := 94085391) (b := 94085732)
    (start := Fc 8192 47042525) (left := 20) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (170, 20) (by decide)) endpoint_increment

theorem lower_94085407 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439829 ≤ Nat.primeCounting' 94085408 :=
  lower_from_relative (k := 8192) (a := 94085408) (b := 94085732)
    (start := Fc 8192 47042525) (left := 21) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (179, 21) (by decide)) endpoint_increment

theorem lower_94085424 (anchor : 5439846 ≤ Nat.primeCounting' 94085732) :
    5439830 ≤ Nat.primeCounting' 94085425 :=
  lower_from_relative (k := 8192) (a := 94085425) (b := 94085732)
    (start := Fc 8192 47042525) (left := 22) (right := 38)
    (by decide) (by decide) (by decide) anchor
    (cert_a94085731_0 (187, 22) (by decide)) endpoint_increment

end W854.SparseWindowPilot
