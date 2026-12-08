import SunFourRows0
import SunFourRows4
import SunFourRows8
import SunFourRows12

namespace SunFiniteFourMillion
open SunBitset SunFiniteCoverage SunResidueMask
set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4194306

theorem initial_interval (n : Nat) (lo : 2 ≤ n) (hi : n < 4194304) : Represents n := by
  have small : n%16 < 16 := Nat.mod_lt _ (by decide)
  have jmax : n/16 < 262144 := by omega
  have he : 16*(n/16)+n%16=n := by omega
  rw [← he]
  apply supplied_sound (exponents := selected) (rootBound := 2048) (entries := entries) jmax checked
  by_cases h0 : n%16=0
  · rw [h0]
    exact row_0 _ (by omega) jmax
  by_cases h1 : n%16=1
  · rw [h1]
    exact row_1 _ (by omega) jmax
  by_cases h2 : n%16=2
  · rw [h2]
    exact row_2 _ (by omega) jmax
  by_cases h3 : n%16=3
  · rw [h3]
    exact row_3 _ (by omega) jmax
  by_cases h4 : n%16=4
  · rw [h4]
    exact row_4 _ (by omega) jmax
  by_cases h5 : n%16=5
  · rw [h5]
    exact row_5 _ (by omega) jmax
  by_cases h6 : n%16=6
  · rw [h6]
    exact row_6 _ (by omega) jmax
  by_cases h7 : n%16=7
  · rw [h7]
    exact row_7 _ (by omega) jmax
  by_cases h8 : n%16=8
  · rw [h8]
    exact row_8 _ (by omega) jmax
  by_cases h9 : n%16=9
  · rw [h9]
    exact row_9 _ (by omega) jmax
  by_cases h10 : n%16=10
  · rw [h10]
    exact row_10 _ (by omega) jmax
  by_cases h11 : n%16=11
  · rw [h11]
    exact row_11 _ (by omega) jmax
  by_cases h12 : n%16=12
  · rw [h12]
    exact row_12 _ (by omega) jmax
  by_cases h13 : n%16=13
  · rw [h13]
    exact row_13 _ (by omega) jmax
  by_cases h14 : n%16=14
  · rw [h14]
    exact row_14 _ (by omega) jmax
  by_cases h15 : n%16=15
  · rw [h15]
    exact row_15 _ (by omega) jmax
  omega

theorem scaled_interval (k n : Nat) (lo : 2 ≤ n) (hi : n < 4194304) :
    Represents (4^k*n) := scale_four (initial_interval n lo hi) k

end SunFiniteFourMillion
