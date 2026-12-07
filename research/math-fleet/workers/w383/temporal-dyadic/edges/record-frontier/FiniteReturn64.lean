prelude
import Init.Omega
import Init.Data.Nat.Bitwise.Lemmas

namespace Rule30FiniteReturn

/-- Free coordinates 1 through 11, immediately following the normalized black edge. -/
def tick (w : Nat) : Nat := (w ^^^ ((w <<< 1) ||| (w <<< 2) ||| 3)) % 2048

def run : Nat → Nat → Nat
  | 0,w => w
  | n+1,w => run n (tick w)

def block (base : Nat) : Nat → Bool
  | 0 => true
  | n+1 => block base n && decide (run 64 (base+n)=base+n)

private theorem use_block (b n : Nat) (good : block b n=true)
    (w : Nat) (lo : b≤w) (hi : w<b+n) : run 64 w=w := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (block b n && decide (run 64 (b+n)=b+n))=true at good
    obtain ⟨old,last⟩:=Bool.and_eq_true_iff.mp good
    by_cases eq:w=b+n
    · rw [eq]; exact of_decide_eq_true last
    · exact ih old (by omega)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b0 : block 0 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b1 : block 64 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b2 : block 128 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b3 : block 192 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b4 : block 256 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b5 : block 320 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b6 : block 384 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b7 : block 448 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b8 : block 512 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b9 : block 576 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b10 : block 640 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b11 : block 704 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b12 : block 768 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b13 : block 832 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b14 : block 896 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b15 : block 960 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b16 : block 1024 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b17 : block 1088 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b18 : block 1152 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b19 : block 1216 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b20 : block 1280 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b21 : block 1344 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b22 : block 1408 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b23 : block 1472 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b24 : block 1536 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b25 : block 1600 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b26 : block 1664 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b27 : block 1728 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b28 : block 1792 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b29 : block 1856 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b30 : block 1920 64=true := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
private theorem b31 : block 1984 64=true := by decide +kernel

/-- Every one of the 2,048 normalized eleven-coordinate words returns after 64 ticks. -/
theorem return64 (w : Nat) (bound : w<2048) : run 64 w=w := by
  by_cases h0 : w<64
  · exact use_block 0 64 b0 w (by omega) h0
  by_cases h1 : w<128
  · exact use_block 64 64 b1 w (by omega) h1
  by_cases h2 : w<192
  · exact use_block 128 64 b2 w (by omega) h2
  by_cases h3 : w<256
  · exact use_block 192 64 b3 w (by omega) h3
  by_cases h4 : w<320
  · exact use_block 256 64 b4 w (by omega) h4
  by_cases h5 : w<384
  · exact use_block 320 64 b5 w (by omega) h5
  by_cases h6 : w<448
  · exact use_block 384 64 b6 w (by omega) h6
  by_cases h7 : w<512
  · exact use_block 448 64 b7 w (by omega) h7
  by_cases h8 : w<576
  · exact use_block 512 64 b8 w (by omega) h8
  by_cases h9 : w<640
  · exact use_block 576 64 b9 w (by omega) h9
  by_cases h10 : w<704
  · exact use_block 640 64 b10 w (by omega) h10
  by_cases h11 : w<768
  · exact use_block 704 64 b11 w (by omega) h11
  by_cases h12 : w<832
  · exact use_block 768 64 b12 w (by omega) h12
  by_cases h13 : w<896
  · exact use_block 832 64 b13 w (by omega) h13
  by_cases h14 : w<960
  · exact use_block 896 64 b14 w (by omega) h14
  by_cases h15 : w<1024
  · exact use_block 960 64 b15 w (by omega) h15
  by_cases h16 : w<1088
  · exact use_block 1024 64 b16 w (by omega) h16
  by_cases h17 : w<1152
  · exact use_block 1088 64 b17 w (by omega) h17
  by_cases h18 : w<1216
  · exact use_block 1152 64 b18 w (by omega) h18
  by_cases h19 : w<1280
  · exact use_block 1216 64 b19 w (by omega) h19
  by_cases h20 : w<1344
  · exact use_block 1280 64 b20 w (by omega) h20
  by_cases h21 : w<1408
  · exact use_block 1344 64 b21 w (by omega) h21
  by_cases h22 : w<1472
  · exact use_block 1408 64 b22 w (by omega) h22
  by_cases h23 : w<1536
  · exact use_block 1472 64 b23 w (by omega) h23
  by_cases h24 : w<1600
  · exact use_block 1536 64 b24 w (by omega) h24
  by_cases h25 : w<1664
  · exact use_block 1600 64 b25 w (by omega) h25
  by_cases h26 : w<1728
  · exact use_block 1664 64 b26 w (by omega) h26
  by_cases h27 : w<1792
  · exact use_block 1728 64 b27 w (by omega) h27
  by_cases h28 : w<1856
  · exact use_block 1792 64 b28 w (by omega) h28
  by_cases h29 : w<1920
  · exact use_block 1856 64 b29 w (by omega) h29
  by_cases h30 : w<1984
  · exact use_block 1920 64 b30 w (by omega) h30
  exact use_block 1984 64 b31 w (by omega) bound

end Rule30FiniteReturn
#print axioms Rule30FiniteReturn.return64
