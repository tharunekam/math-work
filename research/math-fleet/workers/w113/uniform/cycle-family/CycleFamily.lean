prelude
import C00PrimitiveGuard

namespace VegaCycleCensus
open VegaC00Primitive
noncomputable section

def indicator (m i : Nat) := choose (bit m i) 1

/-- A five-subset of a simple graph is an induced pentagon iff every induced degree is two. -/
def inducedCycle (m : Nat) : Bool := every 13 fun i =>
  match bit m i with
  | false => true
  | true => Nat.beq (mass (indicator m) (rowMask i)) 2

def listed (m : Nat) : Bool := either (Nat.beq m 242) (either (Nat.beq m 481) (either (Nat.beq m 482) (either (Nat.beq m 1140) (either (Nat.beq m 1264) (either (Nat.beq m 1825) (either (Nat.beq m 1826) (either (Nat.beq m 2226) (either (Nat.beq m 2465) (either (Nat.beq m 2466) (either (Nat.beq m 2849) (either (Nat.beq m 2850) (either (Nat.beq m 3248) (either (Nat.beq m 4449) (either (Nat.beq m 4450) (either (Nat.beq m 5409) (either (Nat.beq m 5410) (either (Nat.beq m 6433) (either (Nat.beq m 6434) (either (Nat.beq m 7312) (false))))))))))))))))))))
def admitted (m : Nat) : Bool :=
  both (inducedCycle m) (both (baseC (indicator m)) (lowBoth (indicator m)))

/-- Packed base-2048 lanes count all subsets, pentagons, admitted supports,
and disagreements with the displayed twenty masks, in order. -/
def score (m : Nat) : Nat := Nat.add 1 (Nat.add (choose (inducedCycle m) 2048)
  (Nat.add (choose (admitted m) 4194304)
    (choose (no (equalBool (listed m) (admitted m))) 8589934592)))

/-- Include or omit each bit, choosing exactly k of n available lower bits. -/
def selectSets (f : Nat → Nat) (n : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun k m => match k with | 0 => f m | Nat.succ _ => 0)
    (fun i prev k m => match k with
      | 0 => f m
      | Nat.succ j => Nat.add (prev (Nat.succ j) m) (prev j (Nat.add m (Nat.pow 2 i)))) n

private theorem addProof {a b c d : Nat} (hx : Eq a b) (hy : Eq c d) :
    Eq (Nat.add a c) (Nat.add b d) := match hx,hy with | rfl,rfl => rfl
private theorem branch {n k m a b : Nat}
    (h0 : Eq (selectSets score n (Nat.succ k) m) a)
    (h1 : Eq (selectSets score n k (Nat.add m (Nat.pow 2 n))) b) :
    Eq (selectSets score (Nat.succ n) (Nat.succ k) m) (Nat.add a b) := addProof h0 h1

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
private theorem p8_5_0 : Eq (selectSets score 8 5 0) 4206648 := rfl
private theorem p8_4_256 : Eq (selectSets score 8 4 256) 8403014 := rfl
private theorem p9_5_0 : Eq (selectSets score 9 5 0) 12609662 :=
  @branch 8 4 0 4206648 8403014 p8_5_0 p8_4_256
private theorem p8_4_512 : Eq (selectSets score 8 4 512) 2118 := rfl
private theorem p8_3_768 : Eq (selectSets score 8 3 768) 8248 := rfl
private theorem p9_4_512 : Eq (selectSets score 9 4 512) 10366 :=
  @branch 8 3 512 2118 8248 p8_4_512 p8_3_768
private theorem p10_5_0 : Eq (selectSets score 10 5 0) 12620028 :=
  @branch 9 4 0 12609662 10366 p9_5_0 p9_4_512
private theorem p8_4_1024 : Eq (selectSets score 8 4 1024) 8394822 := rfl
private theorem p8_3_1280 : Eq (selectSets score 8 3 1280) 56 := rfl
private theorem p9_4_1024 : Eq (selectSets score 9 4 1024) 8394878 :=
  @branch 8 3 1024 8394822 56 p8_4_1024 p8_3_1280
private theorem p8_3_1536 : Eq (selectSets score 8 3 1536) 12344 := rfl
private theorem p8_2_1792 : Eq (selectSets score 8 2 1792) 8396828 := rfl
private theorem p9_3_1536 : Eq (selectSets score 9 3 1536) 8409172 :=
  @branch 8 2 1536 12344 8396828 p8_3_1536 p8_2_1792
private theorem p10_4_1024 : Eq (selectSets score 10 4 1024) 16804050 :=
  @branch 9 3 1024 8394878 8409172 p9_4_1024 p9_3_1536
private theorem p11_5_0 : Eq (selectSets score 11 5 0) 29424078 :=
  @branch 10 4 0 12620028 16804050 p10_5_0 p10_4_1024
private theorem p8_4_2048 : Eq (selectSets score 8 4 2048) 4196422 := rfl
private theorem p8_3_2304 : Eq (selectSets score 8 3 2304) 8392760 := rfl
private theorem p9_4_2048 : Eq (selectSets score 9 4 2048) 12589182 :=
  @branch 8 3 2048 4196422 8392760 p8_4_2048 p8_3_2304
private theorem p8_3_2560 : Eq (selectSets score 8 3 2560) 16440 := rfl
private theorem p8_2_2816 : Eq (selectSets score 8 2 2816) 8392732 := rfl
private theorem p9_3_2560 : Eq (selectSets score 9 3 2560) 8409172 :=
  @branch 8 2 2560 16440 8392732 p8_3_2560 p8_2_2816
private theorem p10_4_2048 : Eq (selectSets score 10 4 2048) 20998354 :=
  @branch 9 3 2048 12589182 8409172 p9_4_2048 p9_3_2560
private theorem p8_3_3072 : Eq (selectSets score 8 3 3072) 4196408 := rfl
private theorem p8_2_3328 : Eq (selectSets score 8 2 3328) 28 := rfl
private theorem p9_3_3072 : Eq (selectSets score 9 3 3072) 4196436 :=
  @branch 8 2 3072 4196408 28 p8_3_3072 p8_2_3328
private theorem p8_2_3584 : Eq (selectSets score 8 2 3584) 2076 := rfl
private theorem p8_1_3840 : Eq (selectSets score 8 1 3840) 8 := rfl
private theorem p9_2_3584 : Eq (selectSets score 9 2 3584) 2084 :=
  @branch 8 1 3584 2076 8 p8_2_3584 p8_1_3840
private theorem p10_3_3072 : Eq (selectSets score 10 3 3072) 4198520 :=
  @branch 9 2 3072 4196436 2084 p9_3_3072 p9_2_3584
private theorem p11_4_2048 : Eq (selectSets score 11 4 2048) 25196874 :=
  @branch 10 3 2048 20998354 4198520 p10_4_2048 p10_3_3072
private theorem p12_5_0 : Eq (selectSets score 12 5 0) 54620952 :=
  @branch 11 4 0 29424078 25196874 p11_5_0 p11_4_2048
private theorem p8_4_4096 : Eq (selectSets score 8 4 4096) 70 := rfl
private theorem p8_3_4352 : Eq (selectSets score 8 3 4352) 8398904 := rfl
private theorem p9_4_4096 : Eq (selectSets score 9 4 4096) 8398974 :=
  @branch 8 3 4096 70 8398904 p8_4_4096 p8_3_4352
private theorem p8_3_4608 : Eq (selectSets score 8 3 4608) 56 := rfl
private theorem p8_2_4864 : Eq (selectSets score 8 2 4864) 4124 := rfl
private theorem p9_3_4608 : Eq (selectSets score 9 3 4608) 4180 :=
  @branch 8 2 4608 56 4124 p8_3_4608 p8_2_4864
private theorem p10_4_4096 : Eq (selectSets score 10 4 4096) 8403154 :=
  @branch 9 3 4096 8398974 4180 p9_4_4096 p9_3_4608
private theorem p8_3_5120 : Eq (selectSets score 8 3 5120) 4152 := rfl
private theorem p8_2_5376 : Eq (selectSets score 8 2 5376) 8396828 := rfl
private theorem p9_3_5120 : Eq (selectSets score 9 3 5120) 8400980 :=
  @branch 8 2 5120 4152 8396828 p8_3_5120 p8_2_5376
private theorem p8_2_5632 : Eq (selectSets score 8 2 5632) 4124 := rfl
private theorem p8_1_5888 : Eq (selectSets score 8 1 5888) 8 := rfl
private theorem p9_2_5632 : Eq (selectSets score 9 2 5632) 4132 :=
  @branch 8 1 5632 4124 8 p8_2_5632 p8_1_5888
private theorem p10_3_5120 : Eq (selectSets score 10 3 5120) 8405112 :=
  @branch 9 2 5120 8400980 4132 p9_3_5120 p9_2_5632
private theorem p11_4_4096 : Eq (selectSets score 11 4 4096) 16808266 :=
  @branch 10 3 4096 8403154 8405112 p10_4_4096 p10_3_5120
private theorem p8_3_6144 : Eq (selectSets score 8 3 6144) 56 := rfl
private theorem p8_2_6400 : Eq (selectSets score 8 2 6400) 8392732 := rfl
private theorem p9_3_6144 : Eq (selectSets score 9 3 6144) 8392788 :=
  @branch 8 2 6144 56 8392732 p8_3_6144 p8_2_6400
private theorem p8_2_6656 : Eq (selectSets score 8 2 6656) 4124 := rfl
private theorem p8_1_6912 : Eq (selectSets score 8 1 6912) 8 := rfl
private theorem p9_2_6656 : Eq (selectSets score 9 2 6656) 4132 :=
  @branch 8 1 6656 4124 8 p8_2_6656 p8_1_6912
private theorem p10_3_6144 : Eq (selectSets score 10 3 6144) 8396920 :=
  @branch 9 2 6144 8392788 4132 p9_3_6144 p9_2_6656
private theorem p8_2_7168 : Eq (selectSets score 8 2 7168) 4196380 := rfl
private theorem p8_1_7424 : Eq (selectSets score 8 1 7424) 8 := rfl
private theorem p9_2_7168 : Eq (selectSets score 9 2 7168) 4196388 :=
  @branch 8 1 7168 4196380 8 p8_2_7168 p8_1_7424
private theorem p8_1_7680 : Eq (selectSets score 8 1 7680) 8 := rfl
private theorem p8_0_7936 : Eq (selectSets score 8 0 7936) 1 := rfl
private theorem p9_1_7680 : Eq (selectSets score 9 1 7680) 9 :=
  @branch 8 0 7680 8 1 p8_1_7680 p8_0_7936
private theorem p10_2_7168 : Eq (selectSets score 10 2 7168) 4196397 :=
  @branch 9 1 7168 4196388 9 p9_2_7168 p9_1_7680
private theorem p11_3_6144 : Eq (selectSets score 11 3 6144) 12593317 :=
  @branch 10 2 6144 8396920 4196397 p10_3_6144 p10_2_7168
private theorem p12_4_4096 : Eq (selectSets score 12 4 4096) 29401583 :=
  @branch 11 3 4096 16808266 12593317 p11_4_4096 p11_3_6144
private theorem p13_5_0 : Eq (selectSets score 13 5 0) 84022535 :=
  @branch 12 4 0 54620952 29401583 p12_5_0 p12_4_4096

/-- Of all 1,287 five-subsets, 66 induce a pentagon and 20 pass the C00 endpoint
guards. The most significant count of disagreements with the explicit list is zero. -/
theorem exact_family : Eq (selectSets score 13 5 0)
    (Nat.add 1287 (Nat.add (Nat.mul 2048 66) (Nat.mul 4194304 20))) := p13_5_0

end
end VegaCycleCensus
#print axioms VegaCycleCensus.exact_family
