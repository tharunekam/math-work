prelude
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic
import Init.Data.List.Lemmas

/-! Upward interval bounds for the possible additional repeated primes in
the rank-six and rank-seven 13313/39937 branches. -/
namespace E1052RankSevenBins

def divisors : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
  67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151]
def pass (q : Nat) := divisors.all (fun d => q%d != 0)
def scale : Nat := 1000000000000000
def roundUp (a b : Nat) : Nat := (a+b-1)/b
def geometric (q : Nat) := roundUp (scale*(2*q-1)) (q*(q-1))
def path : Nat → Nat → Nat
  | 0,q => geometric q
  | d+1,q => roundUp scale q + [2*q-1,8*q-1,32*q-1].foldl
      (fun best x => if pass x then max best (path d x) else best) (geometric (62*q-1))
def mark (z : Nat) : Nat :=
  (List.range 12).foldl (fun s i =>
    let q := 2^(i+1)*z-1
    if 8192≤q ∧ q<67108864 ∧ q%3=1 ∧ pass q=true then s+path 4 q else s) 0

def limit : Nat → Nat
  | 0 => 5334288639
  | 1 => 10668534603
  | 2 => 16002801904
  | 3 => 21336898511
  | 4 => 26671016457
  | 5 => 30308579406
  | 6 => 27454795889
  | 7 => 33330538353
  | 8 => 34780653625
  | 9 => 42746111510
  | 10 => 44342812925
  | 11 => 47015407484
  | 12 => 45220988197
  | 13 => 59044790955
  | 14 => 58513092885
  | 15 => 61792951890
  | 16 => 71525373931
  | 17 => 57316213744
  | 18 => 66499147900
  | 19 => 52729354465
  | 20 => 79299579743
  | 21 => 67361097236
  | 22 => 64333730888
  | _ => 0

def checked (z : Nat) : Bool :=
  if !pass z then true else
    decide (z<14000 → z=9319 ∨ z=10321 ∨ mark z≤102000000000) &&
    decide (11068≤z ∧ z<44000 → mark z≤limit (250000/z))

def block (a n : Nat) : Bool := (List.range n).all (fun i => checked (a+i))

def blocks : Nat → Nat → Bool
  | _,0 => true
  | start,n+1 => block start 256 && blocks (start+256) n

set_option maxHeartbeats 0 in
theorem pair_table : ∀ i j : Fin 23, i.val+j.val≤22 →
    limit i.val + limit j.val + 94743671694 < 197000000000 := by decide +kernel

set_option maxHeartbeats 0 in
theorem large_single : ∀ j : Fin 6,
    roundUp (scale*16383*8193*2)
      (max 44000 (250000/(j.val+1)+1)*8191*8192*3) ≤ limit j.val := by decide +kernel

theorem binary_budget :
    250000*36011561 < 23*398231183430 ∧
    roundUp (scale*16383*8193*2) (14000*8191*8192*3) < 102000000000 ∧
    94755046461+102000000000 < 197000000000 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block0 : block 8967 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block1 : block 9223 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block2 : block 9479 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block3 : block 9735 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block4 : block 9991 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block5 : block 10247 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block6 : block 10503 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block7 : block 10759 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block8 : block 11015 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block9 : block 11271 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block10 : block 11527 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block11 : block 11783 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block12 : block 12039 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block13 : block 12295 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block14 : block 12551 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block15 : block 12807 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block16 : block 13063 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block17 : block 13319 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block18 : block 13575 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block19 : block 13831 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block20 : block 14087 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block21 : block 14343 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block22 : block 14599 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block23 : block 14855 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block24 : block 15111 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block25 : block 15367 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block26 : block 15623 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block27 : block 15879 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block28 : block 16135 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block29 : block 16391 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block30 : block 16647 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block31 : block 16903 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block32 : block 17159 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block33 : block 17415 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block34 : block 17671 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block35 : block 17927 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block36 : block 18183 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block37 : block 18439 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block38 : block 18695 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block39 : block 18951 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block40 : block 19207 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block41 : block 19463 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block42 : block 19719 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block43 : block 19975 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block44 : block 20231 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block45 : block 20487 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block46 : block 20743 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block47 : block 20999 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block48 : block 21255 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block49 : block 21511 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block50 : block 21767 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block51 : block 22023 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block52 : block 22279 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block53 : block 22535 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block54 : block 22791 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block55 : block 23047 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block56 : block 23303 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block57 : block 23559 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block58 : block 23815 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block59 : block 24071 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block60 : block 24327 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block61 : block 24583 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block62 : block 24839 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block63 : block 25095 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block64 : block 25351 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block65 : block 25607 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block66 : block 25863 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block67 : block 26119 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block68 : block 26375 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block69 : block 26631 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block70 : block 26887 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block71 : block 27143 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block72 : block 27399 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block73 : block 27655 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block74 : block 27911 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block75 : block 28167 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block76 : block 28423 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block77 : block 28679 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block78 : block 28935 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block79 : block 29191 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block80 : block 29447 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block81 : block 29703 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block82 : block 29959 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block83 : block 30215 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block84 : block 30471 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block85 : block 30727 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block86 : block 30983 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block87 : block 31239 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block88 : block 31495 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block89 : block 31751 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block90 : block 32007 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block91 : block 32263 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block92 : block 32519 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block93 : block 32775 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block94 : block 33031 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block95 : block 33287 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block96 : block 33543 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block97 : block 33799 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block98 : block 34055 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block99 : block 34311 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block100 : block 34567 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block101 : block 34823 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block102 : block 35079 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block103 : block 35335 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block104 : block 35591 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block105 : block 35847 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block106 : block 36103 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block107 : block 36359 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block108 : block 36615 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block109 : block 36871 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block110 : block 37127 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block111 : block 37383 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block112 : block 37639 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block113 : block 37895 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block114 : block 38151 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block115 : block 38407 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block116 : block 38663 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block117 : block 38919 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block118 : block 39175 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block119 : block 39431 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block120 : block 39687 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block121 : block 39943 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block122 : block 40199 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block123 : block 40455 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block124 : block 40711 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block125 : block 40967 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block126 : block 41223 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block127 : block 41479 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block128 : block 41735 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block129 : block 41991 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block130 : block 42247 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block131 : block 42503 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block132 : block 42759 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block133 : block 43015 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block134 : block 43271 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block135 : block 43527 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem block136 : block 43783 256 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem complete_blocks : blocks 8967 137 = true := by
  simp only [blocks, Nat.reduceAdd, Bool.true_and,
    block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15, block16, block17, block18, block19, block20, block21, block22, block23, block24, block25, block26, block27, block28, block29, block30, block31, block32, block33, block34, block35, block36, block37, block38, block39, block40, block41, block42, block43, block44, block45, block46, block47, block48, block49, block50, block51, block52, block53, block54, block55, block56, block57, block58, block59, block60, block61, block62, block63, block64, block65, block66, block67, block68, block69, block70, block71, block72, block73, block74, block75, block76, block77, block78, block79, block80, block81, block82, block83, block84, block85, block86, block87, block88, block89, block90, block91, block92, block93, block94, block95, block96, block97, block98, block99, block100, block101, block102, block103, block104, block105, block106, block107, block108, block109, block110, block111, block112, block113, block114, block115, block116, block117, block118, block119, block120, block121, block122, block123, block124, block125, block126, block127, block128, block129, block130, block131, block132, block133, block134, block135, block136]

#print axioms pair_table
#print axioms large_single
#print axioms binary_budget
#print axioms complete_blocks
end E1052RankSevenBins
