import Init.Omega

/-! Finite triangle witnesses for Erickson's boundary cases. The enumeration
uses q times every integer g/q below the rigorous cut, and all u=0,1,2.
Each nonzero entry encodes a+128*d. The 70 residual pairs are handled by
the separate signed-parent or homogeneous-class certificates. -/

namespace OMA.EricksonBoundary

def finiteExceptions : List (Nat × Nat) := [
  (11, 6), (12, 7), (15, 8), (16, 9), (18, 10), (20, 10),
  (21, 11), (22, 11), (23, 12), (24, 13), (27, 14), (28, 15),
  (32, 16), (33, 17), (35, 18), (36, 19), (42, 22), (44, 22),
  (45, 23), (46, 23), (47, 24), (48, 25), (12, 6), (13, 7),
  (14, 8), (18, 9), (19, 10), (20, 11), (24, 12), (25, 13),
  (26, 14), (36, 18), (37, 19), (38, 20), (48, 24), (49, 25),
  (50, 26), (55, 28), (56, 29), (72, 36), (73, 37), (74, 38),
  (84, 42), (85, 43), (108, 54), (109, 55), (110, 56), (168, 84),
  (169, 85), (170, 86), (230, 116), (30, 15), (31, 16), (32, 17),
  (60, 30), (61, 31), (62, 32), (180, 90), (181, 91), (182, 92),
  (240, 120), (241, 121), (242, 122), (360, 180), (361, 181), (420, 210),
  (421, 211), (422, 212), (840, 420), (841, 421)]

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def triangleParams (c m a d : Nat) : Prop :=
  let b := (c-1-d)/a
  let L := 2*((b/3-1)/2)+1
  let e := b-3*L
  2 ≤ a ∧ 0 < L ∧ L % 2 = 1 ∧ d ≤ L ∧ e ≤ 5 ∧ b = 3*L+e ∧
    c = a*b+d+1 ∧ b+d+1 < m ∧ a*(L+e)+d+1 < m ∧
    (m-1-d).gcd (factorial a) = 1

instance (c m a d : Nat) : Decidable (triangleParams c m a d) := by
  unfold triangleParams
  infer_instance

def finiteRow (p gapMultiple index code : Nat) : Bool :=
  let g := gapMultiple * (index / 3)
  let u := index % 3
  let c := 2*g+u
  let m := g+u
  decide (g % p = 0) || decide (c ≤ 10) || decide (m < 3) ||
    (decide (0 < code) && decide (triangleParams c m (code%128) (code/128))) ||
    finiteExceptions.contains (c,m)

private def packedCode (words index : Nat) : Nat :=
  (words >>> (16*index)) % 65536

private def checkBlock (f : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n+1 => checkBlock f lo n && f (lo+n)

private theorem blockSound {f : Nat → Bool} {lo len : Nat}
    (ok : checkBlock f lo len = true) {i : Nat} (low : lo ≤ i) (high : i<lo+len) :
    f i=true := by
  induction len with
  | zero => omega
  | succ n ih =>
    simp only [checkBlock, Bool.and_eq_true] at ok
    by_cases last : i=lo+n
    · simpa only [last] using ok.2
    · exact ih ok.1 (by omega)

private theorem joinRanges {f : Nat → Bool} {lo mid hi : Nat}
    (left : ∀ i, lo ≤ i → i < mid → f i = true)
    (right : ∀ i, mid ≤ i → i < hi → f i = true) :
    ∀ i, lo ≤ i → i < hi → f i = true := by
  intro i low high
  by_cases below : i < mid
  · exact left i low below
  · exact right i (by omega) high

private abbrev VerifiedRange (f : Nat → Bool) (l h : Nat) := ∀ i, l≤i → i<h → f i=true

private theorem verifyBlock (f : Nat → Bool) (lo len : Nat)
    (checked : checkBlock f lo len = true) : VerifiedRange f lo (lo+len) :=
  fun _ low high => blockSound checked low high

def codes3 (i : Nat) : Nat := packedCode 0x283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030183010300830000000000000283020301830003028302030000000000000103008300030184010400840000000000000283020301830003028302030000000000000103008300030183010300830000000000000000000000000003000000000000000000000000008d000d018401040084000000000000000000000183000300000000000000000000010300830003000000000088000000000000000000000000000700000000000000000000000000850005000000000084000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i
private def rows3 (i : Nat) := finiteRow 3 undefined i (codes3 i)

set_option maxRecDepth 4096 in
private theorem block3_0 : VerifiedRange rows3 0 24 :=
  verifyBlock rows3 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_24 : VerifiedRange rows3 24 48 :=
  verifyBlock rows3 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_48 : VerifiedRange rows3 48 72 :=
  verifyBlock rows3 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_72 : VerifiedRange rows3 72 96 :=
  verifyBlock rows3 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_96 : VerifiedRange rows3 96 120 :=
  verifyBlock rows3 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_120 : VerifiedRange rows3 120 144 :=
  verifyBlock rows3 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_144 : VerifiedRange rows3 144 168 :=
  verifyBlock rows3 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_168 : VerifiedRange rows3 168 192 :=
  verifyBlock rows3 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_192 : VerifiedRange rows3 192 216 :=
  verifyBlock rows3 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_216 : VerifiedRange rows3 216 240 :=
  verifyBlock rows3 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_240 : VerifiedRange rows3 240 264 :=
  verifyBlock rows3 240 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_264 : VerifiedRange rows3 264 288 :=
  verifyBlock rows3 264 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_288 : VerifiedRange rows3 288 312 :=
  verifyBlock rows3 288 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block3_312 : VerifiedRange rows3 312 324 :=
  verifyBlock rows3 312 12 (by decide +kernel)

theorem small_prime_3 : ∀ i : Fin 324, finiteRow 3 undefined i.val (codes3 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges block3_0 block3_24) (joinRanges block3_48 block3_72)) (joinRanges (joinRanges block3_96 block3_120) (joinRanges block3_144 block3_168))) (joinRanges (joinRanges (joinRanges block3_192 block3_216) (joinRanges block3_240 block3_264)) (joinRanges block3_288 block3_312))) i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_3

def codes5 (i : Nat) : Nat := packedCode 0x485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005098509050485040503850405038503050885080507850000000000000285020501850705068506050185010500850105008500050000000000000005028702070485040503850405038503050184010407850000000000000285020501850000068506050185010500850105008500050000000000000005008700070485040503850405038503050184010400840000000000000285020501850000000000000185010500850105008500050000000000000005008d000d018401040385000703850305018401040084000000000000028502050185000000000000018401040084010500850005000000000000000500000000018401040084000000000000018401040084000000000000000000000185000000000000018401040084000000000000000000000000000000000000000000000000000000000000000000000000000000000000 i
private def rows5 (i : Nat) := finiteRow 5 undefined i (codes5 i)

set_option maxRecDepth 4096 in
private theorem block5_0 : VerifiedRange rows5 0 24 :=
  verifyBlock rows5 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_24 : VerifiedRange rows5 24 48 :=
  verifyBlock rows5 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_48 : VerifiedRange rows5 48 72 :=
  verifyBlock rows5 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_72 : VerifiedRange rows5 72 96 :=
  verifyBlock rows5 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_96 : VerifiedRange rows5 96 120 :=
  verifyBlock rows5 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_120 : VerifiedRange rows5 120 144 :=
  verifyBlock rows5 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_144 : VerifiedRange rows5 144 168 :=
  verifyBlock rows5 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_168 : VerifiedRange rows5 168 192 :=
  verifyBlock rows5 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_192 : VerifiedRange rows5 192 216 :=
  verifyBlock rows5 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_216 : VerifiedRange rows5 216 240 :=
  verifyBlock rows5 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_240 : VerifiedRange rows5 240 264 :=
  verifyBlock rows5 240 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_264 : VerifiedRange rows5 264 288 :=
  verifyBlock rows5 264 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_288 : VerifiedRange rows5 288 312 :=
  verifyBlock rows5 288 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_312 : VerifiedRange rows5 312 336 :=
  verifyBlock rows5 312 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_336 : VerifiedRange rows5 336 360 :=
  verifyBlock rows5 336 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_360 : VerifiedRange rows5 360 384 :=
  verifyBlock rows5 360 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_384 : VerifiedRange rows5 384 408 :=
  verifyBlock rows5 384 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_408 : VerifiedRange rows5 408 432 :=
  verifyBlock rows5 408 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_432 : VerifiedRange rows5 432 456 :=
  verifyBlock rows5 432 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_456 : VerifiedRange rows5 456 480 :=
  verifyBlock rows5 456 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_480 : VerifiedRange rows5 480 504 :=
  verifyBlock rows5 480 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_504 : VerifiedRange rows5 504 528 :=
  verifyBlock rows5 504 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_528 : VerifiedRange rows5 528 552 :=
  verifyBlock rows5 528 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_552 : VerifiedRange rows5 552 576 :=
  verifyBlock rows5 552 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_576 : VerifiedRange rows5 576 600 :=
  verifyBlock rows5 576 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_600 : VerifiedRange rows5 600 624 :=
  verifyBlock rows5 600 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_624 : VerifiedRange rows5 624 648 :=
  verifyBlock rows5 624 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_648 : VerifiedRange rows5 648 672 :=
  verifyBlock rows5 648 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_672 : VerifiedRange rows5 672 696 :=
  verifyBlock rows5 672 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block5_696 : VerifiedRange rows5 696 702 :=
  verifyBlock rows5 696 6 (by decide +kernel)

theorem small_prime_5 : ∀ i : Fin 702, finiteRow 5 undefined i.val (codes5 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges block5_0 block5_24) (joinRanges block5_48 block5_72)) (joinRanges (joinRanges block5_96 block5_120) (joinRanges block5_144 block5_168))) (joinRanges (joinRanges (joinRanges block5_192 block5_216) (joinRanges block5_240 block5_264)) (joinRanges (joinRanges block5_288 block5_312) (joinRanges block5_336 block5_360)))) (joinRanges (joinRanges (joinRanges (joinRanges block5_384 block5_408) (joinRanges block5_432 block5_456)) (joinRanges (joinRanges block5_480 block5_504) (joinRanges block5_528 block5_552))) (joinRanges (joinRanges (joinRanges block5_576 block5_600) (joinRanges block5_624 block5_648)) (joinRanges block5_672 block5_696)))) i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_5

def codes7 (i : Nat) : Nat := packedCode 0x187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a07098709071387130712870107008700071187110710870607058705070187010700870000000000000d870d070c870907088708070487040703870007068706070287020701870c070b870b070000000000000a0709870907018401040084010700870007018401040084060705870507018701070087000000000000018401040084001300000000048704070387000706870607028702070187000000000000000000000000000000000000018401040084010700870007018401040084000000000000000000000000000000000000 i
private def rows7 (i : Nat) := finiteRow 7 undefined i (codes7 i)

set_option maxRecDepth 4096 in
private theorem block7_0 : VerifiedRange rows7 0 24 :=
  verifyBlock rows7 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_24 : VerifiedRange rows7 24 48 :=
  verifyBlock rows7 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_48 : VerifiedRange rows7 48 72 :=
  verifyBlock rows7 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_72 : VerifiedRange rows7 72 96 :=
  verifyBlock rows7 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_96 : VerifiedRange rows7 96 120 :=
  verifyBlock rows7 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_120 : VerifiedRange rows7 120 144 :=
  verifyBlock rows7 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_144 : VerifiedRange rows7 144 168 :=
  verifyBlock rows7 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_168 : VerifiedRange rows7 168 192 :=
  verifyBlock rows7 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_192 : VerifiedRange rows7 192 216 :=
  verifyBlock rows7 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_216 : VerifiedRange rows7 216 240 :=
  verifyBlock rows7 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_240 : VerifiedRange rows7 240 264 :=
  verifyBlock rows7 240 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_264 : VerifiedRange rows7 264 288 :=
  verifyBlock rows7 264 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_288 : VerifiedRange rows7 288 312 :=
  verifyBlock rows7 288 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_312 : VerifiedRange rows7 312 336 :=
  verifyBlock rows7 312 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_336 : VerifiedRange rows7 336 360 :=
  verifyBlock rows7 336 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_360 : VerifiedRange rows7 360 384 :=
  verifyBlock rows7 360 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_384 : VerifiedRange rows7 384 408 :=
  verifyBlock rows7 384 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_408 : VerifiedRange rows7 408 432 :=
  verifyBlock rows7 408 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_432 : VerifiedRange rows7 432 456 :=
  verifyBlock rows7 432 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_456 : VerifiedRange rows7 456 480 :=
  verifyBlock rows7 456 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_480 : VerifiedRange rows7 480 504 :=
  verifyBlock rows7 480 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block7_504 : VerifiedRange rows7 504 510 :=
  verifyBlock rows7 504 6 (by decide +kernel)

theorem small_prime_7 : ∀ i : Fin 510, finiteRow 7 undefined i.val (codes7 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges (joinRanges block7_0 block7_24) (joinRanges block7_48 block7_72)) (joinRanges (joinRanges block7_96 block7_120) (joinRanges block7_144 block7_168))) (joinRanges (joinRanges (joinRanges block7_192 block7_216) (joinRanges block7_240 block7_264)) (joinRanges (joinRanges block7_288 block7_312) (joinRanges block7_336 block7_360)))) (joinRanges (joinRanges (joinRanges block7_384 block7_408) (joinRanges block7_432 block7_456)) (joinRanges block7_480 block7_504))) i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_7

def codes11 (i : Nat) : Nat := packedCode 0x108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b208b200b1f8b0a0b098b090b1f8b1f0b1e8b090b088b080b088b080b078b130b128b120b1d8b1d0b1c8b070b068b060b118b110b108b000000000000108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b208b200b1f8b0a0b098b090b1f8b1f0b1e8b090b088b080b088b080b078b130b128b120b1d8b1d0b1c8b070b068b060b118b110b108b000000000000108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b208b200b1f8b0a0b098b090b1f8b1f0b1e8b090b088b080b088b080b078b130b128b120b1d8b1d0b1c8b070b068b060b118b110b108b000000000000108b100b0f8b100b0f8b0f0b048b040b038b0f0b0e8b0e0b2f8b2f0b2e8b240b238b230b028b020b018b180b178b170b018b010b008b010b008b000b000000000000000b158b150b0184010400840a0b098b090b018401040084090b088b080b088b080b078b001d00000000018401040084000000000000018401040084000000000000 i
private def rows11 (i : Nat) := finiteRow 11 undefined i (codes11 i)

set_option maxRecDepth 4096 in
private theorem block11_0 : VerifiedRange rows11 0 24 :=
  verifyBlock rows11 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_24 : VerifiedRange rows11 24 48 :=
  verifyBlock rows11 24 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_48 : VerifiedRange rows11 48 72 :=
  verifyBlock rows11 48 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_72 : VerifiedRange rows11 72 96 :=
  verifyBlock rows11 72 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_96 : VerifiedRange rows11 96 120 :=
  verifyBlock rows11 96 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_120 : VerifiedRange rows11 120 144 :=
  verifyBlock rows11 120 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_144 : VerifiedRange rows11 144 168 :=
  verifyBlock rows11 144 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_168 : VerifiedRange rows11 168 192 :=
  verifyBlock rows11 168 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_192 : VerifiedRange rows11 192 216 :=
  verifyBlock rows11 192 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_216 : VerifiedRange rows11 216 240 :=
  verifyBlock rows11 216 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block11_240 : VerifiedRange rows11 240 264 :=
  verifyBlock rows11 240 24 (by decide +kernel)

theorem small_prime_11 : ∀ i : Fin 264, finiteRow 11 undefined i.val (codes11 i.val) = true := by
  intro i
  exact (joinRanges (joinRanges (joinRanges (joinRanges block11_0 block11_24) (joinRanges block11_48 block11_72)) (joinRanges (joinRanges block11_96 block11_120) (joinRanges block11_144 block11_168))) (joinRanges (joinRanges block11_192 block11_216) block11_240)) i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_11

def codes13 (i : Nat) : Nat := packedCode 0x1f0d1e8d1e0d000000000000090d088d080d048d040d038d000d338d330d088d080d078d1e0d1d8d1d0d268d260d258d150d148d140d108d100d0f8d0c0d0b8d0b0d2e8d2e0d2d8d100d0f8d0f0d018401040084000000000000 i
private def rows13 (i : Nat) := finiteRow 13 undefined i (codes13 i)

set_option maxRecDepth 4096 in
private theorem block13_0 : VerifiedRange rows13 0 24 :=
  verifyBlock rows13 0 24 (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem block13_24 : VerifiedRange rows13 24 45 :=
  verifyBlock rows13 24 21 (by decide +kernel)

theorem small_prime_13 : ∀ i : Fin 45, finiteRow 13 undefined i.val (codes13 i.val) = true := by
  intro i
  exact (joinRanges block13_0 block13_24) i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_13

def codes17 (i : Nat) : Nat := packedCode 0x1121912111049104110391000000000000 i
private def rows17 (i : Nat) := finiteRow 17 undefined i (codes17 i)

set_option maxRecDepth 4096 in
private theorem block17_0 : VerifiedRange rows17 0 9 :=
  verifyBlock rows17 0 9 (by decide +kernel)

theorem small_prime_17 : ∀ i : Fin 9, finiteRow 17 undefined i.val (codes17 i.val) = true := by
  intro i
  exact block17_0 i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_17

def codes19 (i : Nat) : Nat := packedCode 0x0 i
private def rows19 (i : Nat) := finiteRow 19 undefined i (codes19 i)

set_option maxRecDepth 4096 in
private theorem block19_0 : VerifiedRange rows19 0 3 :=
  verifyBlock rows19 0 3 (by decide +kernel)

theorem small_prime_19 : ∀ i : Fin 3, finiteRow 19 undefined i.val (codes19 i.val) = true := by
  intro i
  exact block19_0 i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_19

def codes23 (i : Nat) : Nat := packedCode 0x0 i
private def rows23 (i : Nat) := finiteRow 23 undefined i (codes23 i)

set_option maxRecDepth 4096 in
private theorem block23_0 : VerifiedRange rows23 0 3 :=
  verifyBlock rows23 0 3 (by decide +kernel)

theorem small_prime_23 : ∀ i : Fin 3, finiteRow 23 undefined i.val (codes23 i.val) = true := by
  intro i
  exact block23_0 i.val (Nat.zero_le _) i.isLt

#print axioms small_prime_23

end OMA.EricksonBoundary
