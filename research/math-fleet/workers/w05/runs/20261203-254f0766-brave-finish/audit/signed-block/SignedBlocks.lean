import Mathlib.Data.Nat.BitIndices
import Lean.Elab.Tactic.Omega

namespace OMA.CoinSignedBlocks489584

/-- Both integer masks use disjoint bit positions below 11, at most three each. -/
def MaskOK (p n : ℕ) : Prop :=
  p < 2048 ∧ n < 2048 ∧ p &&& n = 0 ∧
  p.bitIndices.length ≤ 3 ∧ n.bitIndices.length ≤ 3

instance (p n : ℕ) : Decidable (MaskOK p n) := by unfold MaskOK; infer_instance

def Encodes (r : ℕ) : Prop :=
  ∃ p n c : ℕ, MaskOK p n ∧ c ≤ 1 ∧ r+n=p+2048*c

private def checks : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | r, w :: ws =>
    decide (MaskOK w.1 w.2 ∧ (r+w.2=w.1 ∨ r+w.2=w.1+2048)) &&
      checks (r+1) ws

private theorem sound {rows : List (ℕ × ℕ)} {start r : ℕ}
    (hc : checks start rows = true)
    (hlo : start ≤ r) (hhi : r < start+rows.length) : Encodes r := by
  induction rows generalizing start with
  | nil => simp at hhi; omega
  | cons w ws ih =>
    simp only [checks, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases he : r = start
    · subst r
      rcases hc.1.2 with e | e
      · exact ⟨w.1, w.2, 0, hc.1.1, by decide, by simpa using e⟩
      · exact ⟨w.1, w.2, 1, hc.1.1, by decide, by simpa using e⟩
    · apply ih hc.2 (by omega)
      simp only [List.length_cons] at hhi
      omega

private def rows0 : List (ℕ × ℕ) := [(0,0), (1,0), (2,0), (4,1), (4,0), (5,0), (8,2), (8,1), (8,0), (9,0), (10,0), (12,1), (16,4), (16,3), (16,2), (16,1)]
private theorem chk0 : checks 0 rows0 = true := by decide +kernel
private theorem box0_16 {r : ℕ} (lo : 0 ≤ r) (hi : r < 16) : Encodes r :=
  sound chk0 lo (by change r < 16; exact hi)

private def rows16 : List (ℕ × ℕ) := [(16,0), (17,0), (18,0), (20,1), (20,0), (21,0), (24,2), (24,1), (32,8), (33,8), (32,6), (32,5), (32,4), (32,3), (32,2), (32,1)]
private theorem chk16 : checks 16 rows16 = true := by decide +kernel
private theorem box16_32 {r : ℕ} (lo : 16 ≤ r) (hi : r < 32) : Encodes r :=
  sound chk16 lo (by change r < 32; exact hi)

private def rows32 : List (ℕ × ℕ) := [(32,0), (33,0), (34,0), (36,1), (36,0), (37,0), (40,2), (40,1), (40,0), (41,0), (42,0), (48,5), (48,4), (48,3), (48,2), (48,1)]
private theorem chk32 : checks 32 rows32 = true := by decide +kernel
private theorem box32_48 {r : ℕ} (lo : 32 ≤ r) (hi : r < 48) : Encodes r :=
  sound chk32 lo (by change r < 48; exact hi)

private def rows48 : List (ℕ × ℕ) := [(64,16), (65,16), (66,16), (68,17), (64,12), (65,12), (64,10), (64,9), (64,8), (65,8), (64,6), (64,5), (64,4), (64,3), (64,2), (64,1)]
private theorem chk48 : checks 48 rows48 = true := by decide +kernel
private theorem box48_64 {r : ℕ} (lo : 48 ≤ r) (hi : r < 64) : Encodes r :=
  sound chk48 lo (by change r < 64; exact hi)

private def rows64 : List (ℕ × ℕ) := [(64,0), (65,0), (66,0), (68,1), (68,0), (69,0), (72,2), (72,1), (72,0), (73,0), (74,0), (80,5), (80,4), (80,3), (80,2), (80,1)]
private theorem chk64 : checks 64 rows64 = true := by decide +kernel
private theorem box64_80 {r : ℕ} (lo : 64 ≤ r) (hi : r < 80) : Encodes r :=
  sound chk64 lo (by change r < 80; exact hi)

private def rows80 : List (ℕ × ℕ) := [(80,0), (81,0), (82,0), (84,1), (84,0), (88,3), (96,10), (96,9), (96,8), (129,40), (96,6), (96,5), (96,4), (96,3), (96,2), (96,1)]
private theorem chk80 : checks 80 rows80 = true := by decide +kernel
private theorem box80_96 {r : ℕ} (lo : 80 ≤ r) (hi : r < 96) : Encodes r :=
  sound chk80 lo (by change r < 96; exact hi)

private def rows96 : List (ℕ × ℕ) := [(128,32), (129,32), (130,32), (132,33), (132,32), (133,32), (136,34), (136,33), (128,24), (129,24), (130,24), (128,21), (128,20), (129,20), (128,18), (128,17)]
private theorem chk96 : checks 96 rows96 = true := by decide +kernel
private theorem box96_112 {r : ℕ} (lo : 96 ≤ r) (hi : r < 112) : Encodes r :=
  sound chk96 lo (by change r < 112; exact hi)

private def rows112 : List (ℕ × ℕ) := [(128,16), (129,16), (130,16), (132,17), (128,12), (129,12), (128,10), (128,9), (128,8), (129,8), (128,6), (128,5), (128,4), (128,3), (128,2), (128,1)]
private theorem chk112 : checks 112 rows112 = true := by decide +kernel
private theorem box112_128 {r : ℕ} (lo : 112 ≤ r) (hi : r < 128) : Encodes r :=
  sound chk112 lo (by change r < 128; exact hi)

private def rows128 : List (ℕ × ℕ) := [(128,0), (129,0), (130,0), (132,1), (132,0), (133,0), (136,2), (136,1), (136,0), (137,0), (138,0), (144,5), (144,4), (144,3), (144,2), (144,1)]
private theorem chk128 : checks 128 rows128 = true := by decide +kernel
private theorem box128_144 {r : ℕ} (lo : 128 ≤ r) (hi : r < 144) : Encodes r :=
  sound chk128 lo (by change r < 144; exact hi)

private def rows144 : List (ℕ × ℕ) := [(144,0), (145,0), (146,0), (148,1), (148,0), (152,3), (160,10), (160,9), (160,8), (161,8), (160,6), (160,5), (160,4), (160,3), (160,2), (160,1)]
private theorem chk144 : checks 144 rows144 = true := by decide +kernel
private theorem box144_160 {r : ℕ} (lo : 144 ≤ r) (hi : r < 160) : Encodes r :=
  sound chk144 lo (by change r < 160; exact hi)

private def rows160 : List (ℕ × ℕ) := [(160,0), (161,0), (162,0), (164,1), (164,0), (168,3), (168,2), (168,1), (168,0), (193,24), (176,6), (176,5), (192,20), (176,3), (192,18), (192,17)]
private theorem chk160 : checks 160 rows160 = true := by decide +kernel
private theorem box160_176 {r : ℕ} (lo : 160 ≤ r) (hi : r < 176) : Encodes r :=
  sound chk160 lo (by change r < 176; exact hi)

private def rows176 : List (ℕ × ℕ) := [(192,16), (257,80), (258,80), (192,13), (192,12), (192,11), (192,10), (192,9), (192,8), (257,72), (192,6), (192,5), (192,4), (192,3), (192,2), (192,1)]
private theorem chk176 : checks 176 rows176 = true := by decide +kernel
private theorem box176_192 {r : ℕ} (lo : 176 ≤ r) (hi : r < 192) : Encodes r :=
  sound chk176 lo (by change r < 192; exact hi)

private def rows192 : List (ℕ × ℕ) := [(256,64), (257,64), (258,64), (260,65), (260,64), (261,64), (264,66), (264,65), (264,64), (265,64), (266,64), (208,5), (272,68), (208,3), (272,66), (272,65)]
private theorem chk192 : checks 192 rows192 = true := by decide +kernel
private theorem box192_208 {r : ℕ} (lo : 192 ≤ r) (hi : r < 208) : Encodes r :=
  sound chk192 lo (by change r < 208; exact hi)

private def rows208 : List (ℕ × ℕ) := [(256,48), (257,48), (258,48), (259,48), (260,48), (257,44), (256,42), (256,41), (256,40), (257,40), (258,40), (256,37), (256,36), (257,36), (256,34), (256,33)]
private theorem chk208 : checks 208 rows208 = true := by decide +kernel
private theorem box208_224 {r : ℕ} (lo : 208 ≤ r) (hi : r < 224) : Encodes r :=
  sound chk208 lo (by change r < 224; exact hi)

private def rows224 : List (ℕ × ℕ) := [(256,32), (257,32), (258,32), (260,33), (260,32), (261,32), (264,34), (264,33), (256,24), (257,24), (258,24), (256,21), (256,20), (257,20), (256,18), (256,17)]
private theorem chk224 : checks 224 rows224 = true := by decide +kernel
private theorem box224_240 {r : ℕ} (lo : 224 ≤ r) (hi : r < 240) : Encodes r :=
  sound chk224 lo (by change r < 240; exact hi)

private def rows240 : List (ℕ × ℕ) := [(256,16), (257,16), (258,16), (260,17), (256,12), (257,12), (256,10), (256,9), (256,8), (257,8), (256,6), (256,5), (256,4), (256,3), (256,2), (256,1)]
private theorem chk240 : checks 240 rows240 = true := by decide +kernel
private theorem box240_256 {r : ℕ} (lo : 240 ≤ r) (hi : r < 256) : Encodes r :=
  sound chk240 lo (by change r < 256; exact hi)

private def rows256 : List (ℕ × ℕ) := [(256,0), (257,0), (258,0), (260,1), (260,0), (261,0), (264,2), (264,1), (264,0), (265,0), (266,0), (272,5), (272,4), (272,3), (272,2), (272,1)]
private theorem chk256 : checks 256 rows256 = true := by decide +kernel
private theorem box256_272 {r : ℕ} (lo : 256 ≤ r) (hi : r < 272) : Encodes r :=
  sound chk256 lo (by change r < 272; exact hi)

private def rows272 : List (ℕ × ℕ) := [(272,0), (273,0), (274,0), (276,1), (276,0), (280,3), (288,10), (288,9), (288,8), (289,8), (288,6), (288,5), (288,4), (288,3), (288,2), (288,1)]
private theorem chk272 : checks 272 rows272 = true := by decide +kernel
private theorem box272_288 {r : ℕ} (lo : 272 ≤ r) (hi : r < 288) : Encodes r :=
  sound chk272 lo (by change r < 288; exact hi)

private def rows288 : List (ℕ × ℕ) := [(288,0), (289,0), (290,0), (292,1), (292,0), (296,3), (296,2), (296,1), (296,0), (321,24), (304,6), (304,5), (320,20), (304,3), (320,18), (320,17)]
private theorem chk288 : checks 288 rows288 = true := by decide +kernel
private theorem box288_304 {r : ℕ} (lo : 288 ≤ r) (hi : r < 304) : Encodes r :=
  sound chk288 lo (by change r < 304; exact hi)

private def rows304 : List (ℕ × ℕ) := [(320,16), (321,16), (322,16), (320,13), (320,12), (320,11), (320,10), (320,9), (320,8), (321,8), (320,6), (320,5), (320,4), (320,3), (320,2), (320,1)]
private theorem chk304 : checks 304 rows304 = true := by decide +kernel
private theorem box304_320 {r : ℕ} (lo : 304 ≤ r) (hi : r < 320) : Encodes r :=
  sound chk304 lo (by change r < 320; exact hi)

private def rows320 : List (ℕ × ℕ) := [(320,0), (321,0), (322,0), (324,1), (324,0), (328,3), (328,2), (328,1), (328,0), (521,192), (336,6), (336,5), (336,4), (336,3), (336,2), (336,1)]
private theorem chk320 : checks 320 rows320 = true := by decide +kernel
private theorem box320_336 {r : ℕ} (lo : 320 ≤ r) (hi : r < 336) : Encodes r :=
  sound chk320 lo (by change r < 336; exact hi)

private def rows336 : List (ℕ × ℕ) := [(336,0), (385,48), (386,48), (352,13), (352,12), (352,11), (352,10), (352,9), (384,40), (385,40), (352,6), (352,5), (384,36), (352,3), (384,34), (384,33)]
private theorem chk336 : checks 336 rows336 = true := by decide +kernel
private theorem box336_352 {r : ℕ} (lo : 336 ≤ r) (hi : r < 352) : Encodes r :=
  sound chk336 lo (by change r < 352; exact hi)

private def rows352 : List (ℕ × ℕ) := [(384,32), (513,160), (514,160), (388,33), (516,160), (517,160), (384,26), (384,25), (384,24), (385,24), (384,22), (384,21), (384,20), (384,19), (384,18), (384,17)]
private theorem chk352 : checks 352 rows352 = true := by decide +kernel
private theorem box352_368 {r : ℕ} (lo : 352 ≤ r) (hi : r < 368) : Encodes r :=
  sound chk352 lo (by change r < 368; exact hi)

private def rows368 : List (ℕ × ℕ) := [(384,16), (513,144), (514,144), (384,13), (384,12), (384,11), (384,10), (384,9), (384,8), (513,136), (384,6), (384,5), (384,4), (384,3), (384,2), (384,1)]
private theorem chk368 : checks 368 rows368 = true := by decide +kernel
private theorem box368_384 {r : ℕ} (lo : 368 ≤ r) (hi : r < 384) : Encodes r :=
  sound chk368 lo (by change r < 384; exact hi)

private def rows384 : List (ℕ × ℕ) := [(512,128), (513,128), (514,128), (516,129), (516,128), (517,128), (520,130), (520,129), (520,128), (521,128), (522,128), (400,5), (528,132), (400,3), (528,130), (528,129)]
private theorem chk384 : checks 384 rows384 = true := by decide +kernel
private theorem box384_400 {r : ℕ} (lo : 384 ≤ r) (hi : r < 400) : Encodes r :=
  sound chk384 lo (by change r < 400; exact hi)

private def rows400 : List (ℕ × ℕ) := [(528,128), (529,128), (530,128), (532,129), (532,128), (416,11), (416,10), (416,9), (544,136), (513,104), (416,6), (416,5), (544,132), (416,3), (544,130), (544,129)]
private theorem chk400 : checks 400 rows400 = true := by decide +kernel
private theorem box400_416 {r : ℕ} (lo : 400 ≤ r) (hi : r < 416) : Encodes r :=
  sound chk400 lo (by change r < 416; exact hi)

private def rows416 : List (ℕ × ℕ) := [(512,96), (513,96), (514,96), (515,96), (516,96), (517,96), (518,96), (520,97), (520,96), (513,88), (514,88), (448,21), (512,84), (513,84), (512,82), (512,81)]
private theorem chk416 : checks 416 rows416 = true := by decide +kernel
private theorem box416_432 {r : ℕ} (lo : 416 ≤ r) (hi : r < 432) : Encodes r :=
  sound chk416 lo (by change r < 432; exact hi)

private def rows432 : List (ℕ × ℕ) := [(512,80), (513,80), (514,80), (515,80), (516,80), (513,76), (512,74), (512,73), (512,72), (513,72), (514,72), (512,69), (512,68), (513,68), (512,66), (512,65)]
private theorem chk432 : checks 432 rows432 = true := by decide +kernel
private theorem box432_448 {r : ℕ} (lo : 432 ≤ r) (hi : r < 448) : Encodes r :=
  sound chk432 lo (by change r < 448; exact hi)

private def rows448 : List (ℕ × ℕ) := [(512,64), (513,64), (514,64), (516,65), (516,64), (517,64), (520,66), (520,65), (520,64), (521,64), (522,64), (524,65), (528,68), (513,52), (528,66), (528,65)]
private theorem chk448 : checks 448 rows448 = true := by decide +kernel
private theorem box448_464 {r : ℕ} (lo : 448 ≤ r) (hi : r < 464) : Encodes r :=
  sound chk448 lo (by change r < 464; exact hi)

private def rows464 : List (ℕ × ℕ) := [(512,48), (513,48), (514,48), (515,48), (516,48), (513,44), (512,42), (512,41), (512,40), (513,40), (514,40), (512,37), (512,36), (513,36), (512,34), (512,33)]
private theorem chk464 : checks 464 rows464 = true := by decide +kernel
private theorem box464_480 {r : ℕ} (lo : 464 ≤ r) (hi : r < 480) : Encodes r :=
  sound chk464 lo (by change r < 480; exact hi)

private def rows480 : List (ℕ × ℕ) := [(512,32), (513,32), (514,32), (516,33), (516,32), (517,32), (520,34), (520,33), (512,24), (513,24), (514,24), (512,21), (512,20), (513,20), (512,18), (512,17)]
private theorem chk480 : checks 480 rows480 = true := by decide +kernel
private theorem box480_496 {r : ℕ} (lo : 480 ≤ r) (hi : r < 496) : Encodes r :=
  sound chk480 lo (by change r < 496; exact hi)

private def rows496 : List (ℕ × ℕ) := [(512,16), (513,16), (514,16), (516,17), (512,12), (513,12), (512,10), (512,9), (512,8), (513,8), (512,6), (512,5), (512,4), (512,3), (512,2), (512,1)]
private theorem chk496 : checks 496 rows496 = true := by decide +kernel
private theorem box496_512 {r : ℕ} (lo : 496 ≤ r) (hi : r < 512) : Encodes r :=
  sound chk496 lo (by change r < 512; exact hi)

private def rows512 : List (ℕ × ℕ) := [(512,0), (513,0), (514,0), (516,1), (516,0), (517,0), (520,2), (520,1), (520,0), (521,0), (522,0), (528,5), (528,4), (528,3), (528,2), (528,1)]
private theorem chk512 : checks 512 rows512 = true := by decide +kernel
private theorem box512_528 {r : ℕ} (lo : 512 ≤ r) (hi : r < 528) : Encodes r :=
  sound chk512 lo (by change r < 528; exact hi)

private def rows528 : List (ℕ × ℕ) := [(528,0), (529,0), (530,0), (532,1), (532,0), (536,3), (544,10), (544,9), (544,8), (545,8), (544,6), (544,5), (544,4), (544,3), (544,2), (544,1)]
private theorem chk528 : checks 528 rows528 = true := by decide +kernel
private theorem box528_544 {r : ℕ} (lo : 528 ≤ r) (hi : r < 544) : Encodes r :=
  sound chk528 lo (by change r < 544; exact hi)

private def rows544 : List (ℕ × ℕ) := [(544,0), (545,0), (546,0), (548,1), (548,0), (552,3), (552,2), (552,1), (552,0), (577,24), (560,6), (560,5), (576,20), (560,3), (576,18), (576,17)]
private theorem chk544 : checks 544 rows544 = true := by decide +kernel
private theorem box544_560 {r : ℕ} (lo : 544 ≤ r) (hi : r < 560) : Encodes r :=
  sound chk544 lo (by change r < 560; exact hi)

private def rows560 : List (ℕ × ℕ) := [(576,16), (577,16), (578,16), (576,13), (576,12), (576,11), (576,10), (576,9), (576,8), (577,8), (576,6), (576,5), (576,4), (576,3), (576,2), (576,1)]
private theorem chk560 : checks 560 rows560 = true := by decide +kernel
private theorem box560_576 {r : ℕ} (lo : 560 ≤ r) (hi : r < 576) : Encodes r :=
  sound chk560 lo (by change r < 576; exact hi)

private def rows576 : List (ℕ × ℕ) := [(576,0), (577,0), (578,0), (580,1), (580,0), (584,3), (584,2), (584,1), (584,0), (73,1536), (592,6), (592,5), (592,4), (592,3), (592,2), (592,1)]
private theorem chk576 : checks 576 rows576 = true := by decide +kernel
private theorem box576_592 {r : ℕ} (lo : 576 ≤ r) (hi : r < 592) : Encodes r :=
  sound chk576 lo (by change r < 592; exact hi)

private def rows592 : List (ℕ × ℕ) := [(592,0), (641,48), (642,48), (608,13), (608,12), (608,11), (608,10), (608,9), (640,40), (641,40), (608,6), (608,5), (640,36), (608,3), (640,34), (640,33)]
private theorem chk592 : checks 592 rows592 = true := by decide +kernel
private theorem box592_608 {r : ℕ} (lo : 592 ≤ r) (hi : r < 608) : Encodes r :=
  sound chk592 lo (by change r < 608; exact hi)

private def rows608 : List (ℕ × ℕ) := [(640,32), (641,32), (642,32), (644,33), (644,32), (641,28), (640,26), (640,25), (640,24), (641,24), (640,22), (640,21), (640,20), (640,19), (640,18), (640,17)]
private theorem chk608 : checks 608 rows608 = true := by decide +kernel
private theorem box608_624 {r : ℕ} (lo : 608 ≤ r) (hi : r < 624) : Encodes r :=
  sound chk608 lo (by change r < 624; exact hi)

private def rows624 : List (ℕ × ℕ) := [(640,16), (641,16), (642,16), (640,13), (640,12), (640,11), (640,10), (640,9), (640,8), (641,8), (640,6), (640,5), (640,4), (640,3), (640,2), (640,1)]
private theorem chk624 : checks 624 rows624 = true := by decide +kernel
private theorem box624_640 {r : ℕ} (lo : 624 ≤ r) (hi : r < 640) : Encodes r :=
  sound chk624 lo (by change r < 640; exact hi)

private def rows640 : List (ℕ × ℕ) := [(640,0), (641,0), (642,0), (644,1), (644,0), (648,3), (648,2), (648,1), (648,0), (9,1408), (656,6), (656,5), (656,4), (656,3), (656,2), (656,1)]
private theorem chk640 : checks 640 rows640 = true := by decide +kernel
private theorem box640_656 {r : ℕ} (lo : 640 ≤ r) (hi : r < 656) : Encodes r :=
  sound chk640 lo (by change r < 656; exact hi)

private def rows656 : List (ℕ × ℕ) := [(656,0), (17,1408), (18,1408), (672,13), (672,12), (672,11), (672,10), (672,9), (672,8), (672,7), (672,6), (672,5), (672,4), (672,3), (672,2), (672,1)]
private theorem chk656 : checks 656 rows656 = true := by decide +kernel
private theorem box656_672 {r : ℕ} (lo : 656 ≤ r) (hi : r < 672) : Encodes r :=
  sound chk656 lo (by change r < 672; exact hi)

private def rows672 : List (ℕ × ℕ) := [(672,0), (769,96), (770,96), (772,97), (772,96), (37,1408), (704,26), (704,25), (704,24), (769,88), (704,22), (704,21), (704,20), (704,19), (704,18), (704,17)]
private theorem chk672 : checks 672 rows672 = true := by decide +kernel
private theorem box672_688 {r : ℕ} (lo : 672 ≤ r) (hi : r < 688) : Encodes r :=
  sound chk672 lo (by change r < 688; exact hi)

private def rows688 : List (ℕ × ℕ) := [(768,80), (769,80), (770,80), (704,13), (704,12), (704,11), (704,10), (704,9), (768,72), (769,72), (704,6), (704,5), (768,68), (704,3), (768,66), (768,65)]
private theorem chk688 : checks 688 rows688 = true := by decide +kernel
private theorem box688_704 {r : ℕ} (lo : 688 ≤ r) (hi : r < 704) : Encodes r :=
  sound chk688 lo (by change r < 704; exact hi)

private def rows704 : List (ℕ × ℕ) := [(768,64), (1025,320), (1026,320), (772,65), (1028,320), (5,1344), (776,66), (776,65), (1032,320), (9,1344), (10,1344), (784,69), (768,52), (769,52), (768,50), (768,49)]
private theorem chk704 : checks 704 rows704 = true := by decide +kernel
private theorem box704_720 {r : ℕ} (lo : 704 ≤ r) (hi : r < 720) : Encodes r :=
  sound chk704 lo (by change r < 720; exact hi)

private def rows720 : List (ℕ × ℕ) := [(768,48), (769,48), (770,48), (772,49), (768,44), (769,44), (768,42), (768,41), (768,40), (769,40), (768,38), (768,37), (768,36), (768,35), (768,34), (768,33)]
private theorem chk720 : checks 720 rows720 = true := by decide +kernel
private theorem box720_736 {r : ℕ} (lo : 720 ≤ r) (hi : r < 736) : Encodes r :=
  sound chk720 lo (by change r < 736; exact hi)

private def rows736 : List (ℕ × ℕ) := [(768,32), (1025,288), (1026,288), (772,33), (1028,288), (5,1312), (768,26), (768,25), (768,24), (769,24), (768,22), (768,21), (768,20), (768,19), (768,18), (768,17)]
private theorem chk736 : checks 736 rows736 = true := by decide +kernel
private theorem box736_752 {r : ℕ} (lo : 736 ≤ r) (hi : r < 752) : Encodes r :=
  sound chk736 lo (by change r < 752; exact hi)

private def rows752 : List (ℕ × ℕ) := [(768,16), (1025,272), (1026,272), (768,13), (768,12), (768,11), (768,10), (768,9), (768,8), (1025,264), (768,6), (768,5), (768,4), (768,3), (768,2), (768,1)]
private theorem chk752 : checks 752 rows752 = true := by decide +kernel
private theorem box752_768 {r : ℕ} (lo : 752 ≤ r) (hi : r < 768) : Encodes r :=
  sound chk752 lo (by change r < 768; exact hi)

private def rows768 : List (ℕ × ℕ) := [(1024,256), (1,1280), (2,1280), (3,1280), (4,1280), (5,1280), (6,1280), (1032,257), (8,1280), (9,1280), (10,1280), (784,5), (12,1280), (784,3), (1040,258), (1040,257)]
private theorem chk768 : checks 768 rows768 = true := by decide +kernel
private theorem box768_784 {r : ℕ} (lo : 768 ≤ r) (hi : r < 784) : Encodes r :=
  sound chk768 lo (by change r < 784; exact hi)

private def rows784 : List (ℕ × ℕ) := [(16,1280), (17,1280), (18,1280), (19,1280), (20,1280), (21,1280), (800,10), (800,9), (24,1280), (25,1280), (800,6), (800,5), (1056,260), (800,3), (1056,258), (1056,257)]
private theorem chk784 : checks 784 rows784 = true := by decide +kernel
private theorem box784_800 {r : ℕ} (lo : 784 ≤ r) (hi : r < 800) : Encodes r :=
  sound chk784 lo (by change r < 800; exact hi)

private def rows800 : List (ℕ × ℕ) := [(32,1280), (33,1280), (34,1280), (35,1280), (36,1280), (37,1280), (38,1280), (40,1281), (40,1280), (41,1280), (42,1280), (832,21), (832,20), (832,19), (832,18), (832,17)]
private theorem chk800 : checks 800 rows800 = true := by decide +kernel
private theorem box800_816 {r : ℕ} (lo : 800 ≤ r) (hi : r < 816) : Encodes r :=
  sound chk800 lo (by change r < 816; exact hi)

private def rows816 : List (ℕ × ℕ) := [(48,1280), (49,1280), (50,1280), (832,13), (832,12), (832,11), (832,10), (832,9), (1088,264), (65,1288), (832,6), (832,5), (1088,260), (832,3), (1088,258), (1088,257)]
private theorem chk816 : checks 816 rows816 = true := by decide +kernel
private theorem box816_832 {r : ℕ} (lo : 816 ≤ r) (hi : r < 832) : Encodes r :=
  sound chk816 lo (by change r < 832; exact hi)

private def rows832 : List (ℕ × ℕ) := [(64,1280), (65,1280), (66,1280), (3,1216), (68,1280), (5,1216), (6,1216), (72,1281), (72,1280), (9,1216), (10,1216), (11,1216), (12,1216), (13,1216), (80,1282), (80,1281)]
private theorem chk832 : checks 832 rows832 = true := by decide +kernel
private theorem box832_848 {r : ℕ} (lo : 832 ≤ r) (hi : r < 848) : Encodes r :=
  sound chk832 lo (by change r < 848; exact hi)

private def rows848 : List (ℕ × ℕ) := [(80,1280), (17,1216), (18,1216), (19,1216), (20,1216), (21,1216), (896,42), (896,41), (1024,168), (1025,168), (1026,168), (896,37), (1024,164), (1025,164), (1024,162), (1024,161)]
private theorem chk848 : checks 848 rows848 = true := by decide +kernel
private theorem box848_864 {r : ℕ} (lo : 848 ≤ r) (hi : r < 864) : Encodes r :=
  sound chk848 lo (by change r < 864; exact hi)

private def rows864 : List (ℕ × ℕ) := [(1024,160), (1025,160), (1026,160), (3,1184), (1028,160), (5,1184), (6,1184), (1032,161), (1032,160), (9,1184), (10,1184), (896,21), (1024,148), (1025,148), (1024,146), (1024,145)]
private theorem chk864 : checks 864 rows864 = true := by decide +kernel
private theorem box864_880 {r : ℕ} (lo : 864 ≤ r) (hi : r < 880) : Encodes r :=
  sound chk864 lo (by change r < 880; exact hi)

private def rows880 : List (ℕ × ℕ) := [(1024,144), (1025,144), (1026,144), (3,1168), (1028,144), (5,1168), (1024,138), (1024,137), (1024,136), (1025,136), (1026,136), (1024,133), (1024,132), (1025,132), (1024,130), (1024,129)]
private theorem chk880 : checks 880 rows880 = true := by decide +kernel
private theorem box880_896 {r : ℕ} (lo : 880 ≤ r) (hi : r < 896) : Encodes r :=
  sound chk880 lo (by change r < 896; exact hi)

private def rows896 : List (ℕ × ℕ) := [(1024,128), (1,1152), (2,1152), (3,1152), (4,1152), (5,1152), (6,1152), (1032,129), (8,1152), (9,1152), (10,1152), (11,1152), (12,1152), (13,1152), (1040,130), (1040,129)]
private theorem chk896 : checks 896 rows896 = true := by decide +kernel
private theorem box896_912 {r : ℕ} (lo : 896 ≤ r) (hi : r < 912) : Encodes r :=
  sound chk896 lo (by change r < 912; exact hi)

private def rows912 : List (ℕ × ℕ) := [(16,1152), (17,1152), (18,1152), (19,1152), (20,1152), (21,1152), (22,1152), (24,1153), (24,1152), (25,1152), (26,1152), (1056,133), (1056,132), (33,1156), (1056,130), (1056,129)]
private theorem chk912 : checks 912 rows912 = true := by decide +kernel
private theorem box912_928 {r : ℕ} (lo : 912 ≤ r) (hi : r < 928) : Encodes r :=
  sound chk912 lo (by change r < 928; exact hi)

private def rows928 : List (ℕ × ℕ) := [(32,1152), (33,1152), (34,1152), (3,1120), (36,1152), (5,1120), (6,1120), (40,1153), (40,1152), (9,1120), (10,1120), (11,1120), (1024,84), (1025,84), (1024,82), (1024,81)]
private theorem chk928 : checks 928 rows928 = true := by decide +kernel
private theorem box928_944 {r : ℕ} (lo : 928 ≤ r) (hi : r < 944) : Encodes r :=
  sound chk928 lo (by change r < 944; exact hi)

private def rows944 : List (ℕ × ℕ) := [(1024,80), (1025,80), (1026,80), (3,1104), (1028,80), (5,1104), (1024,74), (1024,73), (1024,72), (1025,72), (1026,72), (1024,69), (1024,68), (1025,68), (1024,66), (1024,65)]
private theorem chk944 : checks 944 rows944 = true := by decide +kernel
private theorem box944_960 {r : ℕ} (lo : 944 ≤ r) (hi : r < 960) : Encodes r :=
  sound chk944 lo (by change r < 960; exact hi)

private def rows960 : List (ℕ × ℕ) := [(1024,64), (1,1088), (2,1088), (3,1088), (4,1088), (5,1088), (6,1088), (1032,65), (8,1088), (9,1088), (10,1088), (11,1088), (12,1088), (13,1088), (1040,66), (1040,65)]
private theorem chk960 : checks 960 rows960 = true := by decide +kernel
private theorem box960_976 {r : ℕ} (lo : 960 ≤ r) (hi : r < 976) : Encodes r :=
  sound chk960 lo (by change r < 976; exact hi)

private def rows976 : List (ℕ × ℕ) := [(16,1088), (17,1088), (18,1088), (3,1072), (20,1088), (5,1072), (1024,42), (1024,41), (1024,40), (1025,40), (1026,40), (1024,37), (1024,36), (1025,36), (1024,34), (1024,33)]
private theorem chk976 : checks 976 rows976 = true := by decide +kernel
private theorem box976_992 {r : ℕ} (lo : 976 ≤ r) (hi : r < 992) : Encodes r :=
  sound chk976 lo (by change r < 992; exact hi)

private def rows992 : List (ℕ × ℕ) := [(1024,32), (1,1056), (2,1056), (3,1056), (4,1056), (5,1056), (6,1056), (1032,33), (8,1056), (9,1056), (10,1056), (1024,21), (1024,20), (1025,20), (1024,18), (1024,17)]
private theorem chk992 : checks 992 rows992 = true := by decide +kernel
private theorem box992_1008 {r : ℕ} (lo : 992 ≤ r) (hi : r < 1008) : Encodes r :=
  sound chk992 lo (by change r < 1008; exact hi)

private def rows1008 : List (ℕ × ℕ) := [(1024,16), (1,1040), (2,1040), (3,1040), (4,1040), (5,1040), (1024,10), (1024,9), (1024,8), (1,1032), (2,1032), (1024,5), (1024,4), (1,1028), (1024,2), (1024,1)]
private theorem chk1008 : checks 1008 rows1008 = true := by decide +kernel
private theorem box1008_1024 {r : ℕ} (lo : 1008 ≤ r) (hi : r < 1024) : Encodes r :=
  sound chk1008 lo (by change r < 1024; exact hi)

private def rows1024 : List (ℕ × ℕ) := [(0,1024), (1,1024), (2,1024), (3,1024), (4,1024), (5,1024), (6,1024), (8,1025), (8,1024), (9,1024), (10,1024), (12,1025), (12,1024), (17,1028), (16,1026), (16,1025)]
private theorem chk1024 : checks 1024 rows1024 = true := by decide +kernel
private theorem box1024_1040 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 1040) : Encodes r :=
  sound chk1024 lo (by change r < 1040; exact hi)

private def rows1040 : List (ℕ × ℕ) := [(16,1024), (17,1024), (18,1024), (20,1025), (20,1024), (21,1024), (24,1026), (24,1025), (24,1024), (33,1032), (34,1032), (1056,5), (32,1028), (33,1028), (32,1026), (32,1025)]
private theorem chk1040 : checks 1040 rows1040 = true := by decide +kernel
private theorem box1040_1056 {r : ℕ} (lo : 1040 ≤ r) (hi : r < 1056) : Encodes r :=
  sound chk1040 lo (by change r < 1056; exact hi)

private def rows1056 : List (ℕ × ℕ) := [(32,1024), (33,1024), (34,1024), (36,1025), (36,1024), (37,1024), (40,1026), (40,1025), (40,1024), (41,1024), (42,1024), (44,1025), (48,1028), (48,1027), (48,1026), (48,1025)]
private theorem chk1056 : checks 1056 rows1056 = true := by decide +kernel
private theorem box1056_1072 {r : ℕ} (lo : 1056 ≤ r) (hi : r < 1072) : Encodes r :=
  sound chk1056 lo (by change r < 1072; exact hi)

private def rows1072 : List (ℕ × ℕ) := [(48,1024), (65,1040), (66,1040), (52,1025), (68,1040), (65,1036), (1088,10), (1088,9), (64,1032), (65,1032), (66,1032), (1088,5), (64,1028), (65,1028), (64,1026), (64,1025)]
private theorem chk1072 : checks 1072 rows1072 = true := by decide +kernel
private theorem box1072_1088 {r : ℕ} (lo : 1072 ≤ r) (hi : r < 1088) : Encodes r :=
  sound chk1072 lo (by change r < 1088; exact hi)

private def rows1088 : List (ℕ × ℕ) := [(64,1024), (65,1024), (66,1024), (68,1025), (68,1024), (69,1024), (72,1026), (72,1025), (72,1024), (73,1024), (74,1024), (76,1025), (80,1028), (80,1027), (80,1026), (80,1025)]
private theorem chk1088 : checks 1088 rows1088 = true := by decide +kernel
private theorem box1088_1104 {r : ℕ} (lo : 1088 ≤ r) (hi : r < 1104) : Encodes r :=
  sound chk1088 lo (by change r < 1104; exact hi)

private def rows1104 : List (ℕ × ℕ) := [(80,1024), (81,1024), (82,1024), (84,1025), (84,1024), (88,1027), (88,1026), (88,1025), (96,1032), (97,1032), (96,1030), (96,1029), (96,1028), (96,1027), (96,1026), (96,1025)]
private theorem chk1104 : checks 1104 rows1104 = true := by decide +kernel
private theorem box1104_1120 {r : ℕ} (lo : 1104 ≤ r) (hi : r < 1120) : Encodes r :=
  sound chk1104 lo (by change r < 1120; exact hi)

private def rows1120 : List (ℕ × ℕ) := [(96,1024), (129,1056), (130,1056), (100,1025), (132,1056), (133,1056), (104,1026), (104,1025), (136,1056), (129,1048), (130,1048), (1152,21), (1152,20), (129,1044), (1152,18), (1152,17)]
private theorem chk1120 : checks 1120 rows1120 = true := by decide +kernel
private theorem box1120_1136 {r : ℕ} (lo : 1120 ≤ r) (hi : r < 1136) : Encodes r :=
  sound chk1120 lo (by change r < 1136; exact hi)

private def rows1136 : List (ℕ × ℕ) := [(128,1040), (129,1040), (130,1040), (131,1040), (132,1040), (129,1036), (1152,10), (1152,9), (128,1032), (129,1032), (130,1032), (1152,5), (128,1028), (129,1028), (128,1026), (128,1025)]
private theorem chk1136 : checks 1136 rows1136 = true := by decide +kernel
private theorem box1136_1152 {r : ℕ} (lo : 1136 ≤ r) (hi : r < 1152) : Encodes r :=
  sound chk1136 lo (by change r < 1152; exact hi)

private def rows1152 : List (ℕ × ℕ) := [(128,1024), (129,1024), (130,1024), (132,1025), (132,1024), (133,1024), (136,1026), (136,1025), (136,1024), (137,1024), (138,1024), (140,1025), (144,1028), (144,1027), (144,1026), (144,1025)]
private theorem chk1152 : checks 1152 rows1152 = true := by decide +kernel
private theorem box1152_1168 {r : ℕ} (lo : 1152 ≤ r) (hi : r < 1168) : Encodes r :=
  sound chk1152 lo (by change r < 1168; exact hi)

private def rows1168 : List (ℕ × ℕ) := [(144,1024), (145,1024), (146,1024), (148,1025), (148,1024), (21,896), (152,1026), (152,1025), (160,1032), (161,1032), (160,1030), (160,1029), (160,1028), (160,1027), (160,1026), (160,1025)]
private theorem chk1168 : checks 1168 rows1168 = true := by decide +kernel
private theorem box1168_1184 {r : ℕ} (lo : 1168 ≤ r) (hi : r < 1184) : Encodes r :=
  sound chk1168 lo (by change r < 1184; exact hi)

private def rows1184 : List (ℕ × ℕ) := [(160,1024), (161,1024), (162,1024), (164,1025), (164,1024), (37,896), (168,1026), (168,1025), (168,1024), (41,896), (42,896), (176,1029), (176,1028), (176,1027), (176,1026), (176,1025)]
private theorem chk1184 : checks 1184 rows1184 = true := by decide +kernel
private theorem box1184_1200 {r : ℕ} (lo : 1184 ≤ r) (hi : r < 1200) : Encodes r :=
  sound chk1184 lo (by change r < 1200; exact hi)

private def rows1200 : List (ℕ × ℕ) := [(192,1040), (193,1040), (194,1040), (196,1041), (192,1036), (193,1036), (192,1034), (192,1033), (192,1032), (193,1032), (192,1030), (192,1029), (192,1028), (192,1027), (192,1026), (192,1025)]
private theorem chk1200 : checks 1200 rows1200 = true := by decide +kernel
private theorem box1200_1216 {r : ℕ} (lo : 1200 ≤ r) (hi : r < 1216) : Encodes r :=
  sound chk1200 lo (by change r < 1216; exact hi)

private def rows1216 : List (ℕ × ℕ) := [(192,1024), (257,1088), (258,1088), (3,832), (260,1088), (5,832), (6,832), (200,1025), (264,1088), (9,832), (10,832), (11,832), (12,832), (13,832), (208,1026), (208,1025)]
private theorem chk1216 : checks 1216 rows1216 = true := by decide +kernel
private theorem box1216_1232 {r : ℕ} (lo : 1216 ≤ r) (hi : r < 1232) : Encodes r :=
  sound chk1216 lo (by change r < 1232; exact hi)

private def rows1232 : List (ℕ × ℕ) := [(272,1088), (17,832), (18,832), (19,832), (20,832), (21,832), (1280,42), (1280,41), (1280,40), (257,1064), (258,1064), (1280,37), (1280,36), (257,1060), (1280,34), (1280,33)]
private theorem chk1232 : checks 1232 rows1232 = true := by decide +kernel
private theorem box1232_1248 {r : ℕ} (lo : 1232 ≤ r) (hi : r < 1248) : Encodes r :=
  sound chk1232 lo (by change r < 1248; exact hi)

private def rows1248 : List (ℕ × ℕ) := [(256,1056), (257,1056), (258,1056), (3,800), (260,1056), (5,800), (6,800), (264,1057), (264,1056), (9,800), (10,800), (1280,21), (1280,20), (257,1044), (1280,18), (1280,17)]
private theorem chk1248 : checks 1248 rows1248 = true := by decide +kernel
private theorem box1248_1264 {r : ℕ} (lo : 1248 ≤ r) (hi : r < 1264) : Encodes r :=
  sound chk1248 lo (by change r < 1264; exact hi)

private def rows1264 : List (ℕ × ℕ) := [(256,1040), (257,1040), (258,1040), (3,784), (260,1040), (5,784), (1280,10), (1280,9), (256,1032), (257,1032), (258,1032), (1280,5), (256,1028), (257,1028), (256,1026), (256,1025)]
private theorem chk1264 : checks 1264 rows1264 = true := by decide +kernel
private theorem box1264_1280 {r : ℕ} (lo : 1264 ≤ r) (hi : r < 1280) : Encodes r :=
  sound chk1264 lo (by change r < 1280; exact hi)

private def rows1280 : List (ℕ × ℕ) := [(256,1024), (1,768), (2,768), (3,768), (4,768), (5,768), (6,768), (264,1025), (8,768), (9,768), (10,768), (11,768), (12,768), (13,768), (272,1026), (272,1025)]
private theorem chk1280 : checks 1280 rows1280 = true := by decide +kernel
private theorem box1280_1296 {r : ℕ} (lo : 1280 ≤ r) (hi : r < 1296) : Encodes r :=
  sound chk1280 lo (by change r < 1296; exact hi)

private def rows1296 : List (ℕ × ℕ) := [(16,768), (17,768), (18,768), (19,768), (20,768), (21,768), (22,768), (24,769), (24,768), (25,768), (26,768), (288,1029), (288,1028), (33,772), (288,1026), (288,1025)]
private theorem chk1296 : checks 1296 rows1296 = true := by decide +kernel
private theorem box1296_1312 {r : ℕ} (lo : 1296 ≤ r) (hi : r < 1312) : Encodes r :=
  sound chk1296 lo (by change r < 1312; exact hi)

private def rows1312 : List (ℕ × ℕ) := [(32,768), (33,768), (34,768), (35,768), (36,768), (37,768), (38,768), (40,769), (40,768), (41,768), (42,768), (44,769), (44,768), (49,772), (48,770), (48,769)]
private theorem chk1312 : checks 1312 rows1312 = true := by decide +kernel
private theorem box1312_1328 {r : ℕ} (lo : 1312 ≤ r) (hi : r < 1328) : Encodes r :=
  sound chk1312 lo (by change r < 1328; exact hi)

private def rows1328 : List (ℕ × ℕ) := [(48,768), (49,768), (50,768), (52,769), (52,768), (69,784), (320,1034), (320,1033), (320,1032), (65,776), (66,776), (320,1029), (320,1028), (65,772), (320,1026), (320,1025)]
private theorem chk1328 : checks 1328 rows1328 = true := by decide +kernel
private theorem box1328_1344 {r : ℕ} (lo : 1328 ≤ r) (hi : r < 1344) : Encodes r :=
  sound chk1328 lo (by change r < 1344; exact hi)

private def rows1344 : List (ℕ × ℕ) := [(64,768), (65,768), (66,768), (3,704), (68,768), (5,704), (6,704), (72,769), (72,768), (9,704), (10,704), (11,704), (12,704), (13,704), (80,770), (80,769)]
private theorem chk1344 : checks 1344 rows1344 = true := by decide +kernel
private theorem box1344_1360 {r : ℕ} (lo : 1344 ≤ r) (hi : r < 1360) : Encodes r :=
  sound chk1344 lo (by change r < 1360; exact hi)

private def rows1360 : List (ℕ × ℕ) := [(80,768), (17,704), (18,704), (19,704), (20,704), (21,704), (22,704), (88,769), (24,704), (25,704), (26,704), (352,1029), (96,772), (97,772), (96,770), (96,769)]
private theorem chk1360 : checks 1360 rows1360 = true := by decide +kernel
private theorem box1360_1376 {r : ℕ} (lo : 1360 ≤ r) (hi : r < 1376) : Encodes r :=
  sound chk1360 lo (by change r < 1376; exact hi)

private def rows1376 : List (ℕ × ℕ) := [(0,672), (1,672), (2,672), (3,672), (4,672), (5,672), (6,672), (7,672), (8,672), (9,672), (10,672), (11,672), (12,672), (13,672), (384,1042), (384,1041)]
private theorem chk1376 : checks 1376 rows1376 = true := by decide +kernel
private theorem box1376_1392 {r : ℕ} (lo : 1376 ≤ r) (hi : r < 1392) : Encodes r :=
  sound chk1376 lo (by change r < 1392; exact hi)

private def rows1392 : List (ℕ × ℕ) := [(0,656), (1,656), (2,656), (3,656), (4,656), (5,656), (6,656), (384,1033), (0,648), (1,648), (2,648), (3,648), (0,644), (1,644), (0,642), (0,641)]
private theorem chk1392 : checks 1392 rows1392 = true := by decide +kernel
private theorem box1392_1408 {r : ℕ} (lo : 1392 ≤ r) (hi : r < 1408) : Encodes r :=
  sound chk1392 lo (by change r < 1408; exact hi)

private def rows1408 : List (ℕ × ℕ) := [(0,640), (1,640), (2,640), (3,640), (4,640), (5,640), (6,640), (8,641), (8,640), (9,640), (10,640), (11,640), (12,640), (13,640), (16,642), (16,641)]
private theorem chk1408 : checks 1408 rows1408 = true := by decide +kernel
private theorem box1408_1424 {r : ℕ} (lo : 1408 ≤ r) (hi : r < 1424) : Encodes r :=
  sound chk1408 lo (by change r < 1424; exact hi)

private def rows1424 : List (ℕ × ℕ) := [(16,640), (17,640), (18,640), (19,640), (20,640), (21,640), (22,640), (24,641), (24,640), (25,640), (26,640), (28,641), (32,644), (33,644), (32,642), (32,641)]
private theorem chk1424 : checks 1424 rows1424 = true := by decide +kernel
private theorem box1424_1440 {r : ℕ} (lo : 1424 ≤ r) (hi : r < 1440) : Encodes r :=
  sound chk1424 lo (by change r < 1440; exact hi)

private def rows1440 : List (ℕ × ℕ) := [(32,640), (33,640), (34,640), (3,608), (36,640), (5,608), (6,608), (40,641), (40,640), (9,608), (10,608), (11,608), (12,608), (13,608), (48,642), (48,641)]
private theorem chk1440 : checks 1440 rows1440 = true := by decide +kernel
private theorem box1440_1456 {r : ℕ} (lo : 1440 ≤ r) (hi : r < 1456) : Encodes r :=
  sound chk1440 lo (by change r < 1456; exact hi)

private def rows1456 : List (ℕ × ℕ) := [(0,592), (1,592), (2,592), (3,592), (4,592), (5,592), (6,592), (1536,73), (0,584), (1,584), (2,584), (3,584), (0,580), (1,580), (0,578), (0,577)]
private theorem chk1456 : checks 1456 rows1456 = true := by decide +kernel
private theorem box1456_1472 {r : ℕ} (lo : 1456 ≤ r) (hi : r < 1472) : Encodes r :=
  sound chk1456 lo (by change r < 1472; exact hi)

private def rows1472 : List (ℕ × ℕ) := [(0,576), (1,576), (2,576), (3,576), (4,576), (5,576), (6,576), (8,577), (8,576), (9,576), (10,576), (11,576), (12,576), (13,576), (16,578), (16,577)]
private theorem chk1472 : checks 1472 rows1472 = true := by decide +kernel
private theorem box1472_1488 {r : ℕ} (lo : 1472 ≤ r) (hi : r < 1488) : Encodes r :=
  sound chk1472 lo (by change r < 1488; exact hi)

private def rows1488 : List (ℕ × ℕ) := [(16,576), (17,576), (18,576), (3,560), (20,576), (5,560), (6,560), (24,577), (0,552), (1,552), (2,552), (3,552), (0,548), (1,548), (0,546), (0,545)]
private theorem chk1488 : checks 1488 rows1488 = true := by decide +kernel
private theorem box1488_1504 {r : ℕ} (lo : 1488 ≤ r) (hi : r < 1504) : Encodes r :=
  sound chk1488 lo (by change r < 1504; exact hi)

private def rows1504 : List (ℕ × ℕ) := [(0,544), (1,544), (2,544), (3,544), (4,544), (5,544), (6,544), (8,545), (8,544), (9,544), (10,544), (3,536), (0,532), (1,532), (0,530), (0,529)]
private theorem chk1504 : checks 1504 rows1504 = true := by decide +kernel
private theorem box1504_1520 {r : ℕ} (lo : 1504 ≤ r) (hi : r < 1520) : Encodes r :=
  sound chk1504 lo (by change r < 1520; exact hi)

private def rows1520 : List (ℕ × ℕ) := [(0,528), (1,528), (2,528), (3,528), (4,528), (5,528), (0,522), (0,521), (0,520), (1,520), (2,520), (0,517), (0,516), (1,516), (0,514), (0,513)]
private theorem chk1520 : checks 1520 rows1520 = true := by decide +kernel
private theorem box1520_1536 {r : ℕ} (lo : 1520 ≤ r) (hi : r < 1536) : Encodes r :=
  sound chk1520 lo (by change r < 1536; exact hi)

private def rows1536 : List (ℕ × ℕ) := [(0,512), (1,512), (2,512), (3,512), (4,512), (5,512), (6,512), (8,513), (8,512), (9,512), (10,512), (12,513), (12,512), (17,516), (16,514), (16,513)]
private theorem chk1536 : checks 1536 rows1536 = true := by decide +kernel
private theorem box1536_1552 {r : ℕ} (lo : 1536 ≤ r) (hi : r < 1552) : Encodes r :=
  sound chk1536 lo (by change r < 1552; exact hi)

private def rows1552 : List (ℕ × ℕ) := [(16,512), (17,512), (18,512), (20,513), (20,512), (21,512), (24,514), (24,513), (24,512), (33,520), (34,520), (32,517), (32,516), (33,516), (32,514), (32,513)]
private theorem chk1552 : checks 1552 rows1552 = true := by decide +kernel
private theorem box1552_1568 {r : ℕ} (lo : 1552 ≤ r) (hi : r < 1568) : Encodes r :=
  sound chk1552 lo (by change r < 1568; exact hi)

private def rows1568 : List (ℕ × ℕ) := [(32,512), (33,512), (34,512), (36,513), (36,512), (37,512), (40,514), (40,513), (40,512), (41,512), (42,512), (44,513), (48,516), (48,515), (48,514), (48,513)]
private theorem chk1568 : checks 1568 rows1568 = true := by decide +kernel
private theorem box1568_1584 {r : ℕ} (lo : 1568 ≤ r) (hi : r < 1584) : Encodes r :=
  sound chk1568 lo (by change r < 1584; exact hi)

private def rows1584 : List (ℕ × ℕ) := [(48,512), (65,528), (66,528), (52,513), (68,528), (65,524), (64,522), (64,521), (64,520), (65,520), (66,520), (64,517), (64,516), (65,516), (64,514), (64,513)]
private theorem chk1584 : checks 1584 rows1584 = true := by decide +kernel
private theorem box1584_1600 {r : ℕ} (lo : 1584 ≤ r) (hi : r < 1600) : Encodes r :=
  sound chk1584 lo (by change r < 1600; exact hi)

private def rows1600 : List (ℕ × ℕ) := [(64,512), (65,512), (66,512), (68,513), (68,512), (69,512), (72,514), (72,513), (72,512), (73,512), (74,512), (76,513), (80,516), (80,515), (80,514), (80,513)]
private theorem chk1600 : checks 1600 rows1600 = true := by decide +kernel
private theorem box1600_1616 {r : ℕ} (lo : 1600 ≤ r) (hi : r < 1616) : Encodes r :=
  sound chk1600 lo (by change r < 1616; exact hi)

private def rows1616 : List (ℕ × ℕ) := [(80,512), (81,512), (82,512), (84,513), (84,512), (21,448), (88,514), (88,513), (96,520), (97,520), (96,518), (96,517), (96,516), (96,515), (96,514), (96,513)]
private theorem chk1616 : checks 1616 rows1616 = true := by decide +kernel
private theorem box1616_1632 {r : ℕ} (lo : 1616 ≤ r) (hi : r < 1632) : Encodes r :=
  sound chk1616 lo (by change r < 1632; exact hi)

private def rows1632 : List (ℕ × ℕ) := [(96,512), (129,544), (130,544), (3,416), (132,544), (5,416), (6,416), (104,513), (136,544), (9,416), (10,416), (11,416), (128,532), (129,532), (128,530), (128,529)]
private theorem chk1632 : checks 1632 rows1632 = true := by decide +kernel
private theorem box1632_1648 {r : ℕ} (lo : 1632 ≤ r) (hi : r < 1648) : Encodes r :=
  sound chk1632 lo (by change r < 1648; exact hi)

private def rows1648 : List (ℕ × ℕ) := [(128,528), (129,528), (130,528), (3,400), (132,528), (5,400), (128,522), (128,521), (128,520), (129,520), (130,520), (128,517), (128,516), (129,516), (128,514), (128,513)]
private theorem chk1648 : checks 1648 rows1648 = true := by decide +kernel
private theorem box1648_1664 {r : ℕ} (lo : 1648 ≤ r) (hi : r < 1664) : Encodes r :=
  sound chk1648 lo (by change r < 1664; exact hi)

private def rows1664 : List (ℕ × ℕ) := [(128,512), (1,384), (2,384), (3,384), (4,384), (5,384), (6,384), (136,513), (8,384), (9,384), (10,384), (11,384), (12,384), (13,384), (144,514), (144,513)]
private theorem chk1664 : checks 1664 rows1664 = true := by decide +kernel
private theorem box1664_1680 {r : ℕ} (lo : 1664 ≤ r) (hi : r < 1680) : Encodes r :=
  sound chk1664 lo (by change r < 1680; exact hi)

private def rows1680 : List (ℕ × ℕ) := [(16,384), (17,384), (18,384), (19,384), (20,384), (21,384), (22,384), (24,385), (24,384), (25,384), (26,384), (160,517), (160,516), (33,388), (160,514), (160,513)]
private theorem chk1680 : checks 1680 rows1680 = true := by decide +kernel
private theorem box1680_1696 {r : ℕ} (lo : 1680 ≤ r) (hi : r < 1696) : Encodes r :=
  sound chk1680 lo (by change r < 1696; exact hi)

private def rows1696 : List (ℕ × ℕ) := [(32,384), (33,384), (34,384), (3,352), (36,384), (5,352), (6,352), (40,385), (40,384), (9,352), (10,352), (11,352), (12,352), (13,352), (48,386), (48,385)]
private theorem chk1696 : checks 1696 rows1696 = true := by decide +kernel
private theorem box1696_1712 {r : ℕ} (lo : 1696 ≤ r) (hi : r < 1712) : Encodes r :=
  sound chk1696 lo (by change r < 1712; exact hi)

private def rows1712 : List (ℕ × ℕ) := [(0,336), (1,336), (2,336), (3,336), (4,336), (5,336), (6,336), (192,521), (0,328), (1,328), (2,328), (3,328), (0,324), (1,324), (0,322), (0,321)]
private theorem chk1712 : checks 1712 rows1712 = true := by decide +kernel
private theorem box1712_1728 {r : ℕ} (lo : 1712 ≤ r) (hi : r < 1728) : Encodes r :=
  sound chk1712 lo (by change r < 1728; exact hi)

private def rows1728 : List (ℕ × ℕ) := [(0,320), (1,320), (2,320), (3,320), (4,320), (5,320), (6,320), (8,321), (8,320), (9,320), (10,320), (11,320), (12,320), (13,320), (16,322), (16,321)]
private theorem chk1728 : checks 1728 rows1728 = true := by decide +kernel
private theorem box1728_1744 {r : ℕ} (lo : 1728 ≤ r) (hi : r < 1744) : Encodes r :=
  sound chk1728 lo (by change r < 1744; exact hi)

private def rows1744 : List (ℕ × ℕ) := [(16,320), (17,320), (18,320), (3,304), (20,320), (5,304), (6,304), (24,321), (0,296), (1,296), (2,296), (3,296), (0,292), (1,292), (0,290), (0,289)]
private theorem chk1744 : checks 1744 rows1744 = true := by decide +kernel
private theorem box1744_1760 {r : ℕ} (lo : 1744 ≤ r) (hi : r < 1760) : Encodes r :=
  sound chk1744 lo (by change r < 1760; exact hi)

private def rows1760 : List (ℕ × ℕ) := [(0,288), (1,288), (2,288), (3,288), (4,288), (5,288), (6,288), (8,289), (8,288), (9,288), (10,288), (3,280), (0,276), (1,276), (0,274), (0,273)]
private theorem chk1760 : checks 1760 rows1760 = true := by decide +kernel
private theorem box1760_1776 {r : ℕ} (lo : 1760 ≤ r) (hi : r < 1776) : Encodes r :=
  sound chk1760 lo (by change r < 1776; exact hi)

private def rows1776 : List (ℕ × ℕ) := [(0,272), (1,272), (2,272), (3,272), (4,272), (5,272), (0,266), (0,265), (0,264), (1,264), (2,264), (0,261), (0,260), (1,260), (0,258), (0,257)]
private theorem chk1776 : checks 1776 rows1776 = true := by decide +kernel
private theorem box1776_1792 {r : ℕ} (lo : 1776 ≤ r) (hi : r < 1792) : Encodes r :=
  sound chk1776 lo (by change r < 1792; exact hi)

private def rows1792 : List (ℕ × ℕ) := [(0,256), (1,256), (2,256), (3,256), (4,256), (5,256), (6,256), (8,257), (8,256), (9,256), (10,256), (12,257), (12,256), (17,260), (16,258), (16,257)]
private theorem chk1792 : checks 1792 rows1792 = true := by decide +kernel
private theorem box1792_1808 {r : ℕ} (lo : 1792 ≤ r) (hi : r < 1808) : Encodes r :=
  sound chk1792 lo (by change r < 1808; exact hi)

private def rows1808 : List (ℕ × ℕ) := [(16,256), (17,256), (18,256), (20,257), (20,256), (21,256), (24,258), (24,257), (24,256), (33,264), (34,264), (32,261), (32,260), (33,260), (32,258), (32,257)]
private theorem chk1808 : checks 1808 rows1808 = true := by decide +kernel
private theorem box1808_1824 {r : ℕ} (lo : 1808 ≤ r) (hi : r < 1824) : Encodes r :=
  sound chk1808 lo (by change r < 1824; exact hi)

private def rows1824 : List (ℕ × ℕ) := [(32,256), (33,256), (34,256), (36,257), (36,256), (37,256), (40,258), (40,257), (40,256), (41,256), (42,256), (44,257), (48,260), (48,259), (48,258), (48,257)]
private theorem chk1824 : checks 1824 rows1824 = true := by decide +kernel
private theorem box1824_1840 {r : ℕ} (lo : 1824 ≤ r) (hi : r < 1840) : Encodes r :=
  sound chk1824 lo (by change r < 1840; exact hi)

private def rows1840 : List (ℕ × ℕ) := [(48,256), (65,272), (66,272), (3,208), (68,272), (5,208), (64,266), (64,265), (64,264), (65,264), (66,264), (64,261), (64,260), (65,260), (64,258), (64,257)]
private theorem chk1840 : checks 1840 rows1840 = true := by decide +kernel
private theorem box1840_1856 {r : ℕ} (lo : 1840 ≤ r) (hi : r < 1856) : Encodes r :=
  sound chk1840 lo (by change r < 1856; exact hi)

private def rows1856 : List (ℕ × ℕ) := [(64,256), (1,192), (2,192), (3,192), (4,192), (5,192), (6,192), (72,257), (8,192), (9,192), (10,192), (11,192), (12,192), (13,192), (80,258), (80,257)]
private theorem chk1856 : checks 1856 rows1856 = true := by decide +kernel
private theorem box1856_1872 {r : ℕ} (lo : 1856 ≤ r) (hi : r < 1872) : Encodes r :=
  sound chk1856 lo (by change r < 1872; exact hi)

private def rows1872 : List (ℕ × ℕ) := [(16,192), (17,192), (18,192), (3,176), (20,192), (5,176), (6,176), (24,193), (0,168), (1,168), (2,168), (3,168), (0,164), (1,164), (0,162), (0,161)]
private theorem chk1872 : checks 1872 rows1872 = true := by decide +kernel
private theorem box1872_1888 {r : ℕ} (lo : 1872 ≤ r) (hi : r < 1888) : Encodes r :=
  sound chk1872 lo (by change r < 1888; exact hi)

private def rows1888 : List (ℕ × ℕ) := [(0,160), (1,160), (2,160), (3,160), (4,160), (5,160), (6,160), (8,161), (8,160), (9,160), (10,160), (3,152), (0,148), (1,148), (0,146), (0,145)]
private theorem chk1888 : checks 1888 rows1888 = true := by decide +kernel
private theorem box1888_1904 {r : ℕ} (lo : 1888 ≤ r) (hi : r < 1904) : Encodes r :=
  sound chk1888 lo (by change r < 1904; exact hi)

private def rows1904 : List (ℕ × ℕ) := [(0,144), (1,144), (2,144), (3,144), (4,144), (5,144), (0,138), (0,137), (0,136), (1,136), (2,136), (0,133), (0,132), (1,132), (0,130), (0,129)]
private theorem chk1904 : checks 1904 rows1904 = true := by decide +kernel
private theorem box1904_1920 {r : ℕ} (lo : 1904 ≤ r) (hi : r < 1920) : Encodes r :=
  sound chk1904 lo (by change r < 1920; exact hi)

private def rows1920 : List (ℕ × ℕ) := [(0,128), (1,128), (2,128), (3,128), (4,128), (5,128), (6,128), (8,129), (8,128), (9,128), (10,128), (12,129), (12,128), (17,132), (16,130), (16,129)]
private theorem chk1920 : checks 1920 rows1920 = true := by decide +kernel
private theorem box1920_1936 {r : ℕ} (lo : 1920 ≤ r) (hi : r < 1936) : Encodes r :=
  sound chk1920 lo (by change r < 1936; exact hi)

private def rows1936 : List (ℕ × ℕ) := [(16,128), (17,128), (18,128), (20,129), (20,128), (21,128), (24,130), (24,129), (24,128), (33,136), (34,136), (32,133), (32,132), (33,132), (32,130), (32,129)]
private theorem chk1936 : checks 1936 rows1936 = true := by decide +kernel
private theorem box1936_1952 {r : ℕ} (lo : 1936 ≤ r) (hi : r < 1952) : Encodes r :=
  sound chk1936 lo (by change r < 1952; exact hi)

private def rows1952 : List (ℕ × ℕ) := [(32,128), (1,96), (2,96), (3,96), (4,96), (5,96), (6,96), (40,129), (8,96), (9,96), (10,96), (3,88), (0,84), (1,84), (0,82), (0,81)]
private theorem chk1952 : checks 1952 rows1952 = true := by decide +kernel
private theorem box1952_1968 {r : ℕ} (lo : 1952 ≤ r) (hi : r < 1968) : Encodes r :=
  sound chk1952 lo (by change r < 1968; exact hi)

private def rows1968 : List (ℕ × ℕ) := [(0,80), (1,80), (2,80), (3,80), (4,80), (5,80), (0,74), (0,73), (0,72), (1,72), (2,72), (0,69), (0,68), (1,68), (0,66), (0,65)]
private theorem chk1968 : checks 1968 rows1968 = true := by decide +kernel
private theorem box1968_1984 {r : ℕ} (lo : 1968 ≤ r) (hi : r < 1984) : Encodes r :=
  sound chk1968 lo (by change r < 1984; exact hi)

private def rows1984 : List (ℕ × ℕ) := [(0,64), (1,64), (2,64), (3,64), (4,64), (5,64), (6,64), (8,65), (8,64), (9,64), (10,64), (12,65), (12,64), (17,68), (16,66), (16,65)]
private theorem chk1984 : checks 1984 rows1984 = true := by decide +kernel
private theorem box1984_2000 {r : ℕ} (lo : 1984 ≤ r) (hi : r < 2000) : Encodes r :=
  sound chk1984 lo (by change r < 2000; exact hi)

private def rows2000 : List (ℕ × ℕ) := [(16,64), (1,48), (2,48), (3,48), (4,48), (5,48), (0,42), (0,41), (0,40), (1,40), (2,40), (0,37), (0,36), (1,36), (0,34), (0,33)]
private theorem chk2000 : checks 2000 rows2000 = true := by decide +kernel
private theorem box2000_2016 {r : ℕ} (lo : 2000 ≤ r) (hi : r < 2016) : Encodes r :=
  sound chk2000 lo (by change r < 2016; exact hi)

private def rows2016 : List (ℕ × ℕ) := [(0,32), (1,32), (2,32), (3,32), (4,32), (5,32), (6,32), (8,33), (8,32), (1,24), (2,24), (0,21), (0,20), (1,20), (0,18), (0,17)]
private theorem chk2016 : checks 2016 rows2016 = true := by decide +kernel
private theorem box2016_2032 {r : ℕ} (lo : 2016 ≤ r) (hi : r < 2032) : Encodes r :=
  sound chk2016 lo (by change r < 2032; exact hi)

private def rows2032 : List (ℕ × ℕ) := [(0,16), (1,16), (2,16), (3,16), (4,16), (1,12), (0,10), (0,9), (0,8), (1,8), (2,8), (0,5), (0,4), (1,4), (0,2), (0,1)]
private theorem chk2032 : checks 2032 rows2032 = true := by decide +kernel
private theorem box2032_2048 {r : ℕ} (lo : 2032 ≤ r) (hi : r < 2048) : Encodes r :=
  sound chk2032 lo (by change r < 2048; exact hi)

private theorem box0_32 {r : ℕ} (lo : 0 ≤ r) (hi : r < 32) : Encodes r := by
  by_cases h : r < 16
  · exact box0_16 lo h
  · exact box16_32 (by omega) hi

private theorem box32_64 {r : ℕ} (lo : 32 ≤ r) (hi : r < 64) : Encodes r := by
  by_cases h : r < 48
  · exact box32_48 lo h
  · exact box48_64 (by omega) hi

private theorem box64_96 {r : ℕ} (lo : 64 ≤ r) (hi : r < 96) : Encodes r := by
  by_cases h : r < 80
  · exact box64_80 lo h
  · exact box80_96 (by omega) hi

private theorem box96_128 {r : ℕ} (lo : 96 ≤ r) (hi : r < 128) : Encodes r := by
  by_cases h : r < 112
  · exact box96_112 lo h
  · exact box112_128 (by omega) hi

private theorem box128_160 {r : ℕ} (lo : 128 ≤ r) (hi : r < 160) : Encodes r := by
  by_cases h : r < 144
  · exact box128_144 lo h
  · exact box144_160 (by omega) hi

private theorem box160_192 {r : ℕ} (lo : 160 ≤ r) (hi : r < 192) : Encodes r := by
  by_cases h : r < 176
  · exact box160_176 lo h
  · exact box176_192 (by omega) hi

private theorem box192_224 {r : ℕ} (lo : 192 ≤ r) (hi : r < 224) : Encodes r := by
  by_cases h : r < 208
  · exact box192_208 lo h
  · exact box208_224 (by omega) hi

private theorem box224_256 {r : ℕ} (lo : 224 ≤ r) (hi : r < 256) : Encodes r := by
  by_cases h : r < 240
  · exact box224_240 lo h
  · exact box240_256 (by omega) hi

private theorem box256_288 {r : ℕ} (lo : 256 ≤ r) (hi : r < 288) : Encodes r := by
  by_cases h : r < 272
  · exact box256_272 lo h
  · exact box272_288 (by omega) hi

private theorem box288_320 {r : ℕ} (lo : 288 ≤ r) (hi : r < 320) : Encodes r := by
  by_cases h : r < 304
  · exact box288_304 lo h
  · exact box304_320 (by omega) hi

private theorem box320_352 {r : ℕ} (lo : 320 ≤ r) (hi : r < 352) : Encodes r := by
  by_cases h : r < 336
  · exact box320_336 lo h
  · exact box336_352 (by omega) hi

private theorem box352_384 {r : ℕ} (lo : 352 ≤ r) (hi : r < 384) : Encodes r := by
  by_cases h : r < 368
  · exact box352_368 lo h
  · exact box368_384 (by omega) hi

private theorem box384_416 {r : ℕ} (lo : 384 ≤ r) (hi : r < 416) : Encodes r := by
  by_cases h : r < 400
  · exact box384_400 lo h
  · exact box400_416 (by omega) hi

private theorem box416_448 {r : ℕ} (lo : 416 ≤ r) (hi : r < 448) : Encodes r := by
  by_cases h : r < 432
  · exact box416_432 lo h
  · exact box432_448 (by omega) hi

private theorem box448_480 {r : ℕ} (lo : 448 ≤ r) (hi : r < 480) : Encodes r := by
  by_cases h : r < 464
  · exact box448_464 lo h
  · exact box464_480 (by omega) hi

private theorem box480_512 {r : ℕ} (lo : 480 ≤ r) (hi : r < 512) : Encodes r := by
  by_cases h : r < 496
  · exact box480_496 lo h
  · exact box496_512 (by omega) hi

private theorem box512_544 {r : ℕ} (lo : 512 ≤ r) (hi : r < 544) : Encodes r := by
  by_cases h : r < 528
  · exact box512_528 lo h
  · exact box528_544 (by omega) hi

private theorem box544_576 {r : ℕ} (lo : 544 ≤ r) (hi : r < 576) : Encodes r := by
  by_cases h : r < 560
  · exact box544_560 lo h
  · exact box560_576 (by omega) hi

private theorem box576_608 {r : ℕ} (lo : 576 ≤ r) (hi : r < 608) : Encodes r := by
  by_cases h : r < 592
  · exact box576_592 lo h
  · exact box592_608 (by omega) hi

private theorem box608_640 {r : ℕ} (lo : 608 ≤ r) (hi : r < 640) : Encodes r := by
  by_cases h : r < 624
  · exact box608_624 lo h
  · exact box624_640 (by omega) hi

private theorem box640_672 {r : ℕ} (lo : 640 ≤ r) (hi : r < 672) : Encodes r := by
  by_cases h : r < 656
  · exact box640_656 lo h
  · exact box656_672 (by omega) hi

private theorem box672_704 {r : ℕ} (lo : 672 ≤ r) (hi : r < 704) : Encodes r := by
  by_cases h : r < 688
  · exact box672_688 lo h
  · exact box688_704 (by omega) hi

private theorem box704_736 {r : ℕ} (lo : 704 ≤ r) (hi : r < 736) : Encodes r := by
  by_cases h : r < 720
  · exact box704_720 lo h
  · exact box720_736 (by omega) hi

private theorem box736_768 {r : ℕ} (lo : 736 ≤ r) (hi : r < 768) : Encodes r := by
  by_cases h : r < 752
  · exact box736_752 lo h
  · exact box752_768 (by omega) hi

private theorem box768_800 {r : ℕ} (lo : 768 ≤ r) (hi : r < 800) : Encodes r := by
  by_cases h : r < 784
  · exact box768_784 lo h
  · exact box784_800 (by omega) hi

private theorem box800_832 {r : ℕ} (lo : 800 ≤ r) (hi : r < 832) : Encodes r := by
  by_cases h : r < 816
  · exact box800_816 lo h
  · exact box816_832 (by omega) hi

private theorem box832_864 {r : ℕ} (lo : 832 ≤ r) (hi : r < 864) : Encodes r := by
  by_cases h : r < 848
  · exact box832_848 lo h
  · exact box848_864 (by omega) hi

private theorem box864_896 {r : ℕ} (lo : 864 ≤ r) (hi : r < 896) : Encodes r := by
  by_cases h : r < 880
  · exact box864_880 lo h
  · exact box880_896 (by omega) hi

private theorem box896_928 {r : ℕ} (lo : 896 ≤ r) (hi : r < 928) : Encodes r := by
  by_cases h : r < 912
  · exact box896_912 lo h
  · exact box912_928 (by omega) hi

private theorem box928_960 {r : ℕ} (lo : 928 ≤ r) (hi : r < 960) : Encodes r := by
  by_cases h : r < 944
  · exact box928_944 lo h
  · exact box944_960 (by omega) hi

private theorem box960_992 {r : ℕ} (lo : 960 ≤ r) (hi : r < 992) : Encodes r := by
  by_cases h : r < 976
  · exact box960_976 lo h
  · exact box976_992 (by omega) hi

private theorem box992_1024 {r : ℕ} (lo : 992 ≤ r) (hi : r < 1024) : Encodes r := by
  by_cases h : r < 1008
  · exact box992_1008 lo h
  · exact box1008_1024 (by omega) hi

private theorem box1024_1056 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 1056) : Encodes r := by
  by_cases h : r < 1040
  · exact box1024_1040 lo h
  · exact box1040_1056 (by omega) hi

private theorem box1056_1088 {r : ℕ} (lo : 1056 ≤ r) (hi : r < 1088) : Encodes r := by
  by_cases h : r < 1072
  · exact box1056_1072 lo h
  · exact box1072_1088 (by omega) hi

private theorem box1088_1120 {r : ℕ} (lo : 1088 ≤ r) (hi : r < 1120) : Encodes r := by
  by_cases h : r < 1104
  · exact box1088_1104 lo h
  · exact box1104_1120 (by omega) hi

private theorem box1120_1152 {r : ℕ} (lo : 1120 ≤ r) (hi : r < 1152) : Encodes r := by
  by_cases h : r < 1136
  · exact box1120_1136 lo h
  · exact box1136_1152 (by omega) hi

private theorem box1152_1184 {r : ℕ} (lo : 1152 ≤ r) (hi : r < 1184) : Encodes r := by
  by_cases h : r < 1168
  · exact box1152_1168 lo h
  · exact box1168_1184 (by omega) hi

private theorem box1184_1216 {r : ℕ} (lo : 1184 ≤ r) (hi : r < 1216) : Encodes r := by
  by_cases h : r < 1200
  · exact box1184_1200 lo h
  · exact box1200_1216 (by omega) hi

private theorem box1216_1248 {r : ℕ} (lo : 1216 ≤ r) (hi : r < 1248) : Encodes r := by
  by_cases h : r < 1232
  · exact box1216_1232 lo h
  · exact box1232_1248 (by omega) hi

private theorem box1248_1280 {r : ℕ} (lo : 1248 ≤ r) (hi : r < 1280) : Encodes r := by
  by_cases h : r < 1264
  · exact box1248_1264 lo h
  · exact box1264_1280 (by omega) hi

private theorem box1280_1312 {r : ℕ} (lo : 1280 ≤ r) (hi : r < 1312) : Encodes r := by
  by_cases h : r < 1296
  · exact box1280_1296 lo h
  · exact box1296_1312 (by omega) hi

private theorem box1312_1344 {r : ℕ} (lo : 1312 ≤ r) (hi : r < 1344) : Encodes r := by
  by_cases h : r < 1328
  · exact box1312_1328 lo h
  · exact box1328_1344 (by omega) hi

private theorem box1344_1376 {r : ℕ} (lo : 1344 ≤ r) (hi : r < 1376) : Encodes r := by
  by_cases h : r < 1360
  · exact box1344_1360 lo h
  · exact box1360_1376 (by omega) hi

private theorem box1376_1408 {r : ℕ} (lo : 1376 ≤ r) (hi : r < 1408) : Encodes r := by
  by_cases h : r < 1392
  · exact box1376_1392 lo h
  · exact box1392_1408 (by omega) hi

private theorem box1408_1440 {r : ℕ} (lo : 1408 ≤ r) (hi : r < 1440) : Encodes r := by
  by_cases h : r < 1424
  · exact box1408_1424 lo h
  · exact box1424_1440 (by omega) hi

private theorem box1440_1472 {r : ℕ} (lo : 1440 ≤ r) (hi : r < 1472) : Encodes r := by
  by_cases h : r < 1456
  · exact box1440_1456 lo h
  · exact box1456_1472 (by omega) hi

private theorem box1472_1504 {r : ℕ} (lo : 1472 ≤ r) (hi : r < 1504) : Encodes r := by
  by_cases h : r < 1488
  · exact box1472_1488 lo h
  · exact box1488_1504 (by omega) hi

private theorem box1504_1536 {r : ℕ} (lo : 1504 ≤ r) (hi : r < 1536) : Encodes r := by
  by_cases h : r < 1520
  · exact box1504_1520 lo h
  · exact box1520_1536 (by omega) hi

private theorem box1536_1568 {r : ℕ} (lo : 1536 ≤ r) (hi : r < 1568) : Encodes r := by
  by_cases h : r < 1552
  · exact box1536_1552 lo h
  · exact box1552_1568 (by omega) hi

private theorem box1568_1600 {r : ℕ} (lo : 1568 ≤ r) (hi : r < 1600) : Encodes r := by
  by_cases h : r < 1584
  · exact box1568_1584 lo h
  · exact box1584_1600 (by omega) hi

private theorem box1600_1632 {r : ℕ} (lo : 1600 ≤ r) (hi : r < 1632) : Encodes r := by
  by_cases h : r < 1616
  · exact box1600_1616 lo h
  · exact box1616_1632 (by omega) hi

private theorem box1632_1664 {r : ℕ} (lo : 1632 ≤ r) (hi : r < 1664) : Encodes r := by
  by_cases h : r < 1648
  · exact box1632_1648 lo h
  · exact box1648_1664 (by omega) hi

private theorem box1664_1696 {r : ℕ} (lo : 1664 ≤ r) (hi : r < 1696) : Encodes r := by
  by_cases h : r < 1680
  · exact box1664_1680 lo h
  · exact box1680_1696 (by omega) hi

private theorem box1696_1728 {r : ℕ} (lo : 1696 ≤ r) (hi : r < 1728) : Encodes r := by
  by_cases h : r < 1712
  · exact box1696_1712 lo h
  · exact box1712_1728 (by omega) hi

private theorem box1728_1760 {r : ℕ} (lo : 1728 ≤ r) (hi : r < 1760) : Encodes r := by
  by_cases h : r < 1744
  · exact box1728_1744 lo h
  · exact box1744_1760 (by omega) hi

private theorem box1760_1792 {r : ℕ} (lo : 1760 ≤ r) (hi : r < 1792) : Encodes r := by
  by_cases h : r < 1776
  · exact box1760_1776 lo h
  · exact box1776_1792 (by omega) hi

private theorem box1792_1824 {r : ℕ} (lo : 1792 ≤ r) (hi : r < 1824) : Encodes r := by
  by_cases h : r < 1808
  · exact box1792_1808 lo h
  · exact box1808_1824 (by omega) hi

private theorem box1824_1856 {r : ℕ} (lo : 1824 ≤ r) (hi : r < 1856) : Encodes r := by
  by_cases h : r < 1840
  · exact box1824_1840 lo h
  · exact box1840_1856 (by omega) hi

private theorem box1856_1888 {r : ℕ} (lo : 1856 ≤ r) (hi : r < 1888) : Encodes r := by
  by_cases h : r < 1872
  · exact box1856_1872 lo h
  · exact box1872_1888 (by omega) hi

private theorem box1888_1920 {r : ℕ} (lo : 1888 ≤ r) (hi : r < 1920) : Encodes r := by
  by_cases h : r < 1904
  · exact box1888_1904 lo h
  · exact box1904_1920 (by omega) hi

private theorem box1920_1952 {r : ℕ} (lo : 1920 ≤ r) (hi : r < 1952) : Encodes r := by
  by_cases h : r < 1936
  · exact box1920_1936 lo h
  · exact box1936_1952 (by omega) hi

private theorem box1952_1984 {r : ℕ} (lo : 1952 ≤ r) (hi : r < 1984) : Encodes r := by
  by_cases h : r < 1968
  · exact box1952_1968 lo h
  · exact box1968_1984 (by omega) hi

private theorem box1984_2016 {r : ℕ} (lo : 1984 ≤ r) (hi : r < 2016) : Encodes r := by
  by_cases h : r < 2000
  · exact box1984_2000 lo h
  · exact box2000_2016 (by omega) hi

private theorem box2016_2048 {r : ℕ} (lo : 2016 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 2032
  · exact box2016_2032 lo h
  · exact box2032_2048 (by omega) hi

private theorem box0_64 {r : ℕ} (lo : 0 ≤ r) (hi : r < 64) : Encodes r := by
  by_cases h : r < 32
  · exact box0_32 lo h
  · exact box32_64 (by omega) hi

private theorem box64_128 {r : ℕ} (lo : 64 ≤ r) (hi : r < 128) : Encodes r := by
  by_cases h : r < 96
  · exact box64_96 lo h
  · exact box96_128 (by omega) hi

private theorem box128_192 {r : ℕ} (lo : 128 ≤ r) (hi : r < 192) : Encodes r := by
  by_cases h : r < 160
  · exact box128_160 lo h
  · exact box160_192 (by omega) hi

private theorem box192_256 {r : ℕ} (lo : 192 ≤ r) (hi : r < 256) : Encodes r := by
  by_cases h : r < 224
  · exact box192_224 lo h
  · exact box224_256 (by omega) hi

private theorem box256_320 {r : ℕ} (lo : 256 ≤ r) (hi : r < 320) : Encodes r := by
  by_cases h : r < 288
  · exact box256_288 lo h
  · exact box288_320 (by omega) hi

private theorem box320_384 {r : ℕ} (lo : 320 ≤ r) (hi : r < 384) : Encodes r := by
  by_cases h : r < 352
  · exact box320_352 lo h
  · exact box352_384 (by omega) hi

private theorem box384_448 {r : ℕ} (lo : 384 ≤ r) (hi : r < 448) : Encodes r := by
  by_cases h : r < 416
  · exact box384_416 lo h
  · exact box416_448 (by omega) hi

private theorem box448_512 {r : ℕ} (lo : 448 ≤ r) (hi : r < 512) : Encodes r := by
  by_cases h : r < 480
  · exact box448_480 lo h
  · exact box480_512 (by omega) hi

private theorem box512_576 {r : ℕ} (lo : 512 ≤ r) (hi : r < 576) : Encodes r := by
  by_cases h : r < 544
  · exact box512_544 lo h
  · exact box544_576 (by omega) hi

private theorem box576_640 {r : ℕ} (lo : 576 ≤ r) (hi : r < 640) : Encodes r := by
  by_cases h : r < 608
  · exact box576_608 lo h
  · exact box608_640 (by omega) hi

private theorem box640_704 {r : ℕ} (lo : 640 ≤ r) (hi : r < 704) : Encodes r := by
  by_cases h : r < 672
  · exact box640_672 lo h
  · exact box672_704 (by omega) hi

private theorem box704_768 {r : ℕ} (lo : 704 ≤ r) (hi : r < 768) : Encodes r := by
  by_cases h : r < 736
  · exact box704_736 lo h
  · exact box736_768 (by omega) hi

private theorem box768_832 {r : ℕ} (lo : 768 ≤ r) (hi : r < 832) : Encodes r := by
  by_cases h : r < 800
  · exact box768_800 lo h
  · exact box800_832 (by omega) hi

private theorem box832_896 {r : ℕ} (lo : 832 ≤ r) (hi : r < 896) : Encodes r := by
  by_cases h : r < 864
  · exact box832_864 lo h
  · exact box864_896 (by omega) hi

private theorem box896_960 {r : ℕ} (lo : 896 ≤ r) (hi : r < 960) : Encodes r := by
  by_cases h : r < 928
  · exact box896_928 lo h
  · exact box928_960 (by omega) hi

private theorem box960_1024 {r : ℕ} (lo : 960 ≤ r) (hi : r < 1024) : Encodes r := by
  by_cases h : r < 992
  · exact box960_992 lo h
  · exact box992_1024 (by omega) hi

private theorem box1024_1088 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 1088) : Encodes r := by
  by_cases h : r < 1056
  · exact box1024_1056 lo h
  · exact box1056_1088 (by omega) hi

private theorem box1088_1152 {r : ℕ} (lo : 1088 ≤ r) (hi : r < 1152) : Encodes r := by
  by_cases h : r < 1120
  · exact box1088_1120 lo h
  · exact box1120_1152 (by omega) hi

private theorem box1152_1216 {r : ℕ} (lo : 1152 ≤ r) (hi : r < 1216) : Encodes r := by
  by_cases h : r < 1184
  · exact box1152_1184 lo h
  · exact box1184_1216 (by omega) hi

private theorem box1216_1280 {r : ℕ} (lo : 1216 ≤ r) (hi : r < 1280) : Encodes r := by
  by_cases h : r < 1248
  · exact box1216_1248 lo h
  · exact box1248_1280 (by omega) hi

private theorem box1280_1344 {r : ℕ} (lo : 1280 ≤ r) (hi : r < 1344) : Encodes r := by
  by_cases h : r < 1312
  · exact box1280_1312 lo h
  · exact box1312_1344 (by omega) hi

private theorem box1344_1408 {r : ℕ} (lo : 1344 ≤ r) (hi : r < 1408) : Encodes r := by
  by_cases h : r < 1376
  · exact box1344_1376 lo h
  · exact box1376_1408 (by omega) hi

private theorem box1408_1472 {r : ℕ} (lo : 1408 ≤ r) (hi : r < 1472) : Encodes r := by
  by_cases h : r < 1440
  · exact box1408_1440 lo h
  · exact box1440_1472 (by omega) hi

private theorem box1472_1536 {r : ℕ} (lo : 1472 ≤ r) (hi : r < 1536) : Encodes r := by
  by_cases h : r < 1504
  · exact box1472_1504 lo h
  · exact box1504_1536 (by omega) hi

private theorem box1536_1600 {r : ℕ} (lo : 1536 ≤ r) (hi : r < 1600) : Encodes r := by
  by_cases h : r < 1568
  · exact box1536_1568 lo h
  · exact box1568_1600 (by omega) hi

private theorem box1600_1664 {r : ℕ} (lo : 1600 ≤ r) (hi : r < 1664) : Encodes r := by
  by_cases h : r < 1632
  · exact box1600_1632 lo h
  · exact box1632_1664 (by omega) hi

private theorem box1664_1728 {r : ℕ} (lo : 1664 ≤ r) (hi : r < 1728) : Encodes r := by
  by_cases h : r < 1696
  · exact box1664_1696 lo h
  · exact box1696_1728 (by omega) hi

private theorem box1728_1792 {r : ℕ} (lo : 1728 ≤ r) (hi : r < 1792) : Encodes r := by
  by_cases h : r < 1760
  · exact box1728_1760 lo h
  · exact box1760_1792 (by omega) hi

private theorem box1792_1856 {r : ℕ} (lo : 1792 ≤ r) (hi : r < 1856) : Encodes r := by
  by_cases h : r < 1824
  · exact box1792_1824 lo h
  · exact box1824_1856 (by omega) hi

private theorem box1856_1920 {r : ℕ} (lo : 1856 ≤ r) (hi : r < 1920) : Encodes r := by
  by_cases h : r < 1888
  · exact box1856_1888 lo h
  · exact box1888_1920 (by omega) hi

private theorem box1920_1984 {r : ℕ} (lo : 1920 ≤ r) (hi : r < 1984) : Encodes r := by
  by_cases h : r < 1952
  · exact box1920_1952 lo h
  · exact box1952_1984 (by omega) hi

private theorem box1984_2048 {r : ℕ} (lo : 1984 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 2016
  · exact box1984_2016 lo h
  · exact box2016_2048 (by omega) hi

private theorem box0_128 {r : ℕ} (lo : 0 ≤ r) (hi : r < 128) : Encodes r := by
  by_cases h : r < 64
  · exact box0_64 lo h
  · exact box64_128 (by omega) hi

private theorem box128_256 {r : ℕ} (lo : 128 ≤ r) (hi : r < 256) : Encodes r := by
  by_cases h : r < 192
  · exact box128_192 lo h
  · exact box192_256 (by omega) hi

private theorem box256_384 {r : ℕ} (lo : 256 ≤ r) (hi : r < 384) : Encodes r := by
  by_cases h : r < 320
  · exact box256_320 lo h
  · exact box320_384 (by omega) hi

private theorem box384_512 {r : ℕ} (lo : 384 ≤ r) (hi : r < 512) : Encodes r := by
  by_cases h : r < 448
  · exact box384_448 lo h
  · exact box448_512 (by omega) hi

private theorem box512_640 {r : ℕ} (lo : 512 ≤ r) (hi : r < 640) : Encodes r := by
  by_cases h : r < 576
  · exact box512_576 lo h
  · exact box576_640 (by omega) hi

private theorem box640_768 {r : ℕ} (lo : 640 ≤ r) (hi : r < 768) : Encodes r := by
  by_cases h : r < 704
  · exact box640_704 lo h
  · exact box704_768 (by omega) hi

private theorem box768_896 {r : ℕ} (lo : 768 ≤ r) (hi : r < 896) : Encodes r := by
  by_cases h : r < 832
  · exact box768_832 lo h
  · exact box832_896 (by omega) hi

private theorem box896_1024 {r : ℕ} (lo : 896 ≤ r) (hi : r < 1024) : Encodes r := by
  by_cases h : r < 960
  · exact box896_960 lo h
  · exact box960_1024 (by omega) hi

private theorem box1024_1152 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 1152) : Encodes r := by
  by_cases h : r < 1088
  · exact box1024_1088 lo h
  · exact box1088_1152 (by omega) hi

private theorem box1152_1280 {r : ℕ} (lo : 1152 ≤ r) (hi : r < 1280) : Encodes r := by
  by_cases h : r < 1216
  · exact box1152_1216 lo h
  · exact box1216_1280 (by omega) hi

private theorem box1280_1408 {r : ℕ} (lo : 1280 ≤ r) (hi : r < 1408) : Encodes r := by
  by_cases h : r < 1344
  · exact box1280_1344 lo h
  · exact box1344_1408 (by omega) hi

private theorem box1408_1536 {r : ℕ} (lo : 1408 ≤ r) (hi : r < 1536) : Encodes r := by
  by_cases h : r < 1472
  · exact box1408_1472 lo h
  · exact box1472_1536 (by omega) hi

private theorem box1536_1664 {r : ℕ} (lo : 1536 ≤ r) (hi : r < 1664) : Encodes r := by
  by_cases h : r < 1600
  · exact box1536_1600 lo h
  · exact box1600_1664 (by omega) hi

private theorem box1664_1792 {r : ℕ} (lo : 1664 ≤ r) (hi : r < 1792) : Encodes r := by
  by_cases h : r < 1728
  · exact box1664_1728 lo h
  · exact box1728_1792 (by omega) hi

private theorem box1792_1920 {r : ℕ} (lo : 1792 ≤ r) (hi : r < 1920) : Encodes r := by
  by_cases h : r < 1856
  · exact box1792_1856 lo h
  · exact box1856_1920 (by omega) hi

private theorem box1920_2048 {r : ℕ} (lo : 1920 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 1984
  · exact box1920_1984 lo h
  · exact box1984_2048 (by omega) hi

private theorem box0_256 {r : ℕ} (lo : 0 ≤ r) (hi : r < 256) : Encodes r := by
  by_cases h : r < 128
  · exact box0_128 lo h
  · exact box128_256 (by omega) hi

private theorem box256_512 {r : ℕ} (lo : 256 ≤ r) (hi : r < 512) : Encodes r := by
  by_cases h : r < 384
  · exact box256_384 lo h
  · exact box384_512 (by omega) hi

private theorem box512_768 {r : ℕ} (lo : 512 ≤ r) (hi : r < 768) : Encodes r := by
  by_cases h : r < 640
  · exact box512_640 lo h
  · exact box640_768 (by omega) hi

private theorem box768_1024 {r : ℕ} (lo : 768 ≤ r) (hi : r < 1024) : Encodes r := by
  by_cases h : r < 896
  · exact box768_896 lo h
  · exact box896_1024 (by omega) hi

private theorem box1024_1280 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 1280) : Encodes r := by
  by_cases h : r < 1152
  · exact box1024_1152 lo h
  · exact box1152_1280 (by omega) hi

private theorem box1280_1536 {r : ℕ} (lo : 1280 ≤ r) (hi : r < 1536) : Encodes r := by
  by_cases h : r < 1408
  · exact box1280_1408 lo h
  · exact box1408_1536 (by omega) hi

private theorem box1536_1792 {r : ℕ} (lo : 1536 ≤ r) (hi : r < 1792) : Encodes r := by
  by_cases h : r < 1664
  · exact box1536_1664 lo h
  · exact box1664_1792 (by omega) hi

private theorem box1792_2048 {r : ℕ} (lo : 1792 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 1920
  · exact box1792_1920 lo h
  · exact box1920_2048 (by omega) hi

private theorem box0_512 {r : ℕ} (lo : 0 ≤ r) (hi : r < 512) : Encodes r := by
  by_cases h : r < 256
  · exact box0_256 lo h
  · exact box256_512 (by omega) hi

private theorem box512_1024 {r : ℕ} (lo : 512 ≤ r) (hi : r < 1024) : Encodes r := by
  by_cases h : r < 768
  · exact box512_768 lo h
  · exact box768_1024 (by omega) hi

private theorem box1024_1536 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 1536) : Encodes r := by
  by_cases h : r < 1280
  · exact box1024_1280 lo h
  · exact box1280_1536 (by omega) hi

private theorem box1536_2048 {r : ℕ} (lo : 1536 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 1792
  · exact box1536_1792 lo h
  · exact box1792_2048 (by omega) hi

private theorem box0_1024 {r : ℕ} (lo : 0 ≤ r) (hi : r < 1024) : Encodes r := by
  by_cases h : r < 512
  · exact box0_512 lo h
  · exact box512_1024 (by omega) hi

private theorem box1024_2048 {r : ℕ} (lo : 1024 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 1536
  · exact box1024_1536 lo h
  · exact box1536_2048 (by omega) hi

private theorem box0_2048 {r : ℕ} (lo : 0 ≤ r) (hi : r < 2048) : Encodes r := by
  by_cases h : r < 1024
  · exact box0_1024 lo h
  · exact box1024_2048 (by omega) hi

/-- Every residue has a checked signed representation with a zero-or-one carry. -/
theorem encode_block {r : ℕ} (hr : r < 2048) : Encodes r :=
  box0_2048 (Nat.zero_le _) hr

/-- Interpret an arbitrary sequence of little-endian base-2048 blocks. -/
def value : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + 2048 * value rest

/-- Concatenate as many checked blocks as necessary. The disjointness and
three-per-sign bounds hold separately in every block; the sole terminal
carry is either zero or one. -/
theorem encode_below (k x : ℕ) (hx : x ≤ 2048^k) :
    ∃ (blocks : List (ℕ × ℕ)) (c : ℕ),
      blocks.length=k ∧ (∀ w ∈ blocks, MaskOK w.1 w.2) ∧ c≤1 ∧
      x + value (blocks.map Prod.snd) =
        value (blocks.map Prod.fst) + 2048^k*c := by
  induction k generalizing x with
  | zero =>
    refine ⟨[],x,rfl,by simp,?_,?_⟩
    · simpa using hx
    · simp [value]
  | succ k ih =>
    have hr : x%2048 < 2048 := Nat.mod_lt _ (by decide)
    obtain ⟨p,n,b,hmask,hb,he⟩ := encode_block hr
    have hd := Nat.mod_add_div x 2048
    have hn : n < 2048 := hmask.2.1
    have hnext : x / 2048 + b ≤ 2048 ^ k := by
      rw [pow_succ] at hx
      omega
    obtain ⟨bs,c,hsize,hall,hc,heq⟩ := ih (x / 2048 + b) hnext
    refine ⟨(p,n)::bs,c,by simp [hsize],?_,hc,?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with h | h
      · simpa [h] using hmask
      · exact hall w h
    · simp only [List.map_cons, value]
      calc
        x+(n+2048*value (bs.map Prod.snd)) =
            p+2048*(x/2048+b+value (bs.map Prod.snd)) := by omega
        _ = p+2048*(value (bs.map Prod.fst)+2048^k*c) := by rw [heq]
        _ = p+2048*value (bs.map Prod.fst)+2048^(k+1)*c := by
          rw [Nat.mul_add, pow_succ]
          ac_rfl

end OMA.CoinSignedBlocks489584

#print axioms OMA.CoinSignedBlocks489584.encode_block
#print axioms OMA.CoinSignedBlocks489584.encode_below
