import Mathlib

/-! # Exact four-sum rigidity of the nineteen cubic Bose–Chowla labels

The hypotheses refer to sums on disjoint four-element subsets. The
certificate uses seventeen such equalities. Its integer-valued slope
comes from the identity (1505 + 5892) - (600 + 6796) = 1.

The companion generator checks the coefficients over the integers and
recovers the same nineteen labels from the finite field. -/

namespace W872FiniteFourRigidity

def PreservesSimpleFour (A : Finset ℤ) (f : ℤ → ℤ) : Prop :=
  ∀ s t : Finset ℤ, s ⊆ A → t ⊆ A → s.card = 4 → t.card = 4 →
    Disjoint s t → s.sum id = t.sum id → s.sum f = t.sum f

private theorem sum_four (f : ℤ → ℤ) {a b c d : ℤ}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ({a, b, c, d} : Finset ℤ).sum f = f a + f b + f c + f d := by
  simp [Finset.sum_insert, hab.ne, hbc.ne, hcd.ne, (hab.trans hbc).ne,
    (hbc.trans hcd).ne, (hab.trans (hbc.trans hcd)).ne, add_assoc]

private theorem seed_equation {A : Finset ℤ} {f : ℤ → ℤ} (hf : PreservesSimpleFour A f)
    (a b c d e i j k : ℤ)
    (h : ({a, b, c, d} : Finset ℤ) ⊆ A ∧ ({e, i, j, k} : Finset ℤ) ⊆ A ∧
      ({a, b, c, d} : Finset ℤ).card = 4 ∧ ({e, i, j, k} : Finset ℤ).card = 4 ∧
      Disjoint ({a, b, c, d} : Finset ℤ) {e, i, j, k} ∧
      ({a, b, c, d} : Finset ℤ).sum id = ({e, i, j, k} : Finset ℤ).sum id ∧
      a < b ∧ b < c ∧ c < d ∧ e < i ∧ i < j ∧ j < k) :
    f a + f b + f c + f d = f e + f i + f j + f k := by
  obtain ⟨hs, ht, hsc, htc, hdis, hval, hab, hbc, hcd, hei, hij, hjk⟩ := h
  have hw := hf {a, b, c, d} {e, i, j, k} hs ht hsc htc hdis hval
  simpa only [sum_four f hab hbc hcd, sum_four f hei hij hjk] using hw

-- BEGIN GENERATED Q19 CERTIFICATE

/-- The nineteen ordinary cubic Bose–Chowla representatives at q = 19. -/
def marks19 : Finset ℤ :=
  {600, 1448, 1505, 1913, 1987, 2571, 2652, 3485, 3684, 3801, 4016, 4937, 5499, 5551, 5584, 5892, 6059, 6210, 6796}

set_option maxHeartbeats 2000000 in
/-- Every simple four-sum-preserving map on these labels is integer-affine. -/
theorem affine_of_preserves_simple_four {f : ℤ → ℤ}
    (hf : PreservesSimpleFour marks19 f) :
    ∃ k b : ℤ, ∀ a ∈ marks19, f a = k*a+b := by
  have r00 := seed_equation hf 600 1913 3684 4016 1505 2571 2652 3485 (by decide)
  have r01 := seed_equation hf 600 1505 2571 5892 1913 1987 2652 4016 (by decide)
  have r02 := seed_equation hf 600 2652 3801 4016 1913 1987 3485 3684 (by decide)
  have r03 := seed_equation hf 600 1913 2652 6210 1448 1505 3485 4937 (by decide)
  have r04 := seed_equation hf 600 2571 2652 5584 1448 1913 1987 6059 (by decide)
  have r05 := seed_equation hf 600 1913 3485 5499 1448 1505 2652 5892 (by decide)
  have r06 := seed_equation hf 600 1987 4016 4937 1505 1913 2571 5551 (by decide)
  have r07 := seed_equation hf 600 1448 4016 5551 1505 1913 1987 6210 (by decide)
  have r08 := seed_equation hf 1448 1505 2571 6210 1913 2652 3485 3684 (by decide)
  have r09 := seed_equation hf 600 1987 3684 5499 1913 2571 3485 3801 (by decide)
  have r10 := seed_equation hf 600 1505 3485 6210 1448 2652 3684 4016 (by decide)
  have r11 := seed_equation hf 1448 1987 3485 4937 1505 2652 3684 4016 (by decide)
  have r12 := seed_equation hf 600 1913 3801 5584 1448 1987 2571 5892 (by decide)
  have r13 := seed_equation hf 1448 1505 3485 5584 1913 1987 2571 5551 (by decide)
  have r14 := seed_equation hf 600 1448 3801 6210 1987 2571 3485 4016 (by decide)
  have r15 := seed_equation hf 600 2571 4016 4937 1987 2652 3684 3801 (by decide)
  have r16 := seed_equation hf 600 1448 3684 6796 1505 1987 3485 5551 (by decide)
  let k := f 1505 + f 5892 - f 600 - f 6796
  let b := f 600 - k*600
  refine ⟨k, b, ?_⟩
  intro a ha
  simp only [marks19, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · dsimp only [b]
    ring
  · dsimp only [b, k]
    linear_combination
      (-387) * r00 + (-551) * r01 + (-181) * r02 + (-115) * r03 +
      (-102) * r05 + 75 * r06 + 524 * r07 + 225 * r08 +
      102 * r09 + 709 * r10 + (-11) * r11 + 399 * r12 +
      (-399) * r13 + (-295) * r14 + (-179) * r15 + 848 * r16
  · dsimp only [b, k]
    linear_combination
      (-413) * r00 + (-588) * r01 + (-193) * r02 + (-123) * r03 +
      (-109) * r05 + 80 * r06 + 559 * r07 + 240 * r08 +
      109 * r09 + 757 * r10 + (-12) * r11 + 426 * r12 +
      (-426) * r13 + (-315) * r14 + (-191) * r15 + 905 * r16
  · dsimp only [b, k]
    linear_combination
      (-599) * r00 + (-853) * r01 + (-280) * r02 + (-178) * r03 +
      (-158) * r05 + 116 * r06 + 811 * r07 + 348 * r08 +
      158 * r09 + 1098 * r10 + (-17) * r11 + 618 * r12 +
      (-618) * r13 + (-457) * r14 + (-277) * r15 + 1313 * r16
  · dsimp only [b, k]
    linear_combination
      (-633) * r00 + (-901) * r01 + (-296) * r02 + (-188) * r03 +
      (-167) * r05 + 123 * r06 + 857 * r07 + 368 * r08 +
      167 * r09 + 1160 * r10 + (-18) * r11 + 653 * r12 +
      (-653) * r13 + (-483) * r14 + (-293) * r15 + 1387 * r16
  · dsimp only [b, k]
    linear_combination
      (-900) * r00 + (-1280) * r01 + (-421) * r02 + (-267) * r03 +
      (-237) * r05 + 175 * r06 + 1218 * r07 + 523 * r08 +
      237 * r09 + 1648 * r10 + (-26) * r11 + 928 * r12 +
      (-928) * r13 + (-686) * r14 + (-416) * r15 + 1971 * r16
  · dsimp only [b, k]
    linear_combination
      (-937) * r00 + (-1333) * r01 + (-438) * r02 + (-278) * r03 +
      (-247) * r05 + 182 * r06 + 1268 * r07 + 544 * r08 +
      247 * r09 + 1716 * r10 + (-27) * r11 + 966 * r12 +
      (-966) * r13 + (-714) * r14 + (-433) * r15 + 2052 * r16
  · dsimp only [b, k]
    linear_combination
      (-1317) * r00 + (-1874) * r01 + (-616) * r02 + (-391) * r03 +
      (-347) * r05 + 256 * r06 + 1783 * r07 + 765 * r08 +
      347 * r09 + 2413 * r10 + (-38) * r11 + 1358 * r12 +
      (-1358) * r13 + (-1004) * r14 + (-609) * r15 + 2885 * r16
  · dsimp only [b, k]
    linear_combination
      (-1408) * r00 + (-2003) * r01 + (-659) * r02 + (-418) * r03 +
      (-371) * r05 + 274 * r06 + 1906 * r07 + 818 * r08 +
      371 * r09 + 2579 * r10 + (-41) * r11 + 1452 * r12 +
      (-1452) * r13 + (-1073) * r14 + (-651) * r15 + 3084 * r16
  · dsimp only [b, k]
    linear_combination
      (-1461) * r00 + (-2079) * r01 + (-683) * r02 + (-434) * r03 +
      (-385) * r05 + 284 * r06 + 1978 * r07 + 849 * r08 +
      385 * r09 + 2677 * r10 + (-42) * r11 + 1507 * r12 +
      (-1507) * r13 + (-1114) * r14 + (-676) * r15 + 3201 * r16
  · dsimp only [b, k]
    linear_combination
      (-1559) * r00 + (-2219) * r01 + (-729) * r02 + (-463) * r03 +
      (-411) * r05 + 303 * r06 + 2111 * r07 + 906 * r08 +
      411 * r09 + 2857 * r10 + (-45) * r11 + 1608 * r12 +
      (-1608) * r13 + (-1189) * r14 + (-721) * r15 + 3416 * r16
  · dsimp only [b, k]
    linear_combination
      (-1980) * r00 + (-2817) * r01 + (-926) * r02 + (-588) * r03 +
      (-522) * r05 + 385 * r06 + 2680 * r07 + 1150 * r08 +
      522 * r09 + 3627 * r10 + (-57) * r11 + 2042 * r12 +
      (-2042) * r13 + (-1509) * r14 + (-915) * r15 + 4337 * r16
  · dsimp only [b, k]
    linear_combination
      (-2236) * r00 + (-3182) * r01 + (-1045) * r02 + (-664) * r03 +
      (-589) * r05 + 434 * r06 + 3027 * r07 + 1299 * r08 +
      590 * r09 + 4097 * r10 + (-64) * r11 + 2306 * r12 +
      (-2306) * r13 + (-1705) * r14 + (-1034) * r15 + 4899 * r16
  · dsimp only [b, k]
    linear_combination
      (-2260) * r00 + (-3216) * r01 + (-1057) * r02 + (-671) * r03 +
      (-596) * r05 + 439 * r06 + 3060 * r07 + 1313 * r08 +
      596 * r09 + 4141 * r10 + (-65) * r11 + 2331 * r12 +
      (-2331) * r13 + (-1723) * r14 + (-1045) * r15 + 4951 * r16
  · dsimp only [b, k]
    linear_combination
      (-2275) * r00 + (-3237) * r01 + (-1064) * r02 + (-675) * r03 +
      (-600) * r05 + 442 * r06 + 3080 * r07 + 1322 * r08 +
      600 * r09 + 4168 * r10 + (-65) * r11 + 2347 * r12 +
      (-2346) * r13 + (-1735) * r14 + (-1052) * r15 + 4984 * r16
  · dsimp only [b, k]
    linear_combination
      (-2415) * r00 + (-3437) * r01 + (-1129) * r02 + (-717) * r03 +
      (-637) * r05 + 469 * r06 + 3270 * r07 + 1403 * r08 +
      637 * r09 + 4426 * r10 + (-69) * r11 + 2491 * r12 +
      (-2491) * r13 + (-1842) * r14 + (-1117) * r15 + 5292 * r16
  · dsimp only [b, k]
    linear_combination
      (-2493) * r00 + (-3545) * r01 + (-1166) * r02 + (-739) * r03 +
      (-1) * r04 + (-657) * r05 + 485 * r06 + 3374 * r07 +
      1448 * r08 + 657 * r09 + 4565 * r10 + (-72) * r11 +
      2571 * r12 + (-2570) * r13 + (-1900) * r14 + (-1152) * r15 +
      5459 * r16
  · dsimp only [b, k]
    linear_combination
      (-2561) * r00 + (-3644) * r01 + (-1198) * r02 + (-760) * r03 +
      (-675) * r05 + 498 * r06 + 3467 * r07 + 1488 * r08 +
      675 * r09 + 4692 * r10 + (-74) * r11 + 2641 * r12 +
      (-2641) * r13 + (-1952) * r14 + (-1184) * r15 + 5610 * r16
  · dsimp only [b, k]
    linear_combination
      (-2828) * r00 + (-4025) * r01 + (-1322) * r02 + (-840) * r03 +
      (-746) * r05 + 549 * r06 + 3829 * r07 + 1643 * r08 +
      746 * r09 + 5183 * r10 + (-81) * r11 + 2917 * r12 +
      (-2917) * r13 + (-2157) * r14 + (-1308) * r15 + 6197 * r16

-- END GENERATED Q19 CERTIFICATE

end W872FiniteFourRigidity
