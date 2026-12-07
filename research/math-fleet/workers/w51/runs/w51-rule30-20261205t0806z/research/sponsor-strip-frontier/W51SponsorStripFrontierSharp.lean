import W51SponsorStripFrontier

/-! The first length at which a wider strip certifies a new tail is twelve. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.SponsorStripFrontier

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30LongRunTails
open W51.SponsorStripWidth

def witness : List Bool := [false, true, false, false, true, true, true, true, true, true, true, false]

private theorem consume {K S T : Nat} {a : Bool} {w : List Bool}
    (one : image K a S = T) : applyWord K (a::w) S = applyWord K w T :=
  congrArg (applyWord K w) one

private theorem black {K S T : Nat} {w : List Bool} {b : Bool}
    (one : image K true S = T) (rest : tailOK K T w = b) :
    tailOK K S (true::w) = b := by
  simpa only [tailOK, Bool.true_or, Bool.true_and, one] using rest

private theorem white {K S T : Nat} {w : List Bool} {b : Bool}
    (gate : colConst K S false = true) (one : image K false S = T)
    (rest : tailOK K T w = b) : tailOK K S (false::w) = b := by
  simpa only [tailOK, Bool.false_or, gate, Bool.true_or, Bool.true_and, one] using rest

private theorem blocked {K S : Nat} {w : List Bool}
    (lo : colConst K S false = false) (hi : colConst K S true = false) :
    tailOK K S (false::w) = false := by
  simp only [tailOK, lo, hi, Bool.false_or, Bool.false_and]

private theorem step6_0 : image 6 true 0xffffffffffffffff = 0xf7d7f5d77795f5d7 := by decide +kernel
private theorem step6_1 : image 6 true 0xf7d7f5d77795f5d7 = 0xe7d7e5d76695e5d7 := by decide +kernel
private theorem step6_2 : image 6 true 0xe7d7e5d76695e5d7 = 0xe7d7e5576695e557 := by decide +kernel
private theorem step6_3 : image 6 true 0xe7d7e5576695e557 = 0xe6d7e4576695e457 := by decide +kernel
private theorem step6_4 : image 6 true 0xe6d7e4576695e457 = 0xc6d7c4574695c457 := by decide +kernel
private theorem step6_5 : image 6 true 0xc6d7c4574695c457 = 0xc6c7c4474685c447 := by decide +kernel
private theorem step6_6 : image 6 true 0xc6c7c4474685c447 = 0x4647444746054447 := by decide +kernel
private theorem step6_7 : image 6 true 0x4647444746054447 = 0x4646444646044446 := by decide +kernel
private theorem step6_8 : image 6 true 0x4646444646044446 = 0x4444444444044444 := by decide +kernel
private theorem step6_9 : image 6 false 0x4444444444044444 = 0x8888088888080888 := by decide +kernel
private theorem white6_9 : colConst 6 0x4444444444044444 false = true := by decide +kernel
private theorem step6_10 : image 6 true 0x8888088888080888 = 0x1110011111010111 := by decide +kernel
private theorem step6_11 : image 6 false 0x1110011111010111 = 0x5101504111405041 := by decide +kernel
private theorem white6_11 : colConst 6 0x1110011111010111 false = true := by decide +kernel
private theorem step6_12 : image 6 false 0x5101504111405041 = 0x849184901481849 := by decide +kernel
private theorem white6_12 : colConst 6 0x5101504111405041 false = true := by decide +kernel
private theorem step6_13 : image 6 true 0x849184901481849 = 0x1596259213842512 := by decide +kernel
private theorem step6_14 : image 6 true 0x1596259213842512 = 0xe515e4946491e484 := by decide +kernel
private theorem step6_15 : image 6 true 0xe515e4946491e484 = 0x87d5055546952555 := by decide +kernel
private theorem step6_16 : image 6 true 0x87d5055546952555 = 0xe6d3e4466695e447 := by decide +kernel
private theorem step6_17 : image 6 true 0xe6d3e4466695e447 = 0x46d5445746954457 := by decide +kernel
private theorem step6_18 : image 6 true 0x46d5445746954457 = 0xc6c7c4464685c446 := by decide +kernel
private theorem step6_19 : image 6 true 0xc6c7c4464685c446 = 0x4645444546054445 := by decide +kernel
private theorem blocked6_false : colConst 6 0x4645444546054445 false = false := by decide +kernel
private theorem blocked6_true : colConst 6 0x4645444546054445 true = false := by decide +kernel

private theorem shield6 : longSet 6 9 = 0x4444444444044444 := by
  change applyWord 6 [true, true, true, true, true, true, true, true, true] 0xffffffffffffffff = _
  exact (Eq.trans (consume step6_0) (Eq.trans (consume step6_1) (Eq.trans (consume step6_2) (Eq.trans (consume step6_3) (Eq.trans (consume step6_4) (Eq.trans (consume step6_5) (Eq.trans (consume step6_6) (Eq.trans (consume step6_7) (Eq.trans (consume step6_8) rfl)))))))))

private theorem exact6 : tailOK 6 (longSet 6 9) witness = false := by
  rw [shield6]
  unfold witness
  exact (white white6_9 step6_9 (black step6_10 (white white6_11 step6_11 (white white6_12 step6_12 (black step6_13 (black step6_14 (black step6_15 (black step6_16 (black step6_17 (black step6_18 (black step6_19 (blocked blocked6_false blocked6_true))))))))))))

private theorem step7_0 : image 7 true 0xffffffffffffffffffffffffffffffff = 0xf7d7f5d77795f5d7d7d765957795f5d7 := by decide +kernel
private theorem step7_1 : image 7 true 0xf7d7f5d77795f5d7d7d765957795f5d7 = 0xe7d7e5d66695e5d7c7c764956695e5d7 := by decide +kernel
private theorem step7_2 : image 7 true 0xe7d7e5d66695e5d7c7c764956695e5d7 = 0xe7d7c5566695e557c7c764156695e557 := by decide +kernel
private theorem step7_3 : image 7 true 0xe7d7c5566695e557c7c764156695e557 = 0xe6d7c4566695e457c6c764156695e457 := by decide +kernel
private theorem step7_4 : image 7 true 0xe6d7c4566695e457c6c764156695e457 = 0xc6d7c4564695c457c6c744154695c457 := by decide +kernel
private theorem step7_5 : image 7 true 0xc6d7c4564695c457c6c744154695c457 = 0xc6c7c4464685c447c6c744054685c447 := by decide +kernel
private theorem step7_6 : image 7 true 0xc6c7c4464685c447c6c744054685c447 = 0x46474446460544474647440546054447 := by decide +kernel
private theorem step7_7 : image 7 true 0x46474446460544474647440546054447 = 0x46464446460444464646440446044446 := by decide +kernel
private theorem step7_8 : image 7 true 0x46464446460444464646440446044446 = 0x44444444440444444444440444044444 := by decide +kernel
private theorem step7_9 : image 7 false 0x44444444440444444444440444044444 = 0x88880888880808888880080888080888 := by decide +kernel
private theorem white7_9 : colConst 7 0x44444444440444444444440444044444 false = true := by decide +kernel
private theorem step7_10 : image 7 true 0x88880888880808888880080888080888 = 0x11100111110101111110010111010111 := by decide +kernel
private theorem step7_11 : image 7 false 0x11100111110101111110010111010111 = 0x11015041114050414101104010405041 := by decide +kernel
private theorem white7_11 : colConst 7 0x11100111110101111110010111010111 false = true := by decide +kernel
private theorem step7_12 : image 7 false 0x11015041114050414101104010405041 = 0x8480841014818490809004801481849 := by decide +kernel
private theorem white7_12 : colConst 7 0x11015041114050414101104010405041 false = true := by decide +kernel
private theorem step7_13 : image 7 true 0x8480841014818490809004801481849 = 0x15942412138425121416210013840512 := by decide +kernel
private theorem step7_14 : image 7 true 0x15942412138425121416210013840512 = 0x6411e0946481e484c00564906481a484 := by decide +kernel
private theorem step7_15 : image 7 true 0x6411e0946481e484c00564906481a484 = 0x87150554461105558341041546910555 := by decide +kernel
private theorem step7_16 : image 7 true 0x87150554461105558341041546910555 = 0xa6c3c4462684e44786c364046684e443 := by decide +kernel
private theorem step7_17 : image 7 true 0xa6c3c4462684e44786c364046684e443 = 0x44554456461544174445441506154417 := by decide +kernel
private theorem step7_18 : image 7 true 0x44554456461544174445441506154417 = 0xc6c6c4464684c446c6c6440446848446 := by decide +kernel
private theorem step7_19 : image 7 true 0xc6c6c4464684c446c6c6440446848446 = 0x44454444440544454445440544054445 := by decide +kernel
private theorem step7_20 : image 7 false 0x44454444440544454445440544054445 = 0x89890889890808898981080889080889 := by decide +kernel
private theorem white7_20 : colConst 7 0x44454444440544454445440544054445 false = true := by decide +kernel

private theorem shield7 : longSet 7 9 = 0x44444444440444444444440444044444 := by
  change applyWord 7 [true, true, true, true, true, true, true, true, true] 0xffffffffffffffffffffffffffffffff = _
  exact (Eq.trans (consume step7_0) (Eq.trans (consume step7_1) (Eq.trans (consume step7_2) (Eq.trans (consume step7_3) (Eq.trans (consume step7_4) (Eq.trans (consume step7_5) (Eq.trans (consume step7_6) (Eq.trans (consume step7_7) (Eq.trans (consume step7_8) rfl)))))))))

private theorem exact7 : tailOK 7 (longSet 7 9) witness = true := by
  rw [shield7]
  unfold witness
  exact (white white7_9 step7_9 (black step7_10 (white white7_11 step7_11 (white white7_12 step7_12 (black step7_13 (black step7_14 (black step7_15 (black step7_16 (black step7_17 (black step7_18 (black step7_19 (white white7_20 step7_20 rfl))))))))))))

/-- The witness is accepted by precisely the positive widths from seven onwards. -/
theorem minimum_width_seven (K : Nat) (pos : 0 < K) :
    tailOK K (longSet K 9) witness = true ↔ 7 ≤ K := by
  constructor
  · intro good
    by_contra small
    have bad := accepted_at_larger_width K 6 9 witness pos (by omega) good
    rw [exact6] at bad
    contradiction
  · intro large
    exact accepted_at_larger_width 7 K 9 witness (by decide) large exact7

/-- Twelve is the least length bound permitting an improvement over the
sponsor's width-five tail language, uniformly over all positive widths. -/
theorem first_gain_length (N : Nat) :
    (∃ w : List Bool, w.length ≤ N ∧
      (∃ K, 0 < K ∧ tailOK K (longSet K 9) w = true) ∧
      tailOK 5 (longSet 5 9) w = false) ↔ 12 ≤ N := by
  constructor
  · rintro ⟨w, bound, someWidth, rejected⟩
    by_contra small
    have passed := (width_five_complete_through_eleven w (by omega)).mp someWidth
    rw [rejected] at passed
    contradiction
  · intro enough
    refine ⟨witness, ?_, ⟨7, by decide, exact7⟩, ?_⟩
    · change 12 ≤ N
      exact enough
    · cases e : tailOK 5 (longSet 5 9) witness with
      | false => rfl
      | true =>
        have bad := (minimum_width_seven 5 (by decide)).mp e
        omega

#print axioms minimum_width_seven
#print axioms first_gain_length
end W51.SponsorStripFrontier
