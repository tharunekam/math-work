import W51SponsorStripWidth

/-! An exact small-length frontier for the sponsor's width-five language.
Each newly rejected prefix through length eleven has two explicit initial
right strips. They disagree at its final white input in width twenty.
The width theorem transfers that obstruction to every positive width. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.SponsorStripFrontier

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30LongRunTails
open W51.SponsorStripWidth

private def walk (K : Nat) : List Bool → Nat → Nat
  | [], s => s
  | a::v, s => walk K v (stripStep K a false s)

private theorem walk_lt (K : Nat) (v : List Bool) {s : Nat} (hs : s < 2^K) :
    walk K v s < 2^K := by
  induction v generalizing s with
  | nil => exact hs
  | cons a v ih => exact ih (stripStep_lt K a false s)

private theorem walk_mem (K : Nat) (v : List Bool) {s S : Nat} (hs : s < 2^K)
    (present : S.testBit s = true) : (applyWord K v S).testBit (walk K v s) = true := by
  induction v generalizing s S with
  | nil => exact present
  | cons a v ih =>
    exact ih (stripStep_lt K a false s) (mem_imageAux present false (2^K) hs)

private def tested (v : List Bool) (s : Nat) :=
  walk 20 v (walk 20 (List.replicate 9 true) s)

private theorem tested_mem (v : List Bool) (s : Nat) (hs : s < 2^20) :
    tested v s < 2^20 ∧ (applyWord 20 v (longSet 20 9)).testBit (tested v s) = true := by
  have full : (fullSet 20).testBit s = true := by
    simp only [fullSet, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hs
  have first := walk_lt 20 (List.replicate 9 true) hs
  exact ⟨walk_lt 20 v first, walk_mem 20 v first (walk_mem 20 (List.replicate 9 true) hs full)⟩

/-- Index one is the empty prefix. Appending a bit doubles the index and
adds its value. A nonzero entry packs the two byte-sized initial strips. -/
private def pairs : Array Nat := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 768, 768, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 1024, 4,
  0, 0, 4, 1024, 1024, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 3, 768, 768, 3, 0, 0, 0, 0, 768, 3, 0, 0, 3, 768,
  0, 0, 0, 768, 0, 0, 768, 3, 0, 0, 768, 3, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 768, 3,
  0, 0, 3, 768, 768, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 768,
  0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 7168, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 7168, 28, 0, 7168, 0, 0, 0, 0, 0, 1024, 0, 0, 1024, 4,
  0, 0, 3, 768, 768, 3, 0, 0, 0, 0, 1024, 4, 0, 0, 4, 1024,
  0, 0, 0, 1024, 0, 0, 768, 3, 0, 0, 1024, 4, 0, 1024, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 7168, 0, 0, 0, 0, 7168, 28,
  0, 0, 28, 7168, 7168, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2304, 9, 9, 2304, 0, 0, 0, 0, 768, 3, 0, 0, 3, 768,
  0, 0, 0, 768, 0, 0, 9, 2304, 0, 0, 768, 3, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 35, 8960,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 768, 3, 0, 768, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 768,
  0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 9472, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 9472, 37, 0, 9472, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 3, 768, 768, 3, 0, 0, 0, 0, 768, 3, 0, 0, 3, 768,
  0, 0, 0, 768, 0, 0, 768, 3, 0, 0, 768, 3, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 9472, 0, 0, 0, 0, 9472, 37,
  0, 0, 37, 9472, 9472, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 18432, 0, 0, 0, 0, 18432, 72,
  0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 18432, 0, 0,
  0, 0, 3, 768, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 28, 7168,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7168,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 18432, 0, 0,
  0, 0, 7168, 28, 0, 7168, 0, 0, 0, 0, 0, 7168, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 7168, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 3, 768,
  0, 0, 4096, 16, 16, 4096, 0, 0, 0, 0, 768, 3, 0, 0, 3, 768,
  0, 0, 0, 768, 0, 0, 16, 4096, 0, 0, 768, 3, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 1024, 4,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 19, 4864,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1024,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 1024, 4, 0, 1024, 0, 0, 0, 0, 0, 1024, 0, 0, 1024, 4,
  0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 768,
  0, 0, 0, 0, 0, 7168, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 7168, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 7168, 28, 0, 7168, 0, 0, 0, 0, 0, 7168, 0, 0, 768, 3,
  0, 0, 28, 7168, 7168, 28, 0, 0, 0, 0, 7168, 28, 0, 0, 28, 7168,
  0, 0, 0, 7168, 0, 0, 7168, 28, 0, 0, 7168, 28, 0, 7168, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 7168, 0, 0, 0, 0, 7168, 28,
  0, 0, 28, 7168, 7168, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 2304, 9, 9, 2304, 0, 0, 0, 0, 9, 2304, 0, 0, 2304, 9,
  0, 0, 0, 9, 0, 0, 9, 2304, 0, 0, 9, 2304, 0, 9, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 9, 2304,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 4, 1024,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 9, 2304,
  0, 0, 768, 3, 0, 768, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0, 18432, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8960,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 4, 1024,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8960, 35, 0, 0, 35, 8960,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 2048, 8, 0, 2048, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 2048, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 2304, 0, 0, 0, 0, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 9472, 0, 0, 0, 0, 9472, 37,
  0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 9472, 0, 0,
  0, 0, 3, 768, 0, 3, 0, 0, 0, 0, 0, 3, 0, 0, 37, 9472,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 1024, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17664,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 9472, 0, 0,
  0, 0, 9472, 37, 0, 9472, 0, 0, 0, 0, 0, 9472, 0, 0, 9472, 37,
  0, 0, 0, 0, 0, 0, 0, 9472, 0, 0, 0, 0, 0, 4, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 72, 18432,
  0, 0, 3840, 15, 15, 3840, 0, 0, 0, 0, 768, 3, 0, 0, 3, 768,
  0, 0, 0, 768, 0, 0, 15, 3840, 0, 0, 768, 3, 0, 768, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 117, 29952,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 768, 3, 0, 768, 0, 0, 0, 0, 0, 768, 0, 0, 768, 3,
  0, 0, 0, 0, 0, 0, 0, 768, 0, 0, 0, 0, 0, 3, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 0, 0, 0, 0, 28, 7168,
  0, 0, 0, 0, 0, 9472, 0, 0, 0, 0, 0, 0, 0, 7168, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 17664, 0, 0, 0, 0, 0, 28, 0, 0,
  0, 0, 17664, 69, 0, 17664, 0, 0, 0, 0, 0, 9472, 0, 0, 9472, 37,
  0, 0, 28, 7168, 7168, 28, 0, 0, 0, 0, 9472, 37, 0, 0, 37, 9472,
  0, 0, 0, 9472, 0, 0, 7168, 28, 0, 0, 9472, 37, 0, 9472, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 17664, 0, 0, 0, 0, 17664, 69,
  0, 0, 69, 17664, 17664, 69, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def pairAt (code : Nat) := pairs[code]?.getD 0
private def x0 (code : Nat) := pairAt code % 256
private def x1 (code : Nat) := (pairAt code / 256) % 256
private def differs (code : Nat) (v : List Bool) : Bool :=
  (tested v (x0 code)).testBit 0 != (tested v (x1 code)).testBit 0

private theorem fork_blocks (v : List Bool) (code : Nat) (forked : differs code v = true) :
    tailOK 20 (longSet 20 9) (v ++ [false]) ≠ true := by
  intro accepted
  rw [tailOK_append, Bool.and_eq_true] at accepted
  have gate := accepted.2
  simp only [tailOK, Bool.false_or, Bool.and_true, Bool.or_eq_true] at gate
  have bound0 : x0 code < 2^20 := Nat.lt_trans (Nat.mod_lt _ (by decide : 0<256)) (by decide)
  have bound1 : x1 code < 2^20 := Nat.lt_trans (Nat.mod_lt _ (by decide : 0<256)) (by decide)
  obtain ⟨b0, m0⟩ := tested_mem v (x0 code) bound0
  obtain ⟨b1, m1⟩ := tested_mem v (x1 code) bound1
  have eq : (tested v (x0 code)).testBit 0 = (tested v (x1 code)).testBit 0 := by
    rcases gate with white | black
    · exact (colConst_testBit white b0 m0).trans (colConst_testBit white b1 m1).symm
    · exact (colConst_testBit black b0 m0).trans (colConst_testBit black b1 m1).symm
  unfold differs at forked
  rw [eq] at forked
  simp at forked

private def branch (go : Nat → Nat → List Bool → Bool)
    (q code : Nat) (v : List Bool) (a : Bool) : Bool :=
  match tail5MinDfaStep q a with
  | some j => go j (2*code+a.toNat) (v ++ [a])
  | none => !a && differs code v

private def tree : Nat → Nat → Nat → List Bool → Bool
  | 0, _, _, _ => true
  | fuel+1, q, code, v =>
    branch (tree fuel) q code v false && branch (tree fuel) q code v true

private theorem tree_checked : tree 11 0 1 [] = true := by decide +kernel

private theorem tree_sound (w : List Bool) (fuel q code : Nat) (v : List Bool)
    (room : w.length ≤ fuel) (checked : tree fuel q code v = true)
    (ok : tailOK 20 (longSet 20 9) (v ++ w) = true) :
    tail5MinDfaAccepts q w = true := by
  induction w generalizing fuel q code v with
  | nil => rfl
  | cons a w ih =>
    cases fuel with
    | zero => simp at room
    | succ fuel =>
      have both := Bool.and_eq_true_iff.mp checked
      have here : branch (tree fuel) q code v a = true := by
        cases a with
        | false => exact both.1
        | true => exact both.2
      cases e : tail5MinDfaStep q a with
      | some j =>
        have nextCheck : tree fuel j (2*code+a.toNat) (v ++ [a]) = true := by
          simpa only [branch, e] using here
        have readMore : tailOK 20 (longSet 20 9) ((v ++ [a]) ++ w) = true := by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using ok
        have rest := ih fuel j (2*code+a.toNat) (v ++ [a])
          (Nat.le_of_succ_le_succ room) nextCheck readMore
        simpa only [tail5MinDfaAccepts, tail5MinDfaRun, e] using rest
      | none =>
        cases a with
        | true => simp [branch, e] at here
        | false =>
          have forked : differs code v = true := by simpa [branch, e] using here
          have splitWord : v ++ (false::w) = (v ++ [false]) ++ w := by simp [List.append_assoc]
          rw [splitWord, tailOK_append, Bool.and_eq_true] at ok
          exact False.elim (fork_blocks v code forked ok.1)

/-- Through eleven tail letters, no positive strip width accepts more
words after the nine-black shield than the published width-five DFA. -/
theorem width_five_complete_through_eleven (w : List Bool) (size : w.length ≤ 11) :
    (∃ K, 0 < K ∧ tailOK K (longSet K 9) w = true) ↔
      tailOK 5 (longSet 5 9) w = true := by
  constructor
  · rintro ⟨K, positive, ok⟩
    have at20 : tailOK 20 (longSet 20 9) w = true := by
      by_cases small : K ≤ 20
      · exact accepted_at_larger_width K 20 9 w positive small ok
      · have eq := stable_after_horizon K 20 9 w (by omega) (by omega)
        exact eq ▸ ok
    apply (tailOK5_iff_minDfa35 w).mpr
    exact tree_sound w 11 0 1 [] size tree_checked (by simpa using at20)
  · intro ok
    exact ⟨5, by decide, ok⟩

#print axioms width_five_complete_through_eleven
end W51.SponsorStripFrontier
