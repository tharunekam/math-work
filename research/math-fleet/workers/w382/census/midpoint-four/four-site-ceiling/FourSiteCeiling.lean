import Dense33Complete

namespace Erdos142Interval90.FourMidpoint
open FourTermInterval FourTermInterval.Extrema

private theorem sub_count {p q : Nat → Bool} (i n : Nat)
    (sub : ∀ j, i ≤ j → j < i+n → p j = true → q j = true) :
    count p i n ≤ count q i n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    have prev := ih (i+1) (fun j lo hi => sub j (by omega) (by omega))
    cases h : p i with
    | true =>
      have hq := sub i (by omega) (by omega) h
      simpa only [count,h,hq,if_true,Nat.add_le_add_iff_left] using prev
    | false =>
      cases hq : q i <;> simp [count,h,hq] <;> omega

private theorem split_count (s : Nat → Bool) (i a b : Nat) :
    count s i (a+b) = count s i a + count s (i+a) b := by
  induction a generalizing i with
  | zero => simp [count]
  | succ a ih =>
    rw [show (a+1)+b = (a+b)+1 by omega]
    change (if s i then 1 else 0) + count s (i+1) (a+b) =
      ((if s i then 1 else 0) + count s (i+1) a) + count s (i+(a+1)) b
    rw [ih (i+1),show (i+1)+a = i+(a+1) by omega,Nat.add_assoc]

private theorem tail_site {s : Nat → Bool} {w : Nat}
    (eq : mask (fun j => s (12+j)) 0 33 = w) (i : Nat) (inside : i < 33)
    (hit : w.testBit i = true) : s (12+i) = true := by
  have e := mask_testBit (fun j => s (12+j)) 0 33 i inside
  rw [eq] at e
  simpa only [Nat.zero_add] using e.symm.trans hit

private theorem head0 {s : Nat → Bool} (free : Free s 45)
    (classified : mask (fun j => s (12+j)) 0 33 = 7350354871) : count s 0 12 ≤ 1 := by
  have tail := tail_site classified
  have sub (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+12) (on : s i = true) :
      (1 : Nat).testBit i = true := by
    have cases12 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact False.elim (free 1 13 (by decide) (by decide) on
        (tail 2 (by decide) (by decide)) (tail 15 (by decide) (by decide)) (tail 28 (by decide) (by decide)))
    · exact False.elim (free 2 14 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 32 (by decide) (by decide)))
    · exact False.elim (free 3 9 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 9 (by decide) (by decide)) (tail 18 (by decide) (by decide)))
    · exact False.elim (free 4 8 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 8 (by decide) (by decide)) (tail 16 (by decide) (by decide)))
    · exact False.elim (free 5 11 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 15 (by decide) (by decide)) (tail 26 (by decide) (by decide)))
    · exact False.elim (free 6 7 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 8 (by decide) (by decide)) (tail 15 (by decide) (by decide)))
    · exact False.elim (free 7 7 (by decide) (by decide) on
        (tail 2 (by decide) (by decide)) (tail 9 (by decide) (by decide)) (tail 16 (by decide) (by decide)))
    · exact False.elim (free 8 4 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 8 (by decide) (by decide)))
    · exact False.elim (free 9 4 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 5 (by decide) (by decide)) (tail 9 (by decide) (by decide)))
    · exact False.elim (free 10 2 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 2 (by decide) (by decide)) (tail 4 (by decide) (by decide)))
    · exact False.elim (free 11 1 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 1 (by decide) (by decide)) (tail 2 (by decide) (by decide)))
  exact Nat.le_trans (sub_count (p := s) (q := (1:Nat).testBit) 0 12 sub) (by decide +kernel)

private theorem head1 {s : Nat → Bool} (free : Free s 45)
    (classified : mask (fun j => s (12+j)) 0 33 = 7365648823) : count s 0 12 ≤ 2 := by
  have tail := tail_site classified
  have sub (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+12) (on : s i = true) :
      (513 : Nat).testBit i = true := by
    have cases12 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide
    · exact False.elim (free 1 12 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 13 (by decide) (by decide)) (tail 25 (by decide) (by decide)))
    · exact False.elim (free 2 12 (by decide) (by decide) on
        (tail 2 (by decide) (by decide)) (tail 14 (by decide) (by decide)) (tail 26 (by decide) (by decide)))
    · exact False.elim (free 3 11 (by decide) (by decide) on
        (tail 2 (by decide) (by decide)) (tail 13 (by decide) (by decide)) (tail 24 (by decide) (by decide)))
    · exact False.elim (free 4 13 (by decide) (by decide) on
        (tail 5 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 31 (by decide) (by decide)))
    · exact False.elim (free 5 7 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 14 (by decide) (by decide)))
    · exact False.elim (free 6 7 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 8 (by decide) (by decide)) (tail 15 (by decide) (by decide)))
    · exact False.elim (free 7 6 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 13 (by decide) (by decide)))
    · exact False.elim (free 8 4 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 8 (by decide) (by decide)))
    · decide
    · exact False.elim (free 10 2 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 2 (by decide) (by decide)) (tail 4 (by decide) (by decide)))
    · exact False.elim (free 11 1 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 1 (by decide) (by decide)) (tail 2 (by decide) (by decide)))
  exact Nat.le_trans (sub_count (p := s) (q := (513:Nat).testBit) 0 12 sub) (by decide +kernel)

private theorem head2 {s : Nat → Bool} (free : Free s 45)
    (classified : mask (fun j => s (12+j)) 0 33 = 7969628599) : count s 0 12 ≤ 0 := by
  have tail := tail_site classified
  have sub (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+12) (on : s i = true) :
      (0 : Nat).testBit i = true := by
    have cases12 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (free 0 13 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 14 (by decide) (by decide)) (tail 27 (by decide) (by decide)))
    · exact False.elim (free 1 12 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 13 (by decide) (by decide)) (tail 25 (by decide) (by decide)))
    · exact False.elim (free 2 14 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 32 (by decide) (by decide)))
    · exact False.elim (free 3 11 (by decide) (by decide) on
        (tail 2 (by decide) (by decide)) (tail 13 (by decide) (by decide)) (tail 24 (by decide) (by decide)))
    · exact False.elim (free 4 13 (by decide) (by decide) on
        (tail 5 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 31 (by decide) (by decide)))
    · exact False.elim (free 5 7 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 14 (by decide) (by decide)))
    · exact False.elim (free 6 7 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 8 (by decide) (by decide)) (tail 15 (by decide) (by decide)))
    · exact False.elim (free 7 6 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 13 (by decide) (by decide)))
    · exact False.elim (free 8 4 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 8 (by decide) (by decide)))
    · exact False.elim (free 9 10 (by decide) (by decide) on
        (tail 7 (by decide) (by decide)) (tail 17 (by decide) (by decide)) (tail 27 (by decide) (by decide)))
    · exact False.elim (free 10 2 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 2 (by decide) (by decide)) (tail 4 (by decide) (by decide)))
    · exact False.elim (free 11 1 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 1 (by decide) (by decide)) (tail 2 (by decide) (by decide)))
  exact Nat.le_trans (sub_count (p := s) (q := (0:Nat).testBit) 0 12 sub) (by decide +kernel)

private theorem head3 {s : Nat → Bool} (free : Free s 45)
    (classified : mask (fun j => s (12+j)) 0 33 = 7970144695) : count s 0 12 ≤ 0 := by
  have tail := tail_site classified
  have sub (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+12) (on : s i = true) :
      (0 : Nat).testBit i = true := by
    have cases12 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (free 0 13 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 14 (by decide) (by decide)) (tail 27 (by decide) (by decide)))
    · exact False.elim (free 1 13 (by decide) (by decide) on
        (tail 2 (by decide) (by decide)) (tail 15 (by decide) (by decide)) (tail 28 (by decide) (by decide)))
    · exact False.elim (free 2 14 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 32 (by decide) (by decide)))
    · exact False.elim (free 3 13 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 17 (by decide) (by decide)) (tail 30 (by decide) (by decide)))
    · exact False.elim (free 4 13 (by decide) (by decide) on
        (tail 5 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 31 (by decide) (by decide)))
    · exact False.elim (free 5 7 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 14 (by decide) (by decide)))
    · exact False.elim (free 6 7 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 8 (by decide) (by decide)) (tail 15 (by decide) (by decide)))
    · exact False.elim (free 7 10 (by decide) (by decide) on
        (tail 5 (by decide) (by decide)) (tail 15 (by decide) (by decide)) (tail 25 (by decide) (by decide)))
    · exact False.elim (free 8 4 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 8 (by decide) (by decide)))
    · exact False.elim (free 9 10 (by decide) (by decide) on
        (tail 7 (by decide) (by decide)) (tail 17 (by decide) (by decide)) (tail 27 (by decide) (by decide)))
    · exact False.elim (free 10 2 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 2 (by decide) (by decide)) (tail 4 (by decide) (by decide)))
    · exact False.elim (free 11 1 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 1 (by decide) (by decide)) (tail 2 (by decide) (by decide)))
  exact Nat.le_trans (sub_count (p := s) (q := (0:Nat).testBit) 0 12 sub) (by decide +kernel)

private theorem head4 {s : Nat → Bool} (free : Free s 45)
    (classified : mask (fun j => s (12+j)) 0 33 = 7970144731) : count s 0 12 ≤ 1 := by
  have tail := tail_site classified
  have sub (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+12) (on : s i = true) :
      (2048 : Nat).testBit i = true := by
    have cases12 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (free 0 13 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 14 (by decide) (by decide)) (tail 27 (by decide) (by decide)))
    · exact False.elim (free 1 14 (by decide) (by decide) on
        (tail 3 (by decide) (by decide)) (tail 17 (by decide) (by decide)) (tail 31 (by decide) (by decide)))
    · exact False.elim (free 2 14 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 18 (by decide) (by decide)) (tail 32 (by decide) (by decide)))
    · exact False.elim (free 3 12 (by decide) (by decide) on
        (tail 3 (by decide) (by decide)) (tail 15 (by decide) (by decide)) (tail 27 (by decide) (by decide)))
    · exact False.elim (free 4 11 (by decide) (by decide) on
        (tail 3 (by decide) (by decide)) (tail 14 (by decide) (by decide)) (tail 25 (by decide) (by decide)))
    · exact False.elim (free 5 7 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 14 (by decide) (by decide)))
    · exact False.elim (free 6 7 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 8 (by decide) (by decide)) (tail 15 (by decide) (by decide)))
    · exact False.elim (free 7 11 (by decide) (by decide) on
        (tail 6 (by decide) (by decide)) (tail 17 (by decide) (by decide)) (tail 28 (by decide) (by decide)))
    · exact False.elim (free 8 4 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 8 (by decide) (by decide)))
    · exact False.elim (free 9 3 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 3 (by decide) (by decide)) (tail 6 (by decide) (by decide)))
    · exact False.elim (free 10 3 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 7 (by decide) (by decide)))
    · decide
  exact Nat.le_trans (sub_count (p := s) (q := (2048:Nat).testBit) 0 12 sub) (by decide +kernel)

private theorem head5 {s : Nat → Bool} (free : Free s 45)
    (classified : mask (fun j => s (12+j)) 0 33 = 7977791707) : count s 0 12 ≤ 2 := by
  have tail := tail_site classified
  have sub (i : Nat) (_lo : 0 ≤ i) (hi : i < 0+12) (on : s i = true) :
      (2304 : Nat).testBit i = true := by
    have cases12 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases cases12 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact False.elim (free 0 12 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 12 (by decide) (by decide)) (tail 24 (by decide) (by decide)))
    · exact False.elim (free 1 12 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 13 (by decide) (by decide)) (tail 25 (by decide) (by decide)))
    · exact False.elim (free 2 11 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 12 (by decide) (by decide)) (tail 23 (by decide) (by decide)))
    · exact False.elim (free 3 13 (by decide) (by decide) on
        (tail 4 (by decide) (by decide)) (tail 17 (by decide) (by decide)) (tail 30 (by decide) (by decide)))
    · exact False.elim (free 4 11 (by decide) (by decide) on
        (tail 3 (by decide) (by decide)) (tail 14 (by decide) (by decide)) (tail 25 (by decide) (by decide)))
    · exact False.elim (free 5 7 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 14 (by decide) (by decide)))
    · exact False.elim (free 6 6 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 6 (by decide) (by decide)) (tail 12 (by decide) (by decide)))
    · exact False.elim (free 7 6 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 7 (by decide) (by decide)) (tail 13 (by decide) (by decide)))
    · decide
    · exact False.elim (free 9 3 (by decide) (by decide) on
        (tail 0 (by decide) (by decide)) (tail 3 (by decide) (by decide)) (tail 6 (by decide) (by decide)))
    · exact False.elim (free 10 3 (by decide) (by decide) on
        (tail 1 (by decide) (by decide)) (tail 4 (by decide) (by decide)) (tail 7 (by decide) (by decide)))
    · decide
  exact Nat.le_trans (sub_count (p := s) (q := (2304:Nat).testBit) 0 12 sub) (by decide +kernel)

theorem prefix_of_nineteen {s : Nat → Bool} (free : Free s 45) (large : 19 ≤ count s 12 33) :
    count s 0 12 ≤ 2 := by
  have small : Free (fun i => s (12+i)) 33 := free_translate free (by decide)
  have high : 19 ≤ count (fun i => s (12+i)) 0 33 := by
    simpa only [count_translate,Nat.add_zero] using large
  have classified := Dense33.classified small high
  simp only [Dense33.targets,List.mem_cons,List.not_mem_nil,or_false] at classified
  rcases classified with c | c | c | c | c | c
  · have h := head0 free c
    omega
  · have h := head1 free c
    omega
  · have h := head2 free c
    omega
  · have h := head3 free c
    omega
  · have h := head4 free c
    omega
  · have h := head5 free c
    omega

theorem suffix_of_three {s : Nat → Bool} (free : Free s 45) (three : 3 ≤ count s 0 12) :
    count s 12 33 ≤ 18 := by
  by_contra bad
  have := prefix_of_nineteen free (by omega)
  omega

theorem cap_four {s : Nat → Bool} (free : Free s 45) (four : count s 0 12 = 4) :
    count s 0 45 ≤ 22 := by
  have bound := suffix_of_three free (by omega)
  have total := split_count s 0 12 33
  omega


private def checkWord (n w : Nat) : Bool :=
  (List.range n).all (fun a => (List.range n).all (fun d =>
    decide (d = 0 ∨ n ≤ a+3*d ∨ w.testBit a = false ∨ w.testBit (a+d) = false ∨
      w.testBit (a+2*d) = false ∨ w.testBit (a+3*d) = false)))

private theorem checkWord_free {w n : Nat} (ok : checkWord n w = true) : Free w.testBit n := by
  intro a d pos margin b0 b1 b2 b3
  have ha : a ∈ List.range n := List.mem_range.mpr (by omega)
  have hd : d ∈ List.range n := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp (List.all_eq_true.mp ok a ha) d hd
  rcases of_decide_eq_true row with zero | outside | v0 | v1 | v2 | v3
  · omega
  · omega
  · exact Bool.noConfusion (v0.symm.trans b0)
  · exact Bool.noConfusion (v1.symm.trans b1)
  · exact Bool.noConfusion (v2.symm.trans b2)
  · exact Bool.noConfusion (v3.symm.trans b3)

theorem cap_four_sharp : Free (12590834741277 : Nat).testBit 45 ∧
    count (12590834741277 : Nat).testBit 0 12 = 4 ∧ count (12590834741277 : Nat).testBit 0 45 = 22 := by
  exact ⟨checkWord_free (by decide +kernel),by decide +kernel,by decide +kernel⟩

#print axioms cap_four_sharp

#print axioms prefix_of_nineteen
#print axioms suffix_of_three
#print axioms cap_four
end Erdos142Interval90.FourMidpoint
