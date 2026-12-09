private def signsFromWord (w : Nat) : Signs := ⟨w.testBit 0, w.testBit 1, w.testBit 2, w.testBit 3, w.testBit 4, w.testBit 5, w.testBit 6, w.testBit 7, w.testBit 8, w.testBit 9, w.testBit 10, w.testBit 11, w.testBit 12, w.testBit 13⟩
private def wordAllowed (w : Nat) : Bool := decide (Allowed (signsFromWord w))

private def pushSign (b : Bool) (n : Nat) : Nat := b.toNat + 2*n
private theorem sign_weight (b : Bool) (k : Nat) : (if b then k else 0) = k * b.toNat := by
  cases b <;> simp

private theorem pushSign_zero (b : Bool) (n : Nat) : (pushSign b n).testBit 0 = b := by
  cases b <;> simp [pushSign, Nat.testBit_zero, Nat.add_mod]

private theorem pushSign_succ (b : Bool) (n i : Nat) :
    (pushSign b n).testBit (i + 1) = n.testBit i := by
  have hd : pushSign b n / 2 = n := by
    cases b <;> simp only [pushSign, Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [Nat.testBit_succ, hd]

private theorem pushSign_lt (b : Bool) {n k : Nat} (hn : n < k) : pushSign b n < 2*k := by
  cases b <;> simp only [pushSign, Bool.toNat_false, Bool.toNat_true] <;> omega

private theorem numericWord_pack (b : Signs) : numericWord b = pushSign b.b0 (pushSign b.b1 (pushSign b.b2 (pushSign b.b3 (pushSign b.b4 (pushSign b.b5 (pushSign b.b6 (pushSign b.b7 (pushSign b.b8 (pushSign b.b9 (pushSign b.b10 (pushSign b.b11 (pushSign b.b12 (pushSign b.b13 (0)))))))))))))) := by
  simp only [numericWord, pushSign, sign_weight]
  omega

private theorem numericWord_bound (b : Signs) : numericWord b < 16384 := by
  rw [numericWord_pack]
  exact pushSign_lt b.b0 (pushSign_lt b.b1 (pushSign_lt b.b2 (pushSign_lt b.b3 (pushSign_lt b.b4 (pushSign_lt b.b5 (pushSign_lt b.b6 (pushSign_lt b.b7 (pushSign_lt b.b8 (pushSign_lt b.b9 (pushSign_lt b.b10 (pushSign_lt b.b11 (pushSign_lt b.b12 (pushSign_lt b.b13 (by decide : 0 < 1))))))))))))))

private theorem signs_numericWord (b : Signs) : signsFromWord (numericWord b) = b := by
  have h0 : (numericWord b).testBit 0 = b.b0 := by
    rw [numericWord_pack]
    exact pushSign_zero _ _
  have h1 : (numericWord b).testBit 1 = b.b1 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 0).trans (pushSign_zero _ _)
  have h2 : (numericWord b).testBit 2 = b.b2 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))
  have h3 : (numericWord b).testBit 3 = b.b3 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))
  have h4 : (numericWord b).testBit 4 = b.b4 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))
  have h5 : (numericWord b).testBit 5 = b.b5 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))
  have h6 : (numericWord b).testBit 6 = b.b6 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))
  have h7 : (numericWord b).testBit 7 = b.b7 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))
  have h8 : (numericWord b).testBit 8 = b.b8 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))
  have h9 : (numericWord b).testBit 9 = b.b9 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))
  have h10 : (numericWord b).testBit 10 = b.b10 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))))
  have h11 : (numericWord b).testBit 11 = b.b11 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))))
  have h12 : (numericWord b).testBit 12 = b.b12 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 11).trans ((pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _))))))))))))
  have h13 : (numericWord b).testBit 13 = b.b13 := by
    rw [numericWord_pack]
    exact (pushSign_succ _ _ 12).trans ((pushSign_succ _ _ 11).trans ((pushSign_succ _ _ 10).trans ((pushSign_succ _ _ 9).trans ((pushSign_succ _ _ 8).trans ((pushSign_succ _ _ 7).trans ((pushSign_succ _ _ 6).trans ((pushSign_succ _ _ 5).trans ((pushSign_succ _ _ 4).trans ((pushSign_succ _ _ 3).trans ((pushSign_succ _ _ 2).trans ((pushSign_succ _ _ 1).trans ((pushSign_succ _ _ 0).trans (pushSign_zero _ _)))))))))))))
  unfold signsFromWord
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

private theorem classify_of_mem (b : Signs) (hm : numericWord b ∈ validWords.toList) :
    choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  have hi := List.idxOf_lt_length_of_mem hm
  have hn : validWords.size = 990 := by decide +kernel
  have hj : choicesFor b < validWords.size := by simpa [choicesFor] using hi
  have hv : validWords[choicesFor b] = numericWord b := by
    exact List.getElem_idxOf hi
  have hw : validWords[choicesFor b]?.getD 0 = numericWord b := by
    rw [Array.getElem?_eq_getElem hj, Option.getD_some, hv]
  refine ⟨hn ▸ hj, ?_⟩
  have e0 : (numericWord b).testBit 0 = b.b0 := congrArg Signs.b0 (signs_numericWord b)
  have e1 : (numericWord b).testBit 1 = b.b1 := congrArg Signs.b1 (signs_numericWord b)
  have e2 : (numericWord b).testBit 2 = b.b2 := congrArg Signs.b2 (signs_numericWord b)
  have e3 : (numericWord b).testBit 3 = b.b3 := congrArg Signs.b3 (signs_numericWord b)
  have e4 : (numericWord b).testBit 4 = b.b4 := congrArg Signs.b4 (signs_numericWord b)
  have e5 : (numericWord b).testBit 5 = b.b5 := congrArg Signs.b5 (signs_numericWord b)
  have e6 : (numericWord b).testBit 6 = b.b6 := congrArg Signs.b6 (signs_numericWord b)
  have e7 : (numericWord b).testBit 7 = b.b7 := congrArg Signs.b7 (signs_numericWord b)
  have e8 : (numericWord b).testBit 8 = b.b8 := congrArg Signs.b8 (signs_numericWord b)
  have e9 : (numericWord b).testBit 9 = b.b9 := congrArg Signs.b9 (signs_numericWord b)
  have e10 : (numericWord b).testBit 10 = b.b10 := congrArg Signs.b10 (signs_numericWord b)
  have e11 : (numericWord b).testBit 11 = b.b11 := congrArg Signs.b11 (signs_numericWord b)
  have e12 : (numericWord b).testBit 12 = b.b12 := congrArg Signs.b12 (signs_numericWord b)
  have e13 : (numericWord b).testBit 13 = b.b13 := congrArg Signs.b13 (signs_numericWord b)
  simp only [unitsAt, hw, unitsOf, declared, List.map_cons, List.map_nil, code, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

private theorem classify_given_table (mem : ∀ {w : Nat}, w < 16384 → wordAllowed w = true → w ∈ validWords.toList)
    (b : Signs) (ok : Allowed b) : choicesFor b < 990 ∧ unitsAt (choicesFor b) = unitsOf b := by
  apply classify_of_mem b
  apply mem (numericWord_bound b)
  simpa [wordAllowed, signs_numericWord] using ok

