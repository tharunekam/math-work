namespace E107VerifiedSelection
theorem chooseFrom_map (k : Nat → Bool) (f : α → β) (xs : List α) (o : Nat) :
    chooseFrom k o (xs.map f) = (chooseFrom k o xs).map f := by
  induction xs generalizing o with
  | nil => rfl
  | cons x xs ih => cases h : k o <;> simp [chooseFrom, h, ih]
theorem chooseFrom_append (k : Nat → Bool) (xs ys : List α) (o : Nat) :
    chooseFrom k o (xs ++ ys) =
      chooseFrom k o xs ++ chooseFrom k (o + xs.length) ys := by
  induction xs generalizing o with
  | nil => simp [chooseFrom]
  | cons x xs ih =>
      cases h : k o <;>
        simp [chooseFrom, h, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
end E107VerifiedSelection
private def Q (a : Point) : List Row :=
  (afterP a).flatMap fun b => (afterP b).flatMap fun c =>
    (afterP c).flatMap fun d =>
      ((List.finRange 4).flatMap fun i => [Row.packet a b c d i false, .packet a b c d i true]) ++
        [.start a b c d true, .start a b c d false]
private def C (a : Point) : List Row :=
  (gap a 2).flatMap fun c => (afterP c).flatMap fun d =>
    [Row.flag a c d true, .flag a c d false, .turn a c d true, .turn a c d false] ++
      ((afterP d).flatMap fun e => [.extend a c d e true, .extend a c d e false])
private def F (a : Point) : List Row :=
  (gap a 3).flatMap fun d => (afterP d).flatMap fun e =>
    ((points.filter (fun b => decide (a < b ∧ b < e))).map fun b => Row.avoid a d e b) ++
      ((afterP e).map fun f => Row.stop a d e f)
private def Z := (List.finRange 4).map Row.central
private theorem qFactor : quadRows = points.flatMap Q := rfl
private theorem cFactor : chainRows = points.flatMap C := rfl
private theorem fFactor : fiveRows = points.flatMap F := rfl
private theorem pointsEq : points = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] := by decide +kernel
private theorem rowsSplit : rows =
    (Q 0) ++ (Q 1) ++ (Q 2) ++ (Q 3) ++ (Q 4) ++ (Q 5) ++ (Q 6) ++ (Q 7) ++ (Q 8) ++ (Q 9) ++ (Q 10) ++ (Q 11) ++ (Q 12) ++ (Q 13) ++ (Q 14) ++ (Q 15) ++ (C 0) ++ (C 1) ++ (C 2) ++ (C 3) ++ (C 4) ++ (C 5) ++ (C 6) ++ (C 7) ++ (C 8) ++ (C 9) ++ (C 10) ++ (C 11) ++ (C 12) ++ (C 13) ++ (C 14) ++ (C 15) ++ (F 0) ++ (F 1) ++ (F 2) ++ (F 3) ++ (F 4) ++ (F 5) ++ (F 6) ++ (F 7) ++ (F 8) ++ (F 9) ++ (F 10) ++ (F 11) ++ (F 12) ++ (F 13) ++ (F 14) ++ (F 15) ++ Z := by
  unfold rows
  rw [qFactor, cFactor, fFactor]
  simp only [pointsEq, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.append_nil, List.append_assoc, Z]
section
set_option maxRecDepth 131072
set_option maxHeartbeats 0
private def P (p n : Nat) := (List.range' p n).map packedClause
private def S (o : Nat) (rs : List Row) :=
  (E107VerifiedSelection.chooseFrom selectedMask.testBit o rs).map (fun r => encode r.lits)
private def K (o p n m : Nat) (rs : List Row) : Prop :=
  rs.length = n ∧ P p m = S o rs
private def T (o p n m : Nat) (rs : List Row) : Bool :=
  (rs.length == n) && E107Optimized.clauseListEq (P p m) (S o rs)
private theorem certify {o p n m : Nat} {rs : List Row}
    (h : T o p n m rs = true) : K o p n m rs := by
  change (_ && _) = true at h
  obtain ⟨hn, he⟩ := Bool.and_eq_true.mp h
  exact ⟨by simpa using hn, E107Optimized.clauseListEq_sound he⟩
private theorem pAdd (p m n : Nat) : P p (m+n) = P p m ++ P (p+m) n := by
  simpa only [P, List.map_append] using
    congrArg (List.map packedClause) (List.range'_append_1 (s:=p) (m:=m) (n:=n)).symm
private theorem sAdd (o : Nat) (xs ys : List Row) :
    S o (xs ++ ys) = S o xs ++ S (o + xs.length) ys := by
  simp only [S, E107VerifiedSelection.chooseFrom_append, List.map_append]
private theorem join {o p n m n' m' : Nat} {xs ys : List Row}
    (hx : K o p n m xs) (hy : K (o+n) (p+m) n' m' ys) :
    K o p (n+n') (m+m') (xs ++ ys) := by
  refine ⟨by simp only [List.length_append, hx.1, hy.1], ?_⟩
  rw [pAdd, sAdd, hx.1, ← hx.2, ← hy.2]
private theorem b0 : K 0 0 4550 562 (Q 0) := certify (by decide +kernel)
private theorem b1 : K 4550 562 3640 608 (Q 1) := certify (by decide +kernel)
private theorem b2 : K 8190 1170 2860 675 (Q 2) := certify (by decide +kernel)
private theorem b3 : K 11050 1845 2200 594 (Q 3) := certify (by decide +kernel)
private theorem b4 : K 13250 2439 1650 467 (Q 4) := certify (by decide +kernel)
private theorem b5 : K 14900 2906 1200 378 (Q 5) := certify (by decide +kernel)
private theorem b6 : K 16100 3284 840 224 (Q 6) := certify (by decide +kernel)
private theorem b7 : K 16940 3508 560 143 (Q 7) := certify (by decide +kernel)
private theorem b8 : K 17500 3651 350 110 (Q 8) := certify (by decide +kernel)
private theorem b9 : K 17850 3761 200 79 (Q 9) := certify (by decide +kernel)
private theorem b10 : K 18050 3840 100 47 (Q 10) := certify (by decide +kernel)
private theorem b11 : K 18150 3887 40 17 (Q 11) := certify (by decide +kernel)
private theorem b12 : K 18190 3904 10 5 (Q 12) := certify (by decide +kernel)
private theorem b13 : K 18200 3909 0 0 (Q 13) := certify (by decide +kernel)
private theorem b14 : K 18200 3909 0 0 (Q 14) := certify (by decide +kernel)
private theorem b15 : K 18200 3909 0 0 (Q 15) := certify (by decide +kernel)
private theorem b16 : K 18200 3909 1092 619 (C 0) := certify (by decide +kernel)
private theorem b17 : K 19292 4528 884 557 (C 1) := certify (by decide +kernel)
private theorem b18 : K 20176 5085 704 502 (C 2) := certify (by decide +kernel)
private theorem b19 : K 20880 5587 550 445 (C 3) := certify (by decide +kernel)
private theorem b20 : K 21430 6032 420 333 (C 4) := certify (by decide +kernel)
private theorem b21 : K 21850 6365 312 247 (C 5) := certify (by decide +kernel)
private theorem b22 : K 22162 6612 224 167 (C 6) := certify (by decide +kernel)
private theorem b23 : K 22386 6779 154 87 (C 7) := certify (by decide +kernel)
private theorem b24 : K 22540 6866 100 71 (C 8) := certify (by decide +kernel)
private theorem b25 : K 22640 6937 60 47 (C 9) := certify (by decide +kernel)
private theorem b26 : K 22700 6984 32 21 (C 10) := certify (by decide +kernel)
private theorem b27 : K 22732 7005 14 5 (C 11) := certify (by decide +kernel)
private theorem b28 : K 22746 7010 4 0 (C 12) := certify (by decide +kernel)
private theorem b29 : K 22750 7010 0 0 (C 13) := certify (by decide +kernel)
private theorem b30 : K 22750 7010 0 0 (C 14) := certify (by decide +kernel)
private theorem b31 : K 22750 7010 0 0 (C 15) := certify (by decide +kernel)
private theorem b32 : K 22750 7010 1092 546 (F 0) := certify (by decide +kernel)
private theorem b33 : K 23842 7556 858 484 (F 1) := certify (by decide +kernel)
private theorem b34 : K 24700 8040 660 434 (F 2) := certify (by decide +kernel)
private theorem b35 : K 25360 8474 495 404 (F 3) := certify (by decide +kernel)
private theorem b36 : K 25855 8878 360 277 (F 4) := certify (by decide +kernel)
private theorem b37 : K 26215 9155 252 162 (F 5) := certify (by decide +kernel)
private theorem b38 : K 26467 9317 168 83 (F 6) := certify (by decide +kernel)
private theorem b39 : K 26635 9400 105 83 (F 7) := certify (by decide +kernel)
private theorem b40 : K 26740 9483 60 15 (F 8) := certify (by decide +kernel)
private theorem b41 : K 26800 9498 30 27 (F 9) := certify (by decide +kernel)
private theorem b42 : K 26830 9525 12 9 (F 10) := certify (by decide +kernel)
private theorem b43 : K 26842 9534 3 0 (F 11) := certify (by decide +kernel)
private theorem b44 : K 26845 9534 0 0 (F 12) := certify (by decide +kernel)
private theorem b45 : K 26845 9534 0 0 (F 13) := certify (by decide +kernel)
private theorem b46 : K 26845 9534 0 0 (F 14) := certify (by decide +kernel)
private theorem b47 : K 26845 9534 0 0 (F 15) := certify (by decide +kernel)
private theorem b48 : K 26845 9534 4 4 Z := certify (by decide +kernel)
private theorem allBlocks : K 0 0 26849 9538 rows := by
  rw [rowsSplit]
  exact join b0 (join b1 (join b2 (join b3 (join b4 (join b5 (join b6 (join b7 (join b8 (join b9 (join b10 (join b11 (join b12 (join b13 (join b14 (join b15 (join b16 (join b17 (join b18 (join b19 (join b20 (join b21 (join b22 (join b23 (join b24 (join b25 (join b26 (join b27 (join b28 (join b29 (join b30 (join b31 (join b32 (join b33 (join b34 (join b35 (join b36 (join b37 (join b38 (join b39 (join b40 (join b41 (join b42 (join b43 (join b44 (join b45 (join b46 (join b47 (b48))))))))))))))))))))))))))))))))))))))))))))))))
private theorem packedRows_eq :
    (List.range 9538).map packedClause = selectedBase.toList := by
  rw [List.range_eq_range']
  change P 0 9538 = selectedBase.toList
  calc
    P 0 9538 = S 0 rows := allBlocks.2
    _ = selectedBase.toList := by
      simp only [S, selectedBase, E107VerifiedSelection.select, base,
        List.toList_toArray, E107VerifiedSelection.chooseFrom_map]
end
