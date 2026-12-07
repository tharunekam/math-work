import QuotientDistance

namespace W9061570.CompositeWindows

def firstPattern (r d : ℕ) : ℕ :=
  if d = 6 ∧ r = 0 then 7 else if d = 6 ∧ r = 2 then 13
  else if d = 8 ∧ r = 5 then 73 else 1

def secondPattern (r d : ℕ) : ℕ :=
  if d = 8 ∧ r = 0 then 17 else if d = 9 ∧ r = 7 then 19
  else if d = 11 ∧ r = 0 then 23 else 1

def PairwiseWindow (q : ℕ → ℕ) (start size : ℕ) : Prop :=
  ∀ i j : Fin size, i < j → (q (start+i.val)).Coprime (q (start+j.val))

theorem extend_pattern {q : ℕ → ℕ} {width : ℕ} (pattern : ℕ → ℕ → ℕ)
    (period : ∀ d, Function.Periodic (fun n => Nat.gcd (q n) (q (n+d))) d)
    (rows : ∀ d r : Fin width, 0 < d.val → r.val < d.val →
      Nat.gcd (q r.val) (q (r.val+d.val)) = pattern r.val d.val)
    {n d : ℕ} (hd : 0 < d) (hw : d < width) :
    Nat.gcd (q n) (q (n+d)) = pattern (n%d) d := by
  calc
    Nat.gcd (q n) (q (n+d)) = Nat.gcd (q (n%d)) (q (n%d+d)) :=
      ((period d).map_mod_nat n).symm
    _ = _ := rows ⟨d,hw⟩ ⟨n%d, lt_trans (Nat.mod_lt _ hd) hw⟩ hd (Nat.mod_lt _ hd)

theorem all_windows {q : ℕ → ℕ} {width : ℕ}
    (h : ∀ n d, 0 < d → d < width → Nat.gcd (q n) (q (n+d)) = 1) :
    ∀ start, PairwiseWindow q start width := by
  intro start i j hij
  have hlt : i.val < j.val := hij
  have hj := j.isLt
  have h' := h (start+i.val) (j.val-i.val) (by omega) (by omega)
  change Nat.gcd (q (start+i.val)) (q (start+j.val)) = 1
  simpa only [show start+i.val+(j.val-i.val) = start+j.val by omega] using h'

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem first_rows : ∀ d r : Fin 12, 0 < d.val → r.val < d.val →
    Nat.gcd (firstQuotient r.val) (firstQuotient (r.val+d.val)) = firstPattern r.val d.val := by
  decide +kernel

theorem second_rows : ∀ d r : Fin 16, 0 < d.val → r.val < d.val →
    Nat.gcd (secondQuotient r.val) (secondQuotient (r.val+d.val)) = secondPattern r.val d.val := by
  decide +kernel

theorem first_six : ∀ start, PairwiseWindow firstQuotient start 6 := by
  apply all_windows
  intro n d hd hw
  rw [extend_pattern firstPattern first_distance_period first_rows hd (by omega)]
  simp [firstPattern, show d ≠ 6 by omega, show d ≠ 8 by omega]

theorem second_eight : ∀ start, PairwiseWindow secondQuotient start 8 := by
  apply all_windows
  intro n d hd hw
  rw [extend_pattern secondPattern second_distance_period second_rows hd (by omega)]
  simp [secondPattern, show d ≠ 8 by omega, show d ≠ 9 by omega, show d ≠ 11 by omega]

theorem first_nine : PairwiseWindow firstQuotient 3 9 := by
  unfold PairwiseWindow
  decide +kernel

theorem second_fifteen : PairwiseWindow secondQuotient 1 15 := by
  unfold PairwiseWindow
  decide +kernel

theorem first_no_ten (n : ℕ) : ¬ PairwiseWindow firstQuotient n 10 := by
  intro h
  have pick : ∀ r : Fin 6, ∃ j : Fin 4,
      (r.val+j.val)%6=0 ∨ (r.val+j.val)%6=2 := by decide
  obtain ⟨j, hj⟩ := pick ⟨n%6, Nat.mod_lt _ (by decide)⟩
  change (n%6+j.val)%6=0 ∨ (n%6+j.val)%6=2 at hj
  have hlt := j.isLt
  have hc := h ⟨j.val,by omega⟩ ⟨j.val+6,by omega⟩ (by change j.val < j.val+6; omega)
  change Nat.gcd (firstQuotient (n+j.val)) (firstQuotient (n+(j.val+6))) = 1 at hc
  rw [← Nat.add_assoc, extend_pattern firstPattern first_distance_period first_rows
    (by decide : 0 < 6) (by decide)] at hc
  rcases hj with hz | hz
  · have hh : (n+j.val)%6=0 := by omega
    simp [firstPattern, hh] at hc
  · have hh : (n+j.val)%6=2 := by omega
    simp [firstPattern, hh] at hc

theorem second_no_sixteen (n : ℕ) : ¬ PairwiseWindow secondQuotient n 16 := by
  intro h
  have pick : ∀ r : Fin 8, ∃ j : Fin 8, (r.val+j.val)%8=0 := by decide
  obtain ⟨j,hj⟩ := pick ⟨n%8, Nat.mod_lt _ (by decide)⟩
  change (n%8+j.val)%8=0 at hj
  have hlt := j.isLt
  have hc := h ⟨j.val,by omega⟩ ⟨j.val+8,by omega⟩ (by change j.val < j.val+8; omega)
  change Nat.gcd (secondQuotient (n+j.val)) (secondQuotient (n+(j.val+8))) = 1 at hc
  rw [← Nat.add_assoc, extend_pattern secondPattern second_distance_period second_rows
    (by decide : 0 < 8) (by decide)] at hc
  have hh : (n+j.val)%8=0 := by omega
  simp [secondPattern, hh] at hc

end W9061570.CompositeWindows
