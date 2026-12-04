import W19NestFirstTrace

/-!
Translate the already-verified S(0) terminal phases to arbitrary odd
starting clocks. Independently many BC-only and AC-only rounds precede
the final AB-only rounds. All actual suffix events have the same gap.
The result is local to clock paths and does not assert an online game run.
-/

namespace W19OddFlatTail

open W19ClockTraps W19EventModel W19NestFirstClocks W19NestFirstTrace

def translate (s d : Clocks) : Clocks :=
  ⟨s.ab+2*d.ab, s.ac+2*d.ac, s.bc+2*d.bc⟩

theorem legal_translate (e s d : Clocks) (v : Move) :
    Legal (translate e d) (translate s d) v ↔ Legal e s v := by
  rcases v with ⟨o,f,g⟩
  by_cases ha : s.ac=e.ac <;> by_cases hb : s.bc=e.bc <;> cases o <;>
    simp [Legal,Ready,Cuttable,activeAB,activeAC,activeBC,cDone,translate,Nat.add_mod,ha,hb]

theorem advance_translate (s d : Clocks) (v : Move) :
    advance (translate s d) v = translate (advance s v) d := by
  rcases v with ⟨o,f,g⟩
  cases o <;> simp [advance,translate,Nat.add_right_comm]

theorem segment_translate {e s t : Clocks} {w : List Event} (h : Segment e s w t) (d : Clocks) :
    Segment (translate e d) (translate s d) w (translate t d) := by
  induction w generalizing s with
  | nil =>
    have he : s=t := h.2
    subst t
    exact Segment.nil _ _
  | cons v w ih =>
    exact Segment.cons ((legal_translate e s d v.move).mpr h.1.1)
      (advance_translate s d v.move) (ih ⟨h.1.2,h.2⟩)

def cbPairs (h : ℕ) : ℕ → List Event
  | 0 => []
  | r+1 => ev .c false true h :: ev .b false true h :: cbPairs h r

def tailWord (p q r h : ℕ) : List Event :=
  cbPairs h r ++ [ev .c true true h, ev .b true true h] ++
    acBlock (List.replicate q (h,h)) ++ [ev .a true true h] ++ abBlock (List.replicate p (h,h))

private theorem rotate (r h : ℕ) (w : List Event) :
    bcBlock (List.replicate r (h,h)) ++ (ev .b false true h :: w) =
      ev .b false true h :: (cbPairs h r ++ w) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [List.replicate_succ, bcBlock, cbPairs, List.cons_append, ih]

theorem remove_two_initial (p q r h : ℕ) :
    word (List.replicate r (h,h)) (List.replicate q (h,h)) (List.replicate p (h,h)) h h h h =
      ev .a true true 0 :: ev .b false true h :: tailWord p q r h := by
  simp only [word, tailWord, bcHandoff, List.append_assoc, List.cons_append, List.nil_append, rotate]

theorem base_tail (p q r h : ℕ) :
    Segment (ends p q r) ⟨1,1,1⟩ (tailWord p q r h) (ends p q r) := by
  have hw := word_complete (List.replicate r (h,h)) (List.replicate q (h,h))
    (List.replicate p (h,h)) h h h h
  rw [remove_two_initial, List.length_replicate, List.length_replicate, List.length_replicate] at hw
  exact ⟨hw.1.2.2, hw.2⟩

/-- For arbitrary odd starting coordinates and independently many positive
remaining pairs of cuts, the explicit common-height suffix is legal and
ends at the prescribed coordinates. The positive pair counts are p+1,
q+1, and r+1, in AB, AC, BC order. -/
theorem odd_tail (s : Clocks) (p q r h : ℕ)
    (hab : s.ab%2=1) (hac : s.ac%2=1) (hbc : s.bc%2=1) :
    let e : Clocks := ⟨s.ab+2*(p+1),s.ac+2*(q+1),s.bc+2*(r+1)⟩
    Segment e s (tailWord p q r h) e := by
  let d : Clocks := ⟨s.ab/2,s.ac/2,s.bc/2⟩
  have hs : translate ⟨1,1,1⟩ d=s := by
    cases s
    simp only [translate,d,Clocks.mk.injEq] at *
    omega
  have he : translate (ends p q r) d =
      ⟨s.ab+2*(p+1),s.ac+2*(q+1),s.bc+2*(r+1)⟩ := by
    simp only [ends,translate,d,Clocks.mk.injEq]
    omega
  simpa only [hs,he] using segment_translate (base_tail p q r h) d

private theorem trace_head (o : Owner) (v : Event) (xs : List Event) :
    ownerTrace o (v::xs) = if v.move.owner == o then v :: ownerTrace o xs else ownerTrace o xs :=
  List.filter_cons

/-- Each vertex's remaining reader word uses only its two local counts. -/
theorem owner_words (p q r h : ℕ) :
    let w := tailWord p q r h
    ownerTrace .a w =
      List.replicate q (ev .a false true h) ++ [ev .a true true h] ++ List.replicate p (ev .a true false h) ∧
    ownerTrace .b w =
      List.replicate r (ev .b false true h) ++ [ev .b true true h] ++ List.replicate p (ev .b true false h) ∧
    ownerTrace .c w =
      List.replicate r (ev .c false true h) ++ [ev .c true true h] ++ List.replicate q (ev .c true false h) := by
  have hw := word_traces (List.replicate r (h,h)) (List.replicate q (h,h))
    (List.replicate p (h,h)) h h h h
  rw [remove_two_initial] at hw
  simp only [trace_head, List.map_replicate] at hw
  change (_ ∧ _ ∧ _) at hw
  have hb : List.replicate r (ev .b false true h) ++
      [ev .b false true h, ev .b true true h] =
      ev .b false true h :: (List.replicate r (ev .b false true h) ++ [ev .b true true h]) := by
    rw [show [ev .b false true h, ev .b true true h] =
      [ev .b false true h] ++ [ev .b true true h] from rfl, ← List.append_assoc,
      ← List.replicate_succ', List.replicate_succ]
    rfl
  rw [hb] at hw
  exact ⟨(List.cons.inj hw.1).2, (List.cons.inj hw.2.1).2, hw.2.2⟩

theorem all_gaps (p q r h : ℕ) (v : Event) (hv : v ∈ tailWord p q r h) : v.gap=h := by
  have hm : v ∈ ownerTrace v.move.owner (tailWord p q r h) := by
    exact List.mem_filter.mpr ⟨hv, by simp⟩
  obtain ⟨ha,hb,hc⟩ := owner_words p q r h
  cases ho : v.move.owner with
  | a =>
    rw [ho,ha] at hm
    simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at hm
    rcases hm with ((⟨_,rfl⟩|rfl)|⟨_,rfl⟩) <;> rfl
  | b =>
    rw [ho,hb] at hm
    simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at hm
    rcases hm with ((⟨_,rfl⟩|rfl)|⟨_,rfl⟩) <;> rfl
  | c =>
    rw [ho,hc] at hm
    simp only [List.mem_append,List.mem_replicate,List.mem_singleton] at hm
    rcases hm with ((⟨_,rfl⟩|rfl)|⟨_,rfl⟩) <;> rfl

/-- A suffix spanning old pending gaps realizes h as soon as all those
gaps are ≤h and it contains one new gap exactly h. This explicit
condition is needed when splicing a positive-height tail into a prefix. -/
theorem closes_flat_span {n h : ℕ} (g : Fin n → ℕ) (i j : Fin (n+1))
    (hub : ∀ a : Fin n, i.val ≤ a.val → a.val < j.val → g a ≤ h)
    (heq : ∃ a : Fin n, i.val ≤ a.val ∧ a.val < j.val ∧ g a = h) :
    W19GapTree.intervalMax g i j = h := by
  obtain ⟨a,hi,hj,ha⟩ := heq
  exact le_antisymm ((W19GapTree.intervalMax_le_iff _ _ _ _).mpr hub)
    (ha ▸ W19NestFirstGeometry.gap_le_intervalMax g i j a hi hj)

end W19OddFlatTail
