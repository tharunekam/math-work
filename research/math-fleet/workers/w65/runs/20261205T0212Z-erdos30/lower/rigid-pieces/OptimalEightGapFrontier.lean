import Mathlib
import FormalConjectures.ErdosProblems.«30»

/-! Bounded search for completion of a finite integer Golomb ruler. -/

namespace W65.OptimalEight

/-- The list of old differences is extended once per accepted mark.
The branch interval leaves one integer per mark still required after x. -/
def completes (bound : Nat) : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, _, _ => true
  | rem + 1, first, marks, used =>
    (List.range' first (bound + 1 - (first + rem))).any fun x =>
      (marks.all fun a => !(used.contains (x - a))) &&
        completes bound rem (x + 1) (x :: marks) (marks.map (fun a => x - a) ++ used)

/-- Relative distances from the current last mark, including zero. -/
def gapWalk (previous used : List Nat) : List Nat → Bool
  | [] => true
  | g :: rest =>
    let fresh := previous.map (fun d => d+g)
    (fresh.all fun d => !(used.contains d)) && gapWalk (0 :: fresh) (fresh ++ used) rest

theorem extract_gaps (cap fuel last : Nat) (earlier used : List Nat)
    (hle : last ≤ cap) (hm : ∀ a ∈ earlier, a ≤ last)
    (hc : completes cap fuel (last+1) (last::earlier) used = true) :
    ∃ w : List Nat, w.length = fuel ∧ (∀ g ∈ w, 0 < g) ∧ w.Nodup ∧
      (∀ g ∈ w, g ∉ used) ∧ last + w.sum ≤ cap ∧
      gapWalk ((last::earlier).map (fun a => last-a)) used w = true := by
  induction fuel generalizing last earlier used with
  | zero => exact ⟨[],rfl,by simp,by simp,by simp,by simpa, rfl⟩
  | succ n ih =>
    rw [completes, List.any_eq_true] at hc
    obtain ⟨x, hx, hgood⟩ := hc
    obtain ⟨ok, nextAccepted⟩ := Bool.and_eq_true_iff.mp hgood
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hx
    simp only [Nat.one_mul] at he
    have hlt : last < x := by omega
    have hcap : x ≤ cap := by omega
    let A := last::earlier
    let g := x-last
    let fresh := A.map (fun a => x-a)
    have hAl (a : Nat) (ha : a ∈ A) : a ≤ last := by
      rcases List.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact hm _ ha
    have nextBound (a : Nat) (ha : a ∈ A) : a ≤ x := (hAl a ha).trans hlt.le
    have hrel : (A.map (fun a => last-a)).map (fun d => d+g) = fresh := by
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      have := hAl a ha
      dsimp [Function.comp,g]
      omega
    obtain ⟨w,hlen,hpos,hnd,havoid,hsum,haccept⟩ :=
      ih x A (fresh++used) hcap nextBound nextAccepted
    have hg : g ∈ fresh := List.mem_map.mpr ⟨last, by simp [A], rfl⟩
    have hgu : g ∉ used := by
      intro h
      have hf := List.all_eq_true.mp ok last (by simp)
      change (!used.contains g) = true at hf
      have hflag := List.contains_iff_mem.mpr h
      exact Bool.false_ne_true ((congrArg Bool.not hflag).symm.trans hf)
    refine ⟨g::w, by simp [hlen], ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · dsimp [g]; omega
      · exact hpos _ ha
    · apply List.nodup_cons.mpr
      refine ⟨?_,hnd⟩
      intro h
      exact havoid g h (List.mem_append.mpr (Or.inl hg))
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hgu
      · intro hu; exact havoid a ha (List.mem_append.mpr (Or.inr hu))
    · simp only [List.sum_cons]
      dsimp [g]
      omega
    · change gapWalk (A.map (fun a => last-a)) used (g::w) = true
      rw [gapWalk,hrel]
      apply Bool.and_eq_true_iff.mpr
      constructor
      · simpa [fresh,A,List.all_map] using ok
      · simpa [A,fresh] using haccept

/-- Ascending positive gap lists whose total fits the remaining budget. -/
def gapShapes (first : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n+1, budget =>
    (List.range' first (budget+1-first)).flatMap fun g =>
      (gapShapes (g+1) n (budget-g)).map (fun tail => g::tail)

theorem shape_complete (gaps : List Nat) (first budget : Nat)
    (hn : gaps.Nodup) (hs : gaps.Pairwise (· ≤ ·))
    (hmin : ∀ g ∈ gaps, first ≤ g) (hbudget : gaps.sum ≤ budget) :
    gaps ∈ gapShapes first gaps.length budget := by
  induction gaps generalizing first budget with
  | nil => simp [gapShapes]
  | cons g gs ih =>
    obtain ⟨hnin, hnd⟩ := List.nodup_cons.mp hn
    obtain ⟨hall,hs'⟩ := List.pairwise_cons.mp hs
    have hfg := hmin g (by simp)
    simp only [List.sum_cons] at hbudget
    simp only [List.length_cons,gapShapes,List.mem_flatMap]
    refine ⟨g,List.mem_range'.mpr ⟨g-first,by omega,by simp only [Nat.one_mul]; omega⟩,?_⟩
    apply List.mem_map.mpr
    refine ⟨gs, ih (g+1) (budget-g) hnd hs' ?_ (by omega), rfl⟩
    intro a ha
    have hga := hall a ha
    have hne : a ≠ g := by rintro rfl; exact hnin ha
    omega

/-- Try gap permutations with immediate rejection of a repeated contiguous sum. -/
def tryGaps (previous used : List Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | n+1, allowed =>
    allowed.any fun g =>
      let fresh := previous.map (fun d => d+g)
      (fresh.all fun d => !(used.contains d)) &&
        tryGaps (0::fresh) (fresh++used) n (allowed.filter (fun a => a != g))

theorem tryGaps_complete (w allowed previous used : List Nat)
    (hn : w.Nodup) (ha : ∀ a ∈ w, a ∈ allowed)
    (h : gapWalk previous used w = true) :
    tryGaps previous used w.length allowed = true := by
  induction w generalizing allowed previous used with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hnot,hnd⟩ := List.nodup_cons.mp hn
    rw [gapWalk,Bool.and_eq_true_iff] at h
    rw [List.length_cons,tryGaps,List.any_eq_true]
    refine ⟨g,ha g (by simp),Bool.and_eq_true_iff.mpr ⟨h.1,?_⟩⟩
    apply ih _ _ _ hnd _ h.2
    intro a ham
    have ne : a ≠ g := by rintro rfl; exact hnot ham
    simpa [List.mem_filter,ne] using ha a (List.mem_cons_of_mem _ ham)

section ShapeCertificates
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem gapShape01 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 6, 7] = false := by decide

private theorem gapShape02 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 6, 8] = false := by decide

private theorem gapShape03 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 6, 9] = false := by decide

private theorem gapShape04 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 6, 10] = false := by decide

private theorem gapShape05 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 6, 11] = false := by decide

private theorem gapShape06 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 6, 12] = false := by decide

private theorem gapShape07 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 7, 8] = false := by decide

private theorem gapShape08 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 7, 9] = false := by decide

private theorem gapShape09 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 7, 10] = false := by decide

private theorem gapShape10 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 7, 11] = false := by decide

private theorem gapShape11 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 8, 9] = false := by decide

private theorem gapShape12 : tryGaps [0] [] 7 [1, 2, 3, 4, 5, 8, 10] = false := by decide

private theorem gapShape13 : tryGaps [0] [] 7 [1, 2, 3, 4, 6, 7, 8] = false := by decide

private theorem gapShape14 : tryGaps [0] [] 7 [1, 2, 3, 4, 6, 7, 9] = false := by decide

private theorem gapShape15 : tryGaps [0] [] 7 [1, 2, 3, 4, 6, 7, 10] = false := by decide

private theorem gapShape16 : tryGaps [0] [] 7 [1, 2, 3, 4, 6, 8, 9] = false := by decide

private theorem gapShape17 : tryGaps [0] [] 7 [1, 2, 3, 5, 6, 7, 8] = false := by decide

private theorem gapShape18 : tryGaps [0] [] 7 [1, 2, 3, 5, 6, 7, 9] = false := by decide

private theorem gapShape19 : tryGaps [0] [] 7 [1, 2, 4, 5, 6, 7, 8] = false := by decide

private theorem no_admissible_gap_shape : (gapShapes 1 7 33).any (tryGaps [0] [] 7) = false := by
  have hs : gapShapes 1 7 33 = [[1, 2, 3, 4, 5, 6, 7],
      [1, 2, 3, 4, 5, 6, 8],
      [1, 2, 3, 4, 5, 6, 9],
      [1, 2, 3, 4, 5, 6, 10],
      [1, 2, 3, 4, 5, 6, 11],
      [1, 2, 3, 4, 5, 6, 12],
      [1, 2, 3, 4, 5, 7, 8],
      [1, 2, 3, 4, 5, 7, 9],
      [1, 2, 3, 4, 5, 7, 10],
      [1, 2, 3, 4, 5, 7, 11],
      [1, 2, 3, 4, 5, 8, 9],
      [1, 2, 3, 4, 5, 8, 10],
      [1, 2, 3, 4, 6, 7, 8],
      [1, 2, 3, 4, 6, 7, 9],
      [1, 2, 3, 4, 6, 7, 10],
      [1, 2, 3, 4, 6, 8, 9],
      [1, 2, 3, 5, 6, 7, 8],
      [1, 2, 3, 5, 6, 7, 9],
      [1, 2, 4, 5, 6, 7, 8]] := by decide
  rw [hs]
  simp [gapShape01, gapShape02, gapShape03, gapShape04, gapShape05, gapShape06, gapShape07, gapShape08, gapShape09, gapShape10, gapShape11, gapShape12, gapShape13, gapShape14, gapShape15, gapShape16, gapShape17, gapShape18, gapShape19]
end ShapeCertificates
theorem no_completion_34 : completes 34 8 1 [] [] = false := by
  cases whole : completes 34 8 1 [] [] with
  | false => rfl
  | true =>
    exfalso
    rw [completes,List.any_eq_true] at whole
    obtain ⟨x,hx,ha⟩ := whole
    obtain ⟨i,hi,hv⟩ := List.mem_range'.mp hx
    simp only [Nat.one_mul] at hv
    have xcap : x ≤ 34 := by omega
    have xpos : 0 < x := by omega
    have nextAccepted : completes 34 7 (x+1) [x] [] = true := (Bool.and_eq_true_iff.mp ha).2
    obtain ⟨w,hlen,hpos,hnd,_,hsum,haccept⟩ :=
      extract_gaps 34 7 x [] [] xcap (by simp) nextAccepted
    let sorted := w.mergeSort (fun a b => decide (a ≤ b))
    have perm : sorted.Perm w := List.mergeSort_perm _ _
    have ord : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) _
    have hns : sorted.Nodup := perm.nodup_iff.mpr hnd
    have hslen : sorted.length = 7 := perm.length_eq.trans hlen
    have hssum : sorted.sum ≤ 33 := by rw [perm.sum_eq]; omega
    have hshape := shape_complete sorted 1 33 hns ord
      (fun a ha => hpos a (perm.mem_iff.mp ha)) hssum
    rw [hslen] at hshape
    have ht := tryGaps_complete w sorted [0] [] hnd
      (fun a ha => perm.mem_iff.mpr ha) (by simpa using haccept)
    rw [hlen] at ht
    have found : (gapShapes 1 7 33).any (tryGaps [0] [] 7) = true :=
      List.any_eq_true.mpr ⟨sorted,hshape,ht⟩
    exact Bool.false_ne_true (no_admissible_gap_shape.symm.trans found)

#print axioms extract_gaps
#print axioms shape_complete
#print axioms tryGaps_complete
#print axioms no_completion_34
end W65.OptimalEight
namespace W65.OptimalEight

/-- Every Sidon completion survives the search. The remaining marks are taken in
increasing order. Each recorded difference comes from two previously chosen marks. -/
theorem completes_of_sidon (S : Finset Nat) (hS : IsSidon (S : Set Nat))
    (bound fuel first : Nat) (marks used : List Nat) (avail : Finset Nat)
    (hm : ∀ a ∈ marks, a ∈ S ∧ a < first)
    (hu : ∀ d ∈ used, ∃ a ∈ marks, ∃ b ∈ marks, b < a ∧ d = a - b)
    (ha : ∀ a ∈ avail, a ∈ S ∧ first ≤ a ∧ a ≤ bound)
    (hc : fuel ≤ avail.card) : completes bound fuel first marks used = true := by
  change ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + c = b + d → (a = b ∧ c = d) ∨ (a = d ∧ c = b) at hS
  induction fuel generalizing first marks used avail with
  | zero => rfl
  | succ n ih =>
    have hne : avail.Nonempty := Finset.card_pos.mp (by omega)
    let x := avail.min' hne
    have hx : x ∈ avail := Finset.min'_mem _ _
    obtain ⟨hxs, hfirst, hbound⟩ := ha x hx
    have hsmall (y : Nat) (hy : y ∈ avail.erase x) : x < y := by
      obtain ⟨hne', hy'⟩ := Finset.mem_erase.mp hy
      have := Finset.min'_le avail y hy'
      change x ≤ y at this
      omega
    have hrest : n ≤ (avail.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    have hsubset : avail.erase x ⊆ Finset.Icc (x+1) bound := by
      intro y hy
      exact Finset.mem_Icc.mpr ⟨hsmall y hy, (ha y (Finset.mem_erase.mp hy).2).2.2⟩
    have hroom := Finset.card_le_card hsubset
    rw [Nat.card_Icc] at hroom
    rw [completes]
    apply List.any_eq_true.mpr
    refine ⟨x, List.mem_range'.mpr ⟨x-first, by omega, by simp only [Nat.one_mul]; omega⟩, ?_⟩
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply List.all_eq_true.mpr
      intro a ha'
      obtain ⟨has, hale⟩ := hm a ha'
      have hnot : x-a ∉ used := by
        intro hd
        obtain ⟨p, hp, q, hq, hqp, heq⟩ := hu (x-a) hd
        obtain ⟨hps, hple⟩ := hm p hp
        obtain ⟨hqs, _⟩ := hm q hq
        have heq' : x + q = p + a := by omega
        rcases hS x hxs p hps q hqs a has heq' with h | h <;> omega
      cases h : used.contains (x-a) with
      | false => rfl
      | true => exact False.elim (hnot (List.contains_iff_mem.mp h))
    · apply ih (avail := avail.erase x)
      · intro a h
        rcases List.mem_cons.mp h with rfl | h'
        · exact ⟨hxs, by omega⟩
        · obtain ⟨hmem, hlt⟩ := hm a h'
          exact ⟨hmem, by omega⟩
      · intro d hd
        rcases List.mem_append.mp hd with hd | hd
        · obtain ⟨a, ham, heq⟩ := List.mem_map.mp hd
          refine ⟨x, by simp, a, List.mem_cons_of_mem _ ham, ?_, heq.symm⟩
          have := (hm a ham).2
          omega
        · obtain ⟨a, ham, b, hbm, hlt, e⟩ := hu d hd
          exact ⟨a, List.mem_cons_of_mem _ ham, b, List.mem_cons_of_mem _ hbm, hlt, e⟩
      · intro a h
        obtain ⟨hs, _, htop⟩ := ha a (Finset.mem_erase.mp h).2
        exact ⟨hs, hsmall a h, htop⟩
      · exact hrest

set_option maxHeartbeats 1600000 in
theorem h34_le_seven : Erdos30.h 34 ≤ 7 := by
  classical
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.sup_le
  intro S h
  obtain ⟨hi, hs⟩ := Finset.mem_filter.mp h
  have hsub := Finset.mem_powerset.mp hi
  apply Nat.le_of_not_gt
  intro hc
  have ht := completes_of_sidon S hs 34 8 1 [] [] S (by simp) (by simp)
    (by intro a ha; exact ⟨ha, Finset.mem_Icc.mp (hsub ha)⟩) (by omega)
  exact Bool.false_ne_true (no_completion_34.symm.trans ht)

def sevenMarks : Finset Nat := {1,2,5,10,16,23,33}
def eightMarks : Finset Nat := {1,2,5,10,16,23,33,35}

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem h34_eq_seven : Erdos30.h 34 = 7 := by
  apply Nat.le_antisymm h34_le_seven
  have hc : sevenMarks.card = 7 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (by decide), ?_⟩
  change ∀ a ∈ sevenMarks, ∀ b ∈ sevenMarks, ∀ c ∈ sevenMarks, ∀ d ∈ sevenMarks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

theorem eight_le_h35 : 8 ≤ Erdos30.h 35 := by
  have hc : eightMarks.card = 8 := by decide
  rw [← hc]
  unfold Erdos30.h Finset.maxSidonSubsetCard
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (by decide), ?_⟩
  change ∀ a ∈ eightMarks, ∀ b ∈ eightMarks, ∀ c ∈ eightMarks, ∀ d ∈ eightMarks,
    a+c=b+d → (a=b ∧ c=d) ∨ (a=d ∧ c=b)
  decide

#print axioms completes_of_sidon
#print axioms h34_le_seven
#print axioms h34_eq_seven
#print axioms eight_le_h35
end W65.OptimalEight
