prelude
import Support26407PackingLedger

namespace Support26407PackingLedger
open Support26407PackingPrices Support26407PackingRows Support26407DirectMasks
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private def unused (K : List Nat) : List Nat :=
  K.filter (fun q => decide (q ≠ 5) && K.all (fun p => decide ((p+1)%q ≠ 0)))

/-- The search lists every unused known ordinary anchor other than five
in increasing order. -/
def unusedAnchors (K : List Nat) : List Nat :=
  (unused K).mergeSort (fun x y : Nat => decide (x ≤ y))

/-- In 65 rows the singleton masks attain the cap. In the other one,
the two lowest anchors form a single chain mask, followed by singletons. -/
def witness (r : PriceRow) : List Nat :=
  if r.weight 1 + r.weight 2 < r.weight 3 then
    3 :: (List.range (r.anchors.length-2)).map (fun i => 2^(i+2))
  else (List.range r.anchors.length).map (fun i => 2^i)

def realizes (r : PriceRow) : Bool :=
  let chosen := witness r
  chosen.all (fun s => decide (s ≠ 0 ∧ s &&& r.full = s)) &&
  decide (chosen.Pairwise (fun s t => s &&& t = 0)) &&
  decide (r.weight 0 + (chosen.map r.weight).sum = r.upper)

private def checked (a : Arm) (r : PriceRow) : Bool :=
  decide (r.anchors.Pairwise (· ≤ ·) ∧ r.anchors.Perm (unused (core a r.mask))) && realizes r

/- Each reflection reduces one row. Keeping the proof constants separate
bounds the kernel memory needed to replay the full certificate. -/
private theorem xRow0 : checked .x Support26407PackingPriceX0.row0 = true := by decide +kernel
private theorem xRow1 : checked .x Support26407PackingPriceX0.row1 = true := by decide +kernel
private theorem xRow2 : checked .x Support26407PackingPriceX0.row2 = true := by decide +kernel
private theorem xRow4 : checked .x Support26407PackingPriceX0.row4 = true := by decide +kernel
private theorem xRow10 : checked .x Support26407PackingPriceX0.row10 = true := by decide +kernel
private theorem xRow16 : checked .x Support26407PackingPriceX0.row16 = true := by decide +kernel
private theorem xRow17 : checked .x Support26407PackingPriceX0.row17 = true := by decide +kernel
private theorem xRow18 : checked .x Support26407PackingPriceX0.row18 = true := by decide +kernel

private theorem xBlock0 : Support26407PackingPriceX0.data.all (checked .x) = true := by
  simp only [Support26407PackingPriceX0.data, List.all_cons, List.all_nil,
    xRow0, xRow1, xRow2, xRow4, xRow10, xRow16, xRow17, xRow18, Bool.true_and]

private theorem xRow20 : checked .x Support26407PackingPriceX1.row20 = true := by decide +kernel
private theorem xRow26 : checked .x Support26407PackingPriceX1.row26 = true := by decide +kernel

private theorem xBlock1 : Support26407PackingPriceX1.data.all (checked .x) = true := by
  simp only [Support26407PackingPriceX1.data, List.all_cons, List.all_nil,
    xRow20, xRow26, Bool.true_and]

private theorem yRow0 : checked .y Support26407PackingPriceY0.row0 = true := by decide +kernel
private theorem yRow1 : checked .y Support26407PackingPriceY0.row1 = true := by decide +kernel
private theorem yRow2 : checked .y Support26407PackingPriceY0.row2 = true := by decide +kernel
private theorem yRow3 : checked .y Support26407PackingPriceY0.row3 = true := by decide +kernel
private theorem yRow4 : checked .y Support26407PackingPriceY0.row4 = true := by decide +kernel
private theorem yRow5 : checked .y Support26407PackingPriceY0.row5 = true := by decide +kernel
private theorem yRow6 : checked .y Support26407PackingPriceY0.row6 = true := by decide +kernel
private theorem yRow7 : checked .y Support26407PackingPriceY0.row7 = true := by decide +kernel

private theorem yBlock0 : Support26407PackingPriceY0.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY0.data, List.all_cons, List.all_nil,
    yRow0, yRow1, yRow2, yRow3, yRow4, yRow5, yRow6, yRow7, Bool.true_and]

private theorem yRow8 : checked .y Support26407PackingPriceY1.row8 = true := by decide +kernel
private theorem yRow9 : checked .y Support26407PackingPriceY1.row9 = true := by decide +kernel
private theorem yRow10 : checked .y Support26407PackingPriceY1.row10 = true := by decide +kernel
private theorem yRow11 : checked .y Support26407PackingPriceY1.row11 = true := by decide +kernel
private theorem yRow12 : checked .y Support26407PackingPriceY1.row12 = true := by decide +kernel
private theorem yRow13 : checked .y Support26407PackingPriceY1.row13 = true := by decide +kernel
private theorem yRow14 : checked .y Support26407PackingPriceY1.row14 = true := by decide +kernel
private theorem yRow16 : checked .y Support26407PackingPriceY1.row16 = true := by decide +kernel

private theorem yBlock1 : Support26407PackingPriceY1.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY1.data, List.all_cons, List.all_nil,
    yRow8, yRow9, yRow10, yRow11, yRow12, yRow13, yRow14, yRow16, Bool.true_and]

private theorem yRow17 : checked .y Support26407PackingPriceY2.row17 = true := by decide +kernel
private theorem yRow18 : checked .y Support26407PackingPriceY2.row18 = true := by decide +kernel
private theorem yRow19 : checked .y Support26407PackingPriceY2.row19 = true := by decide +kernel
private theorem yRow20 : checked .y Support26407PackingPriceY2.row20 = true := by decide +kernel
private theorem yRow21 : checked .y Support26407PackingPriceY2.row21 = true := by decide +kernel
private theorem yRow22 : checked .y Support26407PackingPriceY2.row22 = true := by decide +kernel
private theorem yRow23 : checked .y Support26407PackingPriceY2.row23 = true := by decide +kernel
private theorem yRow24 : checked .y Support26407PackingPriceY2.row24 = true := by decide +kernel

private theorem yBlock2 : Support26407PackingPriceY2.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY2.data, List.all_cons, List.all_nil,
    yRow17, yRow18, yRow19, yRow20, yRow21, yRow22, yRow23, yRow24, Bool.true_and]

private theorem yRow25 : checked .y Support26407PackingPriceY3.row25 = true := by decide +kernel
private theorem yRow26 : checked .y Support26407PackingPriceY3.row26 = true := by decide +kernel
private theorem yRow27 : checked .y Support26407PackingPriceY3.row27 = true := by decide +kernel
private theorem yRow28 : checked .y Support26407PackingPriceY3.row28 = true := by decide +kernel
private theorem yRow29 : checked .y Support26407PackingPriceY3.row29 = true := by decide +kernel
private theorem yRow30 : checked .y Support26407PackingPriceY3.row30 = true := by decide +kernel
private theorem yRow32 : checked .y Support26407PackingPriceY3.row32 = true := by decide +kernel
private theorem yRow33 : checked .y Support26407PackingPriceY3.row33 = true := by decide +kernel

private theorem yBlock3 : Support26407PackingPriceY3.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY3.data, List.all_cons, List.all_nil,
    yRow25, yRow26, yRow27, yRow28, yRow29, yRow30, yRow32, yRow33, Bool.true_and]

private theorem yRow34 : checked .y Support26407PackingPriceY4.row34 = true := by decide +kernel
private theorem yRow35 : checked .y Support26407PackingPriceY4.row35 = true := by decide +kernel
private theorem yRow36 : checked .y Support26407PackingPriceY4.row36 = true := by decide +kernel
private theorem yRow37 : checked .y Support26407PackingPriceY4.row37 = true := by decide +kernel
private theorem yRow38 : checked .y Support26407PackingPriceY4.row38 = true := by decide +kernel
private theorem yRow39 : checked .y Support26407PackingPriceY4.row39 = true := by decide +kernel
private theorem yRow40 : checked .y Support26407PackingPriceY4.row40 = true := by decide +kernel
private theorem yRow41 : checked .y Support26407PackingPriceY4.row41 = true := by decide +kernel

private theorem yBlock4 : Support26407PackingPriceY4.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY4.data, List.all_cons, List.all_nil,
    yRow34, yRow35, yRow36, yRow37, yRow38, yRow39, yRow40, yRow41, Bool.true_and]

private theorem yRow42 : checked .y Support26407PackingPriceY5.row42 = true := by decide +kernel
private theorem yRow43 : checked .y Support26407PackingPriceY5.row43 = true := by decide +kernel
private theorem yRow44 : checked .y Support26407PackingPriceY5.row44 = true := by decide +kernel
private theorem yRow45 : checked .y Support26407PackingPriceY5.row45 = true := by decide +kernel
private theorem yRow46 : checked .y Support26407PackingPriceY5.row46 = true := by decide +kernel
private theorem yRow48 : checked .y Support26407PackingPriceY5.row48 = true := by decide +kernel
private theorem yRow49 : checked .y Support26407PackingPriceY5.row49 = true := by decide +kernel
private theorem yRow50 : checked .y Support26407PackingPriceY5.row50 = true := by decide +kernel

private theorem yBlock5 : Support26407PackingPriceY5.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY5.data, List.all_cons, List.all_nil,
    yRow42, yRow43, yRow44, yRow45, yRow46, yRow48, yRow49, yRow50, Bool.true_and]

private theorem yRow51 : checked .y Support26407PackingPriceY6.row51 = true := by decide +kernel
private theorem yRow52 : checked .y Support26407PackingPriceY6.row52 = true := by decide +kernel
private theorem yRow53 : checked .y Support26407PackingPriceY6.row53 = true := by decide +kernel
private theorem yRow54 : checked .y Support26407PackingPriceY6.row54 = true := by decide +kernel
private theorem yRow56 : checked .y Support26407PackingPriceY6.row56 = true := by decide +kernel
private theorem yRow57 : checked .y Support26407PackingPriceY6.row57 = true := by decide +kernel
private theorem yRow58 : checked .y Support26407PackingPriceY6.row58 = true := by decide +kernel
private theorem yRow60 : checked .y Support26407PackingPriceY6.row60 = true := by decide +kernel

private theorem yBlock6 : Support26407PackingPriceY6.data.all (checked .y) = true := by
  simp only [Support26407PackingPriceY6.data, List.all_cons, List.all_nil,
    yRow51, yRow52, yRow53, yRow54, yRow56, yRow57, yRow58, yRow60, Bool.true_and]

private theorem all_checked (a : Arm) : (data a).all (checked a) = true := by
  cases a with
  | x => simp only [data, List.all_append, xBlock0, xBlock1, Bool.true_and]
  | y => simp only [data, List.all_append, yBlock0, yBlock1, yBlock2, yBlock3, yBlock4,
      yBlock5, yBlock6, Bool.true_and]

theorem anchors_agree (a : Arm) (r : PriceRow) (member : r ∈ data a) :
    r.anchors = unusedAnchors (core a r.mask) := by
  let K := core a r.mask
  have proof := List.all_eq_true.mp (all_checked a) r member
  obtain ⟨sorted, perm⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp proof).1
  have sortedKnown := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (fun _ _ _ h h' => decide_eq_true (Nat.le_trans (of_decide_eq_true h) (of_decide_eq_true h')))
    (fun x y => Bool.or_eq_true_iff.mpr ((Nat.le_total x y).imp decide_eq_true decide_eq_true)) (unused K)
  apply List.Perm.eq_of_pairwise (le := fun x y : Nat => x ≤ y)
    (fun _ _ _ _ ab ba => Nat.le_antisymm ab ba) sorted
  · simpa only [unusedAnchors, K, decide_eq_true_eq] using sortedKnown
  · exact perm.trans (List.mergeSort_perm (unused K) _).symm

theorem attained (a : Arm) (r : PriceRow) (member : r ∈ data a) :
    (∀ s ∈ witness r, s ≠ 0 ∧ s &&& r.full = s) ∧
    (witness r).Pairwise (fun s t => s &&& t = 0) ∧
    r.weight 0 + ((witness r).map r.weight).sum = r.upper := by
  have check := List.all_eq_true.mp (all_checked a) r member
  obtain ⟨both,eq⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp check).2
  obtain ⟨individual,pairs⟩ := Bool.and_eq_true_iff.mp both
  exact ⟨fun s hs => of_decide_eq_true (List.all_eq_true.mp individual s hs),
    of_decide_eq_true pairs, of_decide_eq_true eq⟩

#print axioms anchors_agree
#print axioms attained
end Support26407PackingLedger
