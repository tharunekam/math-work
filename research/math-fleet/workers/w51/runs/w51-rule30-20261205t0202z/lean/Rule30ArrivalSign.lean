import Rule30WesternEdgeWindow
import Rule30EasternEdgeWindow

/-!
# Recognizing the sign of a Rule 30 site from seven first-arrival readings

Troy Lowry and OpenAI Codex proved the eighteen-tick bound for mirror sites
using periodic edge windows in Rule30ColumnSeparation (R30-20261024-ad6cac).
The binary cube of @AIOvernight, Claude and OpenAI Codex gives a different
selection of readings that decodes eastern coordinates (R30-20261103-84a42c).

Here the two sites may have unrelated radii, and every site's clock begins
at its own first black cell. Five seven-bit patterns identify the western
sites. Every eastern site and the origin avoid those patterns.
-/

namespace W51.ArrivalSign

def samples : List ℕ := [3, 5, 8, 12, 14, 16, 18]

/-- Read the listed ages from least significant to most significant. -/
def code (f : ℕ → Bool) : ℕ :=
  (if f 3 then 1 else 0) + (if f 5 then 2 else 0) + (if f 8 then 4 else 0) +
    (if f 12 then 8 else 0) + (if f 14 then 16 else 0) +
    (if f 16 then 32 else 0) + (if f 18 then 64 else 0)

private def westernCode (n : ℕ) : Bool :=
  n == 12 || n == 59 || n == 76 || n == 103 || n == 120

def readsWest (f : ℕ → Bool) : Bool := westernCode (code f)

private theorem flag_congr (f g : ℕ → Bool) (h : ∀ r ∈ samples, f r = g r) :
    readsWest f = readsWest g := by
  apply congrArg westernCode
  unfold code
  rw [h 3 (by decide), h 5 (by decide), h 8 (by decide), h 12 (by decide),
    h 14 (by decide), h 16 (by decide), h 18 (by decide)]

private theorem sample_bound {r : ℕ} (hr : r ∈ samples) : r < 19 := by
  simp only [samples, List.mem_cons, List.not_mem_nil, or_false] at hr
  omega

def leftRead (d r : ℕ) : Bool := (FirstDiscrepancy.front (d+r)).testBit r
def rightRead (d r : ℕ) : Bool := (MirrorFirst.front (d+r)).testBit r

theorem left_physical (d r : ℕ) (hr : r < 19) :
    leftRead d r = Rule30.state (d+r) (-(d : ℤ)) := by
  rw [leftRead, FirstDiscrepancy.accurate _ _ hr]
  unfold FrozenCorrection.west
  exact congrArg (Rule30.state (d+r)) (by omega)

theorem right_physical (d r : ℕ) (hr : r < 19) :
    rightRead d r = Rule30.state (d+r) (d : ℤ) := by
  rw [rightRead, MirrorFirst.accurate _ _ hr]
  unfold DyadicAncestors.actual
  exact congrArg (Rule30.state (d+r)) (by omega)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem left_table : ∀ d : Fin 24, 0 < d.val → readsWest (leftRead d.val) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem right_table : ∀ d : Fin 256, readsWest (rightRead d.val) = false := by
  decide +kernel

private theorem left_correct (d : ℕ) (positive : 0 < d) : readsWest (leftRead d) = true := by
  by_cases early : d < 24
  · exact left_table ⟨d,early⟩ positive
  · let e := 20+d%4
    have same (r : ℕ) : leftRead d r = leftRead e r := by
      have times : d+r = (e+r)+((d-20)/4)*4 := by dsimp [e]; omega
      unfold leftRead
      rw [times, FirstDiscrepancy.repeat_blocks (e+r) ((d-20)/4) (by dsimp [e]; omega)]
    exact (flag_congr _ _ (fun r _ => same r)).trans
      (left_table ⟨e, by dsimp [e]; omega⟩ (by dsimp [e]; omega))

private theorem right_correct (d : ℕ) : readsWest (rightRead d) = false := by
  have blocks (t m : ℕ) : MirrorFirst.front (t+m*256) = MirrorFirst.front t := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, MirrorFirst.front_period, ih]
  have same (r : ℕ) : rightRead d r = rightRead (d%256) r := by
    unfold rightRead
    rw [show d+r = (d%256+r)+(d/256)*256 by omega, blocks]
  exact (flag_congr _ _ (fun r _ => same r)).trans (right_table ⟨d%256, by omega⟩)

theorem western (d : ℕ) (positive : 0 < d) :
    readsWest (fun r => Rule30.state (d+r) (-(d : ℤ))) = true :=
  (flag_congr _ _ (fun r hr => (left_physical d r (sample_bound hr)).symm)).trans
    (left_correct d positive)

theorem eastern (d : ℕ) : readsWest (fun r => Rule30.state (d+r) (d : ℤ)) = false :=
  (flag_congr _ _ (fun r hr => (right_physical d r (sample_bound hr)).symm)).trans
    (right_correct d)

/-- Sign determination from one local record without the site's radius. -/
theorem sign (z : ℤ) :
    readsWest (fun r => Rule30.state (z.natAbs+r) z) = decide (z < 0) := by
  cases z with
  | ofNat d =>
    change readsWest (fun r => Rule30.state (d+r) (d:ℤ)) = decide ((d:ℤ)<0)
    rw [decide_eq_false (by omega : ¬(d:ℤ)<0)]
    exact eastern d
  | negSucc d =>
    change readsWest (fun r => Rule30.state (d+1+r) (-((d+1:ℕ):ℤ))) =
      decide (Int.negSucc d<0)
    rw [decide_eq_true (by omega : Int.negSucc d<0)]
    exact western (d+1) (by omega)

/-- Every western and every nonnegative site disagree at one of seven
specified ages after their respective first arrivals. -/
theorem opposite_signs (w e : ℕ) (hw : 0 < w) : ∃ r ∈ samples,
    Rule30.state (w+r) (-(w : ℤ)) ≠ Rule30.state (e+r) (e : ℤ) := by
  classical
  by_contra! none
  have same := flag_congr _ _ none
  rw [western w hw, eastern e] at same
  contradiction

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem early256 : ∀ r : Fin 18,
    leftRead 256 r.val = rightRead 256 r.val := by decide +kernel

/-- The uniform endpoint age eighteen is sharp even when all earlier
observations are available. -/
theorem agrees_through_seventeen (r : ℕ) (early : r < 18) :
    Rule30.state (256+r) (-256) = Rule30.state (256+r) 256 :=
  (left_physical 256 r (by omega)).symm.trans
    ((early256 ⟨r, early⟩).trans (right_physical 256 r (by omega)))

/-- The displayed classifier uses seven distinct readings. -/
theorem sample_count : samples.toFinset.card = 7 := by decide

private structure Witness where
  westIndex : ℕ
  eastIndex : ℕ
  differences : List ℕ

private def witnesses : List Witness := [
  ⟨3, 255, [18]⟩,
  ⟨3, 127, [16, 17]⟩,
  ⟨3, 45, [3, 8, 12]⟩,
  ⟨3, 61, [3, 7, 14]⟩,
  ⟨4, 197, [5, 10, 11, 13]⟩,
  ⟨3, 95, [9, 11, 12, 13]⟩,
  ⟨4, 37, [5, 9, 11, 16]⟩,
  ⟨4, 165, [5, 9, 11, 17]⟩,
  ⟨0, 49, [4, 5, 7, 8, 11]⟩,
  ⟨3, 183, [6, 7, 8, 9, 13]⟩,
  ⟨2, 167, [3, 5, 8, 10, 14]⟩,
  ⟨0, 216, [1, 2, 8, 11, 14]⟩,
  ⟨4, 129, [4, 5, 9, 12, 14]⟩,
  ⟨3, 167, [6, 10, 11, 12, 15]⟩,
  ⟨1, 219, [4, 5, 8, 9, 16]⟩,
  ⟨3, 151, [6, 7, 8, 13, 16]⟩,
  ⟨0, 173, [5, 6, 8, 10, 17]⟩,
  ⟨0, 53, [5, 7, 8, 10, 12, 13]⟩,
  ⟨0, 189, [5, 6, 7, 10, 12, 14]⟩,
  ⟨4, 107, [3, 4, 6, 7, 11, 17]⟩,
  ⟨4, 156, [1, 2, 4, 7, 8, 10, 12]⟩,
  ⟨1, 96, [1, 2, 3, 5, 7, 9, 13]⟩,
  ⟨0, 203, [3, 4, 6, 7, 9, 10, 13]⟩,
  ⟨4, 163, [3, 4, 8, 9, 10, 11, 15]⟩,
  ⟨4, 244, [1, 2, 4, 6, 12, 13, 15]⟩,
  ⟨4, 44, [1, 2, 4, 9, 13, 14, 17]⟩,
  ⟨4, 240, [1, 2, 6, 10, 12, 13, 14, 15]⟩,
  ⟨0, 236, [1, 2, 4, 9, 13, 14, 15, 16]⟩,
  ⟨3, 196, [1, 2, 3, 4, 5, 7, 9, 10, 15]⟩]

private def correctWitness (w : Witness) : Bool :=
  (List.range 19).all fun r => decide
    ((leftRead (w.westIndex+1) r ≠ rightRead (w.eastIndex+1) r) ↔ r ∈ w.differences)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem witnesses_correct : witnesses.all correctWitness = true := by decide +kernel

/-- Choose a reading that distinguishes the first remaining pair. Each branch
removes all pairs already distinguished by that choice. -/
def impossible : ℕ → List (List ℕ) → Bool
  | 0, sets => !sets.isEmpty
  | _+1, [] => false
  | k+1, first::rest =>
      first.all fun r => impossible k (rest.filter fun s => !s.contains r)

theorem more_than (k : ℕ) (sets : List (List ℕ)) (q : Finset ℕ)
    (test : impossible k sets = true) (hit : ∀ s ∈ sets, ∃ r ∈ q, r ∈ s) :
    k < q.card := by
  induction k generalizing sets q with
  | zero =>
    cases sets with
    | nil => simp [impossible] at test
    | cons first rest =>
      obtain ⟨r,hr,_⟩ := hit first (by simp)
      exact Finset.card_pos.mpr ⟨r,hr⟩
  | succ k ih =>
    cases sets with
    | nil => simp [impossible] at test
    | cons first rest =>
      obtain ⟨r, hr, inFirst⟩ := hit first (by simp)
      let remaining := rest.filter fun s => !s.contains r
      have branch : impossible k remaining = true :=
        List.all_eq_true.mp test r inFirst
      have stillHit (s : List ℕ) (hs : s ∈ remaining) : ∃ j ∈ q.erase r, j ∈ s := by
        obtain ⟨inRest, skipped⟩ := List.mem_filter.mp hs
        have absent : r ∉ s := by simpa using skipped
        obtain ⟨j,hj,js⟩ := hit s (List.mem_cons_of_mem _ inRest)
        have different : j ≠ r := by rintro rfl; exact absent js
        exact ⟨j, Finset.mem_erase.mpr ⟨different,hj⟩, js⟩
      have lower := ih remaining (q.erase r) branch stillHit
      have erased := Finset.card_erase_of_mem hr
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem needs_seven : impossible 6 (witnesses.map Witness.differences) = true := by
  decide +kernel

/-- Any fixed set of readings through age eighteen that distinguishes all
western sites from all strictly eastern sites contains at least seven ages. -/
theorem seven_necessary (q : Finset ℕ) (window : ∀ r ∈ q, r < 19)
    (separates : ∀ w e : ℕ, 0 < w → 0 < e → ∃ r ∈ q,
      Rule30.state (w+r) (-(w : ℤ)) ≠ Rule30.state (e+r) (e : ℤ)) :
    7 ≤ q.card := by
  apply more_than 6 (witnesses.map Witness.differences) q needs_seven
  intro s hs
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hs
  obtain ⟨r, hr, bad⟩ := separates (w.westIndex+1) (w.eastIndex+1) (Nat.succ_pos _) (Nat.succ_pos _)
  have width := window r hr
  have table : correctWitness w = true := List.all_eq_true.mp witnesses_correct w hw
  have row := List.all_eq_true.mp table r (List.mem_range.mpr width)
  have mismatch : leftRead (w.westIndex+1) r ≠ rightRead (w.eastIndex+1) r := by
    rw [left_physical _ _ width, right_physical _ _ width]
    exact bad
  exact ⟨r, hr, (of_decide_eq_true row).mp mismatch⟩

end W51.ArrivalSign
