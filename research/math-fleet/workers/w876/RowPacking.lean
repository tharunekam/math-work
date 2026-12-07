import QuadraticLabels

/-! Distinct within-row differences for translated pieces of ordinary rulers.
Rows are indexed by their original dyadic exponents. Integer coordinates
allow a late portion of a ruler to be translated into a short interval. -/

namespace SidonRows

def Packed (R : Nat → Int → Prop) : Prop :=
  ∀ i j a b c d, R i a → R i b → R j c → R j d → b < a → d < c →
    a - b = c - d → i = j ∧ a = c ∧ b = d

def DistinctDifferences (g : Nat → Int) (limit : Nat) : Prop :=
  ∀ a b c d, a < limit → b < limit → c < limit → d < limit →
    a ≠ b → g a - g b = g c - g d → a = c ∧ b = d

def translated (g : Nat → Int) (labels : Nat → Nat → Prop)
    (offset : Nat → Int) (j : Nat) (z : Int) : Prop :=
  ∃ a, labels j a ∧ z = offset j + g a

/-- Rows may share one label. Sharing a pair could repeat a difference. -/
theorem packed_translated (g : Nat → Int) (limit : Nat)
    (labels : Nat → Nat → Prop) (offset : Nat → Int)
    (ruler : DistinctDifferences g limit)
    (bounded : ∀ j a, labels j a → a < limit)
    (unique_pair : ∀ i j a b, labels i a → labels i b → labels j a → labels j b →
      a ≠ b → i = j) : Packed (translated g labels offset) := by
  rintro i j x y u v ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    xy _ same
  have ab : a ≠ b := by intro h; subst b; omega
  obtain ⟨rfl, rfl⟩ := ruler a b c d (bounded _ _ ha) (bounded _ _ hb)
    (bounded _ _ hc) (bounded _ _ hd) ab (by omega)
  obtain rfl := unique_pair i j a b ha hb hc hd ab
  exact ⟨rfl, rfl, rfl⟩

/-- Every new difference exceeds the diameter of each earlier row. -/
theorem concatenate (old newRows : Nat → Int → Prop) (cut : Nat) (D : Int)
    (first : Packed old) (second : Packed newRows)
    (short : ∀ j a b, j < cut → old j a → old j b → a - b ≤ D)
    (long : ∀ j a b, cut ≤ j → newRows j a → newRows j b → b < a → D < a - b) :
    Packed (fun j x => if j < cut then old j x else newRows j x) := by
  intro i j a b c d ha hb hc hd hba hdc h
  by_cases hi : i < cut <;> by_cases hj : j < cut <;> simp [hi, hj] at ha hb hc hd
  · exact first i j a b c d ha hb hc hd hba hdc h
  · have := short i a b hi ha hb
    have := long j c d (by omega) hc hd hdc
    omega
  · have := long i a b (by omega) ha hb hba
    have := short j c d hj hc hd
    omega
  · exact second i j a b c d ha hb hc hd hba hdc h

end SidonRows

/-! Strict crossing and wrap exclusion for adjacent closed label intervals. -/

namespace SidonSeam

/-- These are the exact boundary sites crossed for every positive integer step.
The step one interval has endpoints x-r and x+r+1. -/
theorem crosses_for_every_step {r x b : Int} (hr : 0 ≤ r) :
    (∀ h : Int, 1 ≤ h → x-r*h < b ∧ b < x-r*h + (2*r+1)*h) ↔
      x-r < b ∧ b ≤ x+r := by
  constructor
  · intro all
    have one := all 1 (by decide)
    simp only [Int.mul_one] at one
    omega
  · rintro ⟨left, right⟩ h hh
    have scaled := Int.mul_le_mul_of_nonneg_left hh hr
    rw [Int.mul_one] at scaled
    rw [Int.add_mul, Int.mul_assoc, Int.one_mul]
    omega

/-- An odd multiplier m and the symmetric radius (m-3)/2 force strict crossing. -/
theorem strict_seam_crossing {m h x b : Int} (hm : 3 ≤ m) (odd : m % 2 = 1)
    (hh : 1 ≤ h) (near : x-(m-3)/2 ≤ b ∧ b ≤ x+(m-3)/2) :
    x-((m-1)/2)*h < b ∧ b < x-((m-1)/2)*h + m*h := by
  let r := (m-1)/2
  have form : m = 2*r+1 := by dsimp [r]; omega
  have radius : (m-3)/2 = r-1 := by dsimp [r]; omega
  have hcross := (crosses_for_every_step (r := r) (x := x) (b := b)
    (by dsimp [r]; omega)).2 (by omega) h hh
  rw [← form] at hcross
  exact hcross

/-- Distinct integer translates of [0,q) are disjoint. -/
theorem unique_seam_wrap {q b t : Int} (base : 0 ≤ b ∧ b < q)
    (lift : 0 ≤ b+t*q ∧ b+t*q < q) : t = 0 := by
  by_cases pos : 1 ≤ t
  · have shift := Int.mul_le_mul_of_nonneg_right pos (by omega : 0 ≤ q)
    rw [Int.one_mul] at shift
    omega
  by_cases neg : t ≤ -1
  · have shift := Int.mul_le_mul_of_nonneg_right neg (by omega : 0 ≤ q)
    simp at shift
    omega
  omega

/-- If the recovered old endpoints are both in the canonical label range,
the strict crossing occurs at the original boundary. -/
theorem crossing_in_canonical_range {q m h x b u t : Int}
    (hm : 3 ≤ m) (odd : m % 2 = 1) (hh : 1 ≤ h)
    (near : x-(m-3)/2 ≤ b ∧ b ≤ x+(m-3)/2)
    (base : 0 ≤ b ∧ b < q) (ends : 0 ≤ u ∧ u+m*h < q)
    (recovered : u = x-((m-1)/2)*h + t*q) :
    t = 0 ∧ u < b ∧ b < u+m*h := by
  have cross := strict_seam_crossing hm odd hh near
  have interior : u < b+t*q ∧ b+t*q < u+m*h := by omega
  have zero := unique_seam_wrap base (by omega : 0 ≤ b+t*q ∧ b+t*q < q)
  simpa [zero] using And.intro zero interior

/-- Both endpoints of an old row may be used. A point strictly across
a boundary from the other endpoint cannot belong to that closed row. -/
theorem closed_chunk_exclusion {cut : Nat → Int} {i j : Nat} {u v : Int}
    (ordered : ∀ a b : Nat, a ≤ b → cut a ≤ cut b)
    (cross : u < cut j ∧ cut j < v) :
    ¬ (cut i ≤ u ∧ v ≤ cut (i+1)) := by
  intro contained
  by_cases side : j ≤ i
  · have := ordered j i side
    omega
  · have := ordered (i+1) j (by omega)
    omega

/-- The row exclusion includes every integer wrap t, every boundary index j
and every old row i, including rows that share a closed endpoint. -/
theorem recovered_pair_excluded_from_old_row {q m h x u t : Int}
    (cut : Nat → Int) (i j : Nat) (ordered : ∀ a b, a ≤ b → cut a ≤ cut b)
    (hm : 3 ≤ m) (odd : m % 2 = 1) (hh : 1 ≤ h)
    (near : x-(m-3)/2 ≤ cut j ∧ cut j ≤ x+(m-3)/2)
    (base : 0 ≤ cut j ∧ cut j < q) (ends : 0 ≤ u ∧ u+m*h < q)
    (recovered : u = x-((m-1)/2)*h + t*q) :
    ¬ (cut i ≤ u ∧ u+m*h ≤ cut (i+1)) := by
  have crossed := crossing_in_canonical_range hm odd hh near base ends recovered
  exact closed_chunk_exclusion ordered crossed.2

/-- Actual differences in the two rulers are distinct when the new base
is near a seam and the old labels belong to one closed chunk. -/
theorem distinct_from_old_row {q m h x u k : Int}
    (cut : Nat → Int) (i j : Nat) (ordered : ∀ a b, a ≤ b → cut a ≤ cut b)
    (hm : 3 ≤ m) (odd : m % 2 = 1) (hh : 1 ≤ h)
    (unit : ∃ a b : Int, a*(2*m*h)+b*q = 1)
    (near : x-(m-3)/2 ≤ cut j ∧ cut j ≤ x+(m-3)/2)
    (base : 0 ≤ cut j ∧ cut j < q) (chunk : 0 ≤ cut i ∧ cut (i+1) < q)
    (contained : cut i ≤ u ∧ u+k ≤ cut (i+1)) :
    newRuler q m (x+h)-newRuler q m x ≠ oldRuler q (u+k)-oldRuler q u := by
  intro same
  have oddForm : m = 2*((m-1)/2)+1 := by omega
  obtain ⟨step, t, recovered⟩ := recover_interval (by omega : 0 < q) oddForm unit same
  subst k
  exact recovered_pair_excluded_from_old_row cut i j ordered hm odd hh near base
    (by omega) recovered contained

end SidonSeam

/-! Boundary coverage for the eleven replacement rows in SeamTail.js. -/

namespace SidonSeam.Frozen

/-- Successive differences of the old cut labels in rows 35 through 50. -/
def oldWidths : List Nat :=
  [624, 1248, 2497, 4995, 9991, 19982, 39964, 79929,
   159859, 319719, 639439, 1278879, 2557759, 5115518, 10231037, 7050430]

private def prefixWidth : List Nat → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | d :: ds, n+1 => d + prefixWidth ds n

private theorem prefix_ordered (ds : List Nat) {i j : Nat} (h : i ≤ j) :
    prefixWidth ds i ≤ prefixWidth ds j := by
  induction ds generalizing i j with
  | nil => simp [prefixWidth]
  | cons d ds ih =>
    cases i with
    | zero => simp [prefixWidth]
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact Nat.add_le_add_left (ih (by omega)) d

private theorem prefix_le_sum (ds : List Nat) (i : Nat) : prefixWidth ds i ≤ ds.sum := by
  induction ds generalizing i with
  | nil => simp [prefixWidth]
  | cons d ds ih =>
    cases i with
    | zero => simp [prefixWidth]
    | succ i => simpa [prefixWidth] using Nat.add_le_add_left (ih i) d

/-- Cut index 0 is the start of row 35. Cut 16 is the end of row 50.
For larger indices, the function stays at the last cut. -/
def oldCut (i : Nat) : Int := Int.ofNat (prefixWidth oldWidths i)

theorem old_cut_table : (List.range 17).map oldCut =
    [0, 624, 1872, 4369, 9364, 19355, 39337, 79301, 159230, 319089,
     638808, 1278247, 2557126, 5114885, 10230403, 20461440, 27511870] := by decide

theorem old_cut_ordered (i j : Nat) (h : i ≤ j) : oldCut i ≤ oldCut j :=
  Int.ofNat_le.mpr (prefix_ordered oldWidths h)

theorem old_cut_range (i : Nat) : 0 ≤ oldCut i ∧ oldCut i < 27511871 := by
  have cap := prefix_le_sum oldWidths i
  have total : oldWidths.sum = 27511870 := by decide
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (by omega : prefixWidth oldWidths i < 27511871)⟩

/-- The consecutive pairs are the inclusive new label intervals for rows 51 to 61. -/
def newRows : List (Int × Int) :=
  [(20417108,20417516), (20416290,20417107), (20414654,20416289),
   (20411383,20414653), (10180346,10186886), (5064828,5077908),
   (2507069,2533229), (1228190,1280511), (588751,688865), (0,209286),
   (269032,369146)]

/-- A boundary index in the actual 17-entry table witnesses the radius test. -/
def Covered (x : Int) : Prop :=
  ∃ j : Nat, j < 17 ∧ x-50057 ≤ oldCut j ∧ oldCut j ≤ x+50057

private theorem one_interval (j : Nat) {a c x : Int} (hj : j < 17)
    (fits : oldCut j-50057 ≤ a ∧ c ≤ oldCut j+50057)
    (inside : a ≤ x ∧ x ≤ c) : Covered x := by
  exact ⟨j, hj, by omega, by omega⟩

/-- Ten rows use one boundary apiece. Row 60 uses three contiguous pieces.
All proofs range over an arbitrary integer label. -/
theorem all_new_labels_covered {row : Int × Int} {x : Int}
    (member : row ∈ newRows) (inside : row.1 ≤ x ∧ x ≤ row.2) : Covered x := by
  simp only [newRows, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only at inside
  · exact one_interval 15 (by decide) (by decide) inside
  · exact one_interval 15 (by decide) (by decide) inside
  · exact one_interval 15 (by decide) (by decide) inside
  · exact one_interval 15 (by decide) (by decide) inside
  · exact one_interval 14 (by decide) (by decide) inside
  · exact one_interval 13 (by decide) (by decide) inside
  · exact one_interval 12 (by decide) (by decide) inside
  · exact one_interval 11 (by decide) (by decide) inside
  · exact one_interval 10 (by decide) (by decide) inside
  · by_cases first : x ≤ 89394
    · exact one_interval 6 (a := 0) (c := 89394) (by decide) (by decide) (by omega)
    · by_cases second : x ≤ 129358
      · exact one_interval 7 (a := 89395) (c := 129358) (by decide) (by decide) (by omega)
      · exact one_interval 8 (a := 129359) (c := 209286) (by decide) (by decide) (by omega)
  · exact one_interval 9 (by decide) (by decide) inside

/-- The only number-theoretic input here is invertibility of 2*m*h modulo q.
All cutoff labels, bounds and older row boundaries have been instantiated. -/
theorem distinct_from_frozen_old_row {row : Int × Int} {x h u k : Int} (i : Nat)
    (member : row ∈ newRows) (inside : row.1 ≤ x ∧ x ≤ row.2) (hh : 1 ≤ h)
    (unit : ∃ a b : Int, a*(2*100117*h)+b*27511871 = 1)
    (old : oldCut i ≤ u ∧ u+k ≤ oldCut (i+1)) :
    newRuler 27511871 100117 (x+h)-newRuler 27511871 100117 x ≠
      oldRuler 27511871 (u+k)-oldRuler 27511871 u := by
  obtain ⟨j, _, near⟩ := all_new_labels_covered member inside
  exact distinct_from_old_row oldCut i j old_cut_ordered (by decide) (by decide) hh unit
    near (old_cut_range j) ⟨(old_cut_range i).1, (old_cut_range (i+1)).2⟩ old

end SidonSeam.Frozen

/-! Finite row data for the scaled quadratic tail of SeamTail.js. The
bounds on every label follow from the eleven endpoints and monotonicity. -/

namespace SidonSeam.Tail

abbrev Row := Fin 11

def labels (i : Row) : Nat × Nat :=
  match i.val with
  | 0 => (20417108, 20417516)
  | 1 => (20416290, 20417107)
  | 2 => (20414654, 20416289)
  | 3 => (20411383, 20414653)
  | 4 => (10180346, 10186886)
  | 5 => (5064828, 5077908)
  | 6 => (2507069, 2533229)
  | 7 => (1228190, 1280511)
  | 8 => (588751, 688865)
  | 9 => (0, 209286)
  | _ => (269032, 369146)

def size (i : Row) : Nat := (labels i).2 - (labels i).1 + 1
def base (i : Row) : Int := 2 ^ (51 + i.val)
def height (x : Int) : Int := newRuler 27511871 100117 x
def mark (i : Row) (x : Nat) : Int := base i + height x - height (labels i).1

def rowMarks (i : Row) : List Int :=
  (List.range (size i)).map fun t => mark i ((labels i).1 + t)

def marks : List Int := (List.ofFn rowMarks).flatten
def countPairs (n : Nat) : Nat := n*(n-1)/2

theorem canonical_labels :
    ∀ i : Row, (labels i).1 ≤ (labels i).2 ∧ (labels i).2 < 27511871 := by decide

theorem intervals_disjoint : ∀ i j : Row, i ≠ j →
    (labels i).2 < (labels j).1 ∨ (labels j).2 < (labels i).1 := by decide

theorem height_strict {x y : Int} (h : x < y) : height x < height y := by
  have hx := Int.emod_lt_of_pos (100117*x*x) (by decide : (0:Int) < 27511871)
  have hy := Int.emod_nonneg (100117*y*y) (by decide : (27511871:Int) ≠ 0)
  unfold height newRuler
  omega

theorem mark_strict {i : Row} {x y : Nat} (h : x < y) : mark i x < mark i y := by
  have := height_strict (show (x:Int) < (y:Int) by omega)
  unfold mark
  omega

theorem first_mark (i : Row) : mark i (labels i).1 = base i := by
  unfold mark
  omega

private theorem endpoints : ∀ i : Row,
    mark i (labels i).2 < 2*base i ∧ mark i (labels i).2 ≤ 2911702644887500864 := by decide

/-- Every actual mark is in its dyadic row and already present at the
old finite horizon. Only the last label in each of the eleven rows
needs a numerical endpoint comparison. -/
theorem mark_bounds {i : Row} {x : Nat}
    (left : (labels i).1 ≤ x) (right : x ≤ (labels i).2) :
    base i ≤ mark i x ∧ mark i x < 2*base i ∧ mark i x ≤ 2911702644887500864 := by
  have mono : ∀ a b : Nat, a ≤ b → mark i a ≤ mark i b := by
    intro a b hab
    by_cases eq : a = b
    · simp [eq]
    · exact Int.le_of_lt (mark_strict (by omega))
  have lower := mono _ _ left
  have upper := mono _ _ right
  have bound := endpoints i
  rw [first_mark] at lower
  omega

/-- A mark determines its row and its source label. -/
theorem mark_injective {i j : Row} {x y : Nat}
    (lx : (labels i).1 ≤ x) (rx : x ≤ (labels i).2)
    (ly : (labels j).1 ≤ y) (ry : y ≤ (labels j).2)
    (eq : mark i x = mark j y) : i = j ∧ x = y := by
  have bx := mark_bounds lx rx
  have by' := mark_bounds ly ry
  have separated : ∀ a b : Row, a.val < b.val → 2*base a ≤ base b := by decide
  have same : i = j := by
    apply Fin.ext
    by_cases lt : i.val < j.val
    · have := separated i j lt
      omega
    by_cases gt : j.val < i.val
    · have := separated j i gt
      omega
    omega
  subst j
  refine ⟨rfl, ?_⟩
  by_cases lt : x < y
  · have := mark_strict (i := i) lt
    omega
  by_cases gt : y < x
  · have := mark_strict (i := i) gt
    omega
  omega

theorem mem_rowMarks (i : Row) (v : Int) :
    v ∈ rowMarks i ↔ ∃ x : Nat, (labels i).1 ≤ x ∧ x ≤ (labels i).2 ∧ mark i x = v := by
  obtain ⟨valid, _⟩ := canonical_labels i
  simp only [rowMarks, List.mem_map, List.mem_range, size]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨(labels i).1+t, by omega, by omega, he⟩
  · rintro ⟨x, lx, rx, he⟩
    refine ⟨x-(labels i).1, by omega, ?_⟩
    rwa [show (labels i).1+(x-(labels i).1)=x by omega]

/-- The full tail list is strictly increasing, both within and between rows. -/
theorem marks_increasing : marks.Pairwise (· < ·) := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    simp only [rowMarks, List.getElem_map, List.getElem_range]
    exact mark_strict (by omega)
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    have va : a < 11 := by simpa using ha
    have vb : b < 11 := by simpa using hb
    let i : Row := ⟨a, va⟩
    let j : Row := ⟨b, vb⟩
    simp only [List.getElem_ofFn]
    change ∀ x ∈ rowMarks i, ∀ y ∈ rowMarks j, x < y
    intro x hx y hy
    obtain ⟨r, lr, ur, rfl⟩ := (mem_rowMarks i _).mp hx
    obtain ⟨s, ls, us, rfl⟩ := (mem_rowMarks j _).mp hy
    have separated : ∀ c d : Row, c.val < d.val → 2*base c ≤ base d := by decide
    have mid := separated i j hab
    have lo := (mark_bounds lr ur).2.1
    have hi := (mark_bounds ls us).1
    omega

theorem marks_distinct : marks.Nodup :=
  List.nodup_iff_pairwise_ne.mpr (marks_increasing.imp (fun lt => by omega))

theorem row_length (i : Row) : (rowMarks i).length = size i := by simp [rowMarks]

theorem tail_length : marks.length = 513756 := by
  rw [marks, List.length_flatten, List.map_ofFn]
  change (List.ofFn (fun i : Row => (rowMarks i).length)).sum = 513756
  simp only [row_length]
  decide

theorem mark_total : 27522116 - 11 + marks.length = 28035861 := by rw [tail_length]

private theorem countPairs_succ (n : Nat) : countPairs (n+1) = n + countPairs n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [countPairs, Nat.add_one_sub_one, Nat.add_mul,
      Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Count pairs of list positions by pairing each head with its entire tail. -/
def pairsOf {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => xs.length + pairsOf xs
theorem pair_count {α : Type} (l : List α) : pairsOf l = countPairs l.length := by
  induction l with
  | nil => simp [pairsOf, countPairs]
  | cons x xs ih => simp only [pairsOf, List.length_cons, countPairs_succ, ih]

theorem pair_total :
    94637039821837 + (List.ofFn fun i : Row => pairsOf (rowMarks i)).sum =
      94670788151963 := by
  simp only [pair_count, row_length]
  decide

theorem old_horizon_contains_tail {v : Int} (mem : v ∈ marks) :
    v ≤ 2911702644887500864 := by
  obtain ⟨row, hr, hv⟩ := List.mem_flatten.mp mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  obtain ⟨x, lx, rx, rfl⟩ := (mem_rowMarks i _).mp hv
  exact (mark_bounds lx rx).2.2

end SidonSeam.Tail

/-! Difference uniqueness of the eleven actually specified tail rows. -/

namespace SidonSeam.Tail

private abbrev q : Int := 27511871
private abbrev m : Int := 100117
private def res (z : Int) := (m*z*z)%q

private theorem residue_bounds (z w : Int) : -q < res z-res w ∧ res z-res w < q := by
  have hz := Int.emod_nonneg (m*z*z) (by decide : q ≠ 0)
  have hw := Int.emod_nonneg (m*w*w) (by decide : q ≠ 0)
  have hz' := Int.emod_lt_of_pos (m*z*z) (by decide : 0 < q)
  have hw' := Int.emod_lt_of_pos (m*w*w) (by decide : 0 < q)
  unfold res
  omega

private theorem height_difference (x h : Int) :
    height (x+h)-height x = 2*q*(m*h)+(res (x+h)-res x) := by
  unfold height newRuler res
  grind only

/-- A directed difference of the concrete new ruler recovers its two
labels, including the step, on the full canonical label interval. -/
theorem height_difference_injective {x u h k : Int}
    (xlo : 0 ≤ x) (xhi : x < q) (ulo : 0 ≤ u) (uhi : u < q)
    (hlo : 1 ≤ h) (hhi : h < q)
    (same : height (x+h)-height x = height (u+k)-height u) : h = k ∧ x = u := by
  rw [height_difference, height_difference] at same
  have ar := residue_bounds (x+h) x
  have br := residue_bounds (u+k) u
  obtain ⟨rems,steps⟩ := SidonRows.same_digit (by decide : 0 < q)
    ar.1 ar.2 br.1 br.2 same
  have hk : h = k := by dsimp [m] at steps; omega
  subst k
  refine ⟨rfl, ?_⟩
  let c := m*(x+h)*(x+h)/q - m*x*x/q - m*(u+h)*(u+h)/q + m*u*u/q
  have prod : (2*m*h)*(x-u) = q*c := by
    have a := Int.emod_add_mul_ediv (m*(x+h)*(x+h)) q
    have b := Int.emod_add_mul_ediv (m*x*x) q
    have c' := Int.emod_add_mul_ediv (m*(u+h)*(u+h)) q
    have d := Int.emod_add_mul_ediv (m*u*u) q
    unfold res at rems
    dsimp only [c]
    grind only
  obtain ⟨a,b,unit⟩ := concrete_seam_unit hlo hhi
  have mult : x-u = q*(a*c+b*(x-u)) := calc
    _ = (a*(2*m*h)+b*q)*(x-u) := by rw [unit, Int.one_mul]
    _ = a*((2*m*h)*(x-u))+b*q*(x-u) := by grind only
    _ = _ := by rw [prod]; grind only
  have := SidonRows.multiple_in_open_interval (by decide : 0 < q)
    (by omega : -q < x-u) (by omega : x-u < q) mult
  omega

/-- The two concrete tables used for the endpoint coverage and the
coordinate list describe precisely the same eleven rows. -/
theorem tables_agree : ∀ i : Row,
    (((labels i).1 : Int), ((labels i).2 : Int)) ∈ Frozen.newRows := by decide

/-- No positive difference from the actual new labels occurs between
older terminal labels in a single closed chunk. -/
theorem actual_old_exclusion (i : Row) (j : Nat) {x y : Nat} {u k : Int}
    (lx : (labels i).1 ≤ x) (ux : x ≤ (labels i).2)
    (xy : x < y) (uy : y ≤ (labels i).2)
    (contained : Frozen.oldCut j ≤ u ∧ u+k ≤ Frozen.oldCut (j+1)) :
    mark i y - mark i x ≠ oldRuler q (u+k)-oldRuler q u := by
  let h : Int := (y:Int)-x
  have hx : (x:Int)+h = (y:Int) := by dsimp [h]; omega
  have hpos : 1 ≤ h := by dsimp [h]; omega
  have hi := (canonical_labels i).2
  have hsmall : h < q := by dsimp [h,q]; omega
  have no := Frozen.distinct_from_frozen_old_row j (tables_agree i)
    (x := (x:Int)) (h := h) ⟨Int.ofNat_le.mpr lx, Int.ofNat_le.mpr ux⟩ hpos
    (concrete_seam_unit hpos hsmall) contained
  rw [hx] at no
  unfold mark height
  dsimp only [q]
  omega

/-- Equal positive differences in two of the eleven lists force the
same row and the same ordered pair of actual integer coordinates. -/
theorem actual_tail_packing {i j : Row} {a b c d : Int}
    (ha : a ∈ rowMarks i) (hb : b ∈ rowMarks i) (hc : c ∈ rowMarks j) (hd : d ∈ rowMarks j)
    (ba : b < a) (dc : d < c) (same : a-b = c-d) : i = j ∧ a = c ∧ b = d := by
  obtain ⟨ay, aly, auy, rfl⟩ := (mem_rowMarks i a).mp ha
  obtain ⟨ax, alx, aux, rfl⟩ := (mem_rowMarks i b).mp hb
  obtain ⟨cv, clv, cuv, rfl⟩ := (mem_rowMarks j c).mp hc
  obtain ⟨cu, clu, cuu, rfl⟩ := (mem_rowMarks j d).mp hd
  have axy : ax < ay := by
    by_cases rev : ay < ax
    · have := mark_strict (i := i) rev
      omega
    by_cases eq : ax = ay
    · subst ay; omega
    omega
  have ai := (canonical_labels i).2
  have cj := (canonical_labels j).2
  have digits : height ((ax:Int)+((ay:Int)-ax))-height ax =
      height ((cu:Int)+((cv:Int)-cu))-height cu := by
    rw [show (ax:Int)+((ay:Int)-ax)=(ay:Int) by omega,
        show (cu:Int)+((cv:Int)-cu)=(cv:Int) by omega]
    unfold mark at same
    omega
  obtain ⟨step, start⟩ := height_difference_injective
    (Int.natCast_nonneg ax) (by dsimp [q]; omega)
    (Int.natCast_nonneg cu) (by dsimp [q]; omega)
    (by omega) (by dsimp [q]; omega) digits
  have starts : ax = cu := by omega
  have ends : ay = cv := by omega
  have rows : i = j := by
    by_cases eq : i = j
    · exact eq
    · rcases intervals_disjoint i j eq with left | right <;> omega
  subst j; subst cu; subst cv
  exact ⟨rfl, rfl, rfl⟩

/-- Small-diameter rows from the first two epochs cannot use a positive
difference of a new row. -/
theorem excludes_small_diameter (i : Row) {x y : Nat} (xy : x < y) {d : Int}
    (small : d ≤ 27511871) : mark i y-mark i x ≠ d := by
  let h : Int := (y:Int)-x
  have pos : 1 ≤ h := by dsimp [h]; omega
  have e := height_difference (x:Int) h
  rw [show (x:Int)+h=(y:Int) by dsimp [h]; omega] at e
  have b := (residue_bounds (y:Int) (x:Int)).1
  dsimp [q,m] at e b
  unfold mark
  omega

end SidonSeam.Tail
