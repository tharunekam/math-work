prelude
import FleetHelpers.SmallOrdinaryBounds
import FleetHelpers.RootRestriction
import Init.Data.Nat.Bitwise.Lemmas

namespace FleetHelpers.PhysicalEight

open FleetHelpers.MarkedCore
open FleetHelpers.RootRestriction
open FleetHelpers.MarkedDeletion
open FleetHelpers.SmallOrdinaryBounds

def atAtom (items : List Nat) (atom : Nat) : Nat :=
  items[(powers items.length).findIdx (fun a => a == atom)]?.getD 0

def coreBits (p : Nat → Bool) (atom : Nat) : Bool :=
  p (atAtom six.tripleMasks atom <<< 2)

def omitBits (side : Nat) (p : Nat → Bool) (atom : Nat) : Bool :=
  !p ((atAtom six.pairMasks atom <<< 2) ||| side)

private theorem everyFrom {α : Type} {xs : List α} {f : α → Bool}
    (h : ∀ x∈xs, f x = true) : every f xs = true := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have z := h a (by simp)
    have k := ih (fun t ht => h t (List.mem_cons_of_mem a ht))
    simp [every, z, k]

private theorem unionOff {a b k : Nat} (x : a &&& b = 0) (y : a &&& k = 0) :
    a &&& (b ||| k) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have u := congrArg (fun v : Nat => v.testBit i) x
  have v := congrArg (fun z : Nat => z.testBit i) y
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at u v ⊢
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hk : k.testBit i <;> simp_all

theorem absentAtom {a : Nat} {xs : List Nat} {p : Nat → Bool}
    (off : p a = false)
    (disjoint : every (fun b => b == a || (a &&& b) == 0) xs = true) :
    a &&& pickMask p xs = 0 := by
  induction xs with
  | nil => simp [pickMask]
  | cons b xs ih =>
    have data : (b = a ∨ a &&& b = 0) ∧ every (fun x => x == a || (a &&& x) == 0) xs = true := by
      simpa [every] using disjoint
    have tail := ih data.2
    cases chosen : p b with
    | false => simpa [pickMask, chosen] using tail
    | true =>
      have bz : a &&& b = 0 := by
        rcases data.1 with h | h
        · subst b; simp [off] at chosen
        · exact h
      simp only [pickMask, chosen, if_true]
      exact unionOff bz tail

private theorem hitMask {a q k : Nat} (inside : a &&& q = a) (on : a &&& k = a)
    (pos : a ≠ 0) : (q &&& k) != 0 := by
  have eq : a &&& (q &&& k) = a := by rw [← Nat.and_assoc, inside, on]
  apply bne_iff_ne.mpr
  intro h
  simp [h] at eq
  omega

private theorem gapMask {a q k : Nat} (inside : a &&& q = a) (off : a &&& k = 0)
    (pos : a ≠ 0) : (q &&& k) != q := by
  have eq : a &&& (q &&& k) = 0 := by rw [← Nat.and_assoc, inside, off]
  apply bne_iff_ne.mpr
  intro h
  rw [h, inside] at eq
  exact pos eq

theorem bitSelection {a : Nat} {p : Nat → Bool} {xs : List Nat} (member : a∈xs)
    (nonzero : a≠0) (orth : every (fun b => b == a || (a &&& b) == 0) xs = true) :
    (((a &&& pickMask p xs) != 0) = p a) := by
  cases flag : p a with
  | false => simp [absentAtom flag orth]
  | true => simp [selectionContains member flag, nonzero]

theorem physicalCoreSafe (p : Nat → Bool) (safe : Ordinary 8 p) :
    tetraFree six (pickMask (coreBits p) (six.tripleData.map Prod.fst)) = true := by
  apply everyFrom
  intro q hq
  change q ∈ [15, 113, 402, 676, 840, 7169, 25602, 43012, 53256, 197648, 329760, 397376, 598144, 672000, 819712] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨t, membership, absent⟩ := safe 60 (by decide)
    change t ∈ [28, 44, 52, 56] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 1) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 2) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 4) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 8) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 92 (by decide)
    change t ∈ [28, 76, 84, 88] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 1) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 16) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 32) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 64) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 108 (by decide)
    change t ∈ [44, 76, 100, 104] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 2) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 16) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 128) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 256) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 116 (by decide)
    change t ∈ [52, 84, 100, 112] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 4) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 32) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 128) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 512) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 120 (by decide)
    change t ∈ [56, 88, 104, 112] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 8) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 64) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 256) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 512) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 156 (by decide)
    change t ∈ [28, 140, 148, 152] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 1) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 1024) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 2048) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 4096) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 172 (by decide)
    change t ∈ [44, 140, 164, 168] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 2) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 1024) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 8192) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 16384) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 180 (by decide)
    change t ∈ [52, 148, 164, 176] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 4) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 2048) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 8192) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 32768) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 184 (by decide)
    change t ∈ [56, 152, 168, 176] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 8) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 4096) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 16384) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 32768) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 204 (by decide)
    change t ∈ [76, 140, 196, 200] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 16) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 1024) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 65536) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 131072) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 212 (by decide)
    change t ∈ [84, 148, 196, 208] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 32) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 2048) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 65536) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 262144) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 216 (by decide)
    change t ∈ [88, 152, 200, 208] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 64) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 4096) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 131072) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 262144) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 228 (by decide)
    change t ∈ [100, 164, 196, 224] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 128) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 8192) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 65536) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 524288) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 232 (by decide)
    change t ∈ [104, 168, 200, 224] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 256) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 16384) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 131072) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 524288) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
  · obtain ⟨t, membership, absent⟩ := safe 240 (by decide)
    change t ∈ [112, 176, 208, 224] at membership
    simp only [List.mem_cons, List.not_mem_nil, or_false] at membership
    rcases membership with rfl | rfl | rfl | rfl
    · exact gapMask (a := 512) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 32768) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 262144) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)
    · exact gapMask (a := 524288) (by decide) (absentAtom (p := coreBits p) absent (by decide)) (by decide)

theorem legal1 (p : Nat → Bool) (safe : Ordinary 8 p) :
    ∀ row ∈ six.tripleData, coreBits p row.1 = true →
      (row.2 &&& pickMask (omitBits 1 p) (powers 15)) != 0 := by
  intro row inTable selected
  change row ∈ [(1, 7), (2, 25), (4, 42), (8, 52), (16, 193), (32, 322), (64, 388), (128, 584), (256, 656), (512, 800), (1024, 3073), (2048, 5122), (4096, 6148), (8192, 9224), (16384, 10256), (32768, 12320), (65536, 17472), (131072, 18560), (262144, 20736), (524288, 25088)] at inTable
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inTable
  rcases inTable with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨unknown,inList,gap⟩ := safe 29 (by decide)
    change unknown ∈ [13, 21, 25, 28] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 1 = true := by
        change (!p 13) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 2 = true := by
        change (!p 21) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 4 = true := by
        change (!p 25) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 28 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 45 (by decide)
    change unknown ∈ [13, 37, 41, 44] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 1 = true := by
        change (!p 13) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 8 = true := by
        change (!p 37) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 16 = true := by
        change (!p 41) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 44 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 53 (by decide)
    change unknown ∈ [21, 37, 49, 52] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 2 = true := by
        change (!p 21) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 8 = true := by
        change (!p 37) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 32 = true := by
        change (!p 49) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 52 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 57 (by decide)
    change unknown ∈ [25, 41, 49, 56] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 4 = true := by
        change (!p 25) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 16 = true := by
        change (!p 41) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 32 = true := by
        change (!p 49) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 56 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 77 (by decide)
    change unknown ∈ [13, 69, 73, 76] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 1 = true := by
        change (!p 13) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 64 = true := by
        change (!p 69) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 128 = true := by
        change (!p 73) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 76 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 85 (by decide)
    change unknown ∈ [21, 69, 81, 84] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 2 = true := by
        change (!p 21) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 64 = true := by
        change (!p 69) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 256 = true := by
        change (!p 81) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 84 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 89 (by decide)
    change unknown ∈ [25, 73, 81, 88] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 4 = true := by
        change (!p 25) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 128 = true := by
        change (!p 73) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 256 = true := by
        change (!p 81) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 88 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 101 (by decide)
    change unknown ∈ [37, 69, 97, 100] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 8 = true := by
        change (!p 37) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 64 = true := by
        change (!p 69) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 512 = true := by
        change (!p 97) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 100 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 105 (by decide)
    change unknown ∈ [41, 73, 97, 104] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 16 = true := by
        change (!p 41) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 128 = true := by
        change (!p 73) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 512 = true := by
        change (!p 97) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 104 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 113 (by decide)
    change unknown ∈ [49, 81, 97, 112] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 32 = true := by
        change (!p 49) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 256 = true := by
        change (!p 81) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 512 = true := by
        change (!p 97) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 112 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 141 (by decide)
    change unknown ∈ [13, 133, 137, 140] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 1 = true := by
        change (!p 13) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 1024 = true := by
        change (!p 133) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 2048 = true := by
        change (!p 137) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 140 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 149 (by decide)
    change unknown ∈ [21, 133, 145, 148] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 2 = true := by
        change (!p 21) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 1024 = true := by
        change (!p 133) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 4096 = true := by
        change (!p 145) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 148 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 153 (by decide)
    change unknown ∈ [25, 137, 145, 152] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 4 = true := by
        change (!p 25) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 2048 = true := by
        change (!p 137) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 4096 = true := by
        change (!p 145) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 152 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 165 (by decide)
    change unknown ∈ [37, 133, 161, 164] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 8 = true := by
        change (!p 37) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 1024 = true := by
        change (!p 133) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 8192 = true := by
        change (!p 161) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 164 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 169 (by decide)
    change unknown ∈ [41, 137, 161, 168] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 16 = true := by
        change (!p 41) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 2048 = true := by
        change (!p 137) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 8192 = true := by
        change (!p 161) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 168 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 177 (by decide)
    change unknown ∈ [49, 145, 161, 176] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 32 = true := by
        change (!p 49) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 4096 = true := by
        change (!p 145) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 8192 = true := by
        change (!p 161) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 176 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 197 (by decide)
    change unknown ∈ [69, 133, 193, 196] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 64 = true := by
        change (!p 69) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 1024 = true := by
        change (!p 133) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 16384 = true := by
        change (!p 193) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 196 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 201 (by decide)
    change unknown ∈ [73, 137, 193, 200] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 128 = true := by
        change (!p 73) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 2048 = true := by
        change (!p 137) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 16384 = true := by
        change (!p 193) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 200 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 209 (by decide)
    change unknown ∈ [81, 145, 193, 208] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 256 = true := by
        change (!p 81) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 4096 = true := by
        change (!p 145) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 16384 = true := by
        change (!p 193) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 208 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 225 (by decide)
    change unknown ∈ [97, 161, 193, 224] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 1 p 512 = true := by
        change (!p 97) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 8192 = true := by
        change (!p 161) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 1 p 16384 = true := by
        change (!p 193) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 224 = true at selected
      simp [selected] at gap

theorem legal2 (p : Nat → Bool) (safe : Ordinary 8 p) :
    ∀ row ∈ six.tripleData, coreBits p row.1 = true →
      (row.2 &&& pickMask (omitBits 2 p) (powers 15)) != 0 := by
  intro row inTable selected
  change row ∈ [(1, 7), (2, 25), (4, 42), (8, 52), (16, 193), (32, 322), (64, 388), (128, 584), (256, 656), (512, 800), (1024, 3073), (2048, 5122), (4096, 6148), (8192, 9224), (16384, 10256), (32768, 12320), (65536, 17472), (131072, 18560), (262144, 20736), (524288, 25088)] at inTable
  simp only [List.mem_cons, List.not_mem_nil, or_false] at inTable
  rcases inTable with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨unknown,inList,gap⟩ := safe 30 (by decide)
    change unknown ∈ [14, 22, 26, 28] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 1 = true := by
        change (!p 14) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 2 = true := by
        change (!p 22) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 4 = true := by
        change (!p 26) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 28 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 46 (by decide)
    change unknown ∈ [14, 38, 42, 44] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 1 = true := by
        change (!p 14) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 8 = true := by
        change (!p 38) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 16 = true := by
        change (!p 42) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 44 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 54 (by decide)
    change unknown ∈ [22, 38, 50, 52] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 2 = true := by
        change (!p 22) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 8 = true := by
        change (!p 38) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 32 = true := by
        change (!p 50) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 52 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 58 (by decide)
    change unknown ∈ [26, 42, 50, 56] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 4 = true := by
        change (!p 26) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 16 = true := by
        change (!p 42) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 32 = true := by
        change (!p 50) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 56 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 78 (by decide)
    change unknown ∈ [14, 70, 74, 76] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 1 = true := by
        change (!p 14) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 64 = true := by
        change (!p 70) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 128 = true := by
        change (!p 74) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 76 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 86 (by decide)
    change unknown ∈ [22, 70, 82, 84] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 2 = true := by
        change (!p 22) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 64 = true := by
        change (!p 70) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 256 = true := by
        change (!p 82) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 84 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 90 (by decide)
    change unknown ∈ [26, 74, 82, 88] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 4 = true := by
        change (!p 26) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 128 = true := by
        change (!p 74) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 256 = true := by
        change (!p 82) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 88 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 102 (by decide)
    change unknown ∈ [38, 70, 98, 100] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 8 = true := by
        change (!p 38) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 64 = true := by
        change (!p 70) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 512 = true := by
        change (!p 98) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 100 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 106 (by decide)
    change unknown ∈ [42, 74, 98, 104] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 16 = true := by
        change (!p 42) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 128 = true := by
        change (!p 74) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 512 = true := by
        change (!p 98) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 104 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 114 (by decide)
    change unknown ∈ [50, 82, 98, 112] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 32 = true := by
        change (!p 50) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 256 = true := by
        change (!p 82) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 512 = true := by
        change (!p 98) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 112 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 142 (by decide)
    change unknown ∈ [14, 134, 138, 140] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 1 = true := by
        change (!p 14) = true
        simp [gap]
      exact hitMask (a := 1) (by decide) (selectionContains (show 1 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 1024 = true := by
        change (!p 134) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 2048 = true := by
        change (!p 138) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 140 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 150 (by decide)
    change unknown ∈ [22, 134, 146, 148] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 2 = true := by
        change (!p 22) = true
        simp [gap]
      exact hitMask (a := 2) (by decide) (selectionContains (show 2 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 1024 = true := by
        change (!p 134) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 4096 = true := by
        change (!p 146) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 148 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 154 (by decide)
    change unknown ∈ [26, 138, 146, 152] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 4 = true := by
        change (!p 26) = true
        simp [gap]
      exact hitMask (a := 4) (by decide) (selectionContains (show 4 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 2048 = true := by
        change (!p 138) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 4096 = true := by
        change (!p 146) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 152 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 166 (by decide)
    change unknown ∈ [38, 134, 162, 164] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 8 = true := by
        change (!p 38) = true
        simp [gap]
      exact hitMask (a := 8) (by decide) (selectionContains (show 8 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 1024 = true := by
        change (!p 134) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 8192 = true := by
        change (!p 162) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 164 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 170 (by decide)
    change unknown ∈ [42, 138, 162, 168] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 16 = true := by
        change (!p 42) = true
        simp [gap]
      exact hitMask (a := 16) (by decide) (selectionContains (show 16 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 2048 = true := by
        change (!p 138) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 8192 = true := by
        change (!p 162) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 168 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 178 (by decide)
    change unknown ∈ [50, 146, 162, 176] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 32 = true := by
        change (!p 50) = true
        simp [gap]
      exact hitMask (a := 32) (by decide) (selectionContains (show 32 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 4096 = true := by
        change (!p 146) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 8192 = true := by
        change (!p 162) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 176 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 198 (by decide)
    change unknown ∈ [70, 134, 194, 196] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 64 = true := by
        change (!p 70) = true
        simp [gap]
      exact hitMask (a := 64) (by decide) (selectionContains (show 64 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 1024 = true := by
        change (!p 134) = true
        simp [gap]
      exact hitMask (a := 1024) (by decide) (selectionContains (show 1024 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 16384 = true := by
        change (!p 194) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 196 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 202 (by decide)
    change unknown ∈ [74, 138, 194, 200] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 128 = true := by
        change (!p 74) = true
        simp [gap]
      exact hitMask (a := 128) (by decide) (selectionContains (show 128 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 2048 = true := by
        change (!p 138) = true
        simp [gap]
      exact hitMask (a := 2048) (by decide) (selectionContains (show 2048 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 16384 = true := by
        change (!p 194) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 200 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 210 (by decide)
    change unknown ∈ [82, 146, 194, 208] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 256 = true := by
        change (!p 82) = true
        simp [gap]
      exact hitMask (a := 256) (by decide) (selectionContains (show 256 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 4096 = true := by
        change (!p 146) = true
        simp [gap]
      exact hitMask (a := 4096) (by decide) (selectionContains (show 4096 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 16384 = true := by
        change (!p 194) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 208 = true at selected
      simp [selected] at gap
  · obtain ⟨unknown,inList,gap⟩ := safe 226 (by decide)
    change unknown ∈ [98, 162, 194, 224] at inList
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with rfl | rfl | rfl | rfl
    · have omitted : omitBits 2 p 512 = true := by
        change (!p 98) = true
        simp [gap]
      exact hitMask (a := 512) (by decide) (selectionContains (show 512 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 8192 = true := by
        change (!p 162) = true
        simp [gap]
      exact hitMask (a := 8192) (by decide) (selectionContains (show 8192 ∈ powers 15 from by decide) omitted) (by decide)
    · have omitted : omitBits 2 p 16384 = true := by
        change (!p 194) = true
        simp [gap]
      exact hitMask (a := 16384) (by decide) (selectionContains (show 16384 ∈ powers 15 from by decide) omitted) (by decide)
    · change p 224 = true at selected
      simp [selected] at gap

private theorem complementary (x : Bool) : bit x + bit (!x) = 1 := by cases x <;> decide

private def corePart : List Nat := [28,44,52,56,76,84,88,100,104,112,140,148,152,164,168,176,196,200,208,224]
private def leftPart : List Nat := [13,21,25,37,41,49,69,73,81,97,133,137,145,161,193]
private def rightPart : List Nat := [14,22,26,38,42,50,70,74,82,98,134,138,146,162,194]
private def bothPart : List Nat := [7,11,19,35,67,131]
private theorem physicalParts : (masks 8 3).Perm (bothPart++(corePart++(leftPart++rightPart))) := by decide +kernel
private theorem bothCovered : every (fun t => (masks 8 3).contains t && onPair t) bothPart=true := by decide +kernel

private theorem sumOrder {α : Type} {a b : List α} (f : α → Nat) (order : a.Perm b) :
    sumBy f a=sumBy f b := by
  induction order with
  | nil => rfl
  | cons x _ ih => simp [sumBy,ih]
  | swap _ _ _ => simp only [sumBy]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem joinSum {α : Type} (f : α → Nat) (a b : List α) :
    sumBy f (a++b)=sumBy f a+sumBy f b := by
  induction a with
  | nil => simp [sumBy]
  | cons x xs ih => simp [sumBy,ih,Nat.add_assoc]

private theorem complements (p : Nat → Bool) (xs : List Nat) :
    sumBy (indicator p) xs+sumBy (indicator (fun t => !p t)) xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one : indicator p x+indicator (fun t => !p t) x=1 := complementary (p x)
    simp only [sumBy,List.length_cons]; omega

private theorem zeroOnPart (p : Nat → Bool) (xs : List Nat) (absent : ∀ x∈xs, p x=false) : sumBy (indicator p) xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := absent x (by simp)
    have tail := ih (fun j hj => absent j (List.mem_cons_of_mem x hj))
    simp [sumBy,indicator,h,tail]

theorem physicalCount (p : Nat → Bool) (pairMissing : Uncovered 8 p) :
    edgeCount 8 p = pickCount (coreBits p) (six.tripleData.map Prod.fst) +
      (15-pickCount (omitBits 1 p) (powers 15)) + (15-pickCount (omitBits 2 p) (powers 15)) := by
  have partition := sumOrder (indicator p) physicalParts
  simp only [joinSum] at partition
  have dead : sumBy (indicator p) bothPart=0 := by
    apply zeroOnPart
    intro t ht
    have geom : t∈masks 8 3 ∧ onPair t=true := by simpa using everyMem bothCovered ht
    exact pairMissing t geom.1 geom.2
  have old : pickCount (coreBits p) (six.tripleData.map Prod.fst)=sumBy (indicator p) corePart := rfl
  have lo : pickCount (omitBits 1 p) (powers 15)=sumBy (indicator (fun t => !p t)) leftPart := rfl
  have ro : pickCount (omitBits 2 p) (powers 15)=sumBy (indicator (fun t => !p t)) rightPart := rfl
  have left := complements p leftPart
  have right := complements p rightPart
  change sumBy (indicator p) leftPart+sumBy (indicator (fun t => !p t)) leftPart=15 at left
  change sumBy (indicator p) rightPart+sumBy (indicator (fun t => !p t)) rightPart=15 at right
  rw [old,lo,ro]
  change sumBy (indicator p) (masks 8 3)=_
  omega

theorem canonicalAssembly (p : Nat → Bool) (safe : Ordinary 8 p) (missing : Uncovered 8 p)
    (density : 34 ≤ edgeCount 8 p) :
    ∃ (index : Nat) (rho target : List Nat), FleetHelpers.MarkedRelabelling.eightParents[index]? = some target ∧
      FleetHelpers.MarkedRelabelling.matchesFamily 8
        (FleetHelpers.MarkedAncestor.assembled (pickMask (omitBits 1 p) (powers 15))
          (pickMask (omitBits 2 p) (powers 15)) (pickMask (coreBits p) (six.tripleData.map Prod.fst))) target rho = true := by
  apply classifyArbitraryEight
  · rwa [←physicalCount p missing]
  · exact legal1 p safe
  · exact legal2 p safe
  · exact physicalCoreSafe p safe

#print axioms physicalCount
#print axioms canonicalAssembly
end FleetHelpers.PhysicalEight
