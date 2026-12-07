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

theorem physicalCount (p : Nat → Bool) (pairMissing : Uncovered 8 p) :
    edgeCount 8 p = pickCount (coreBits p) (six.tripleData.map Prod.fst) +
      (15-pickCount (omitBits 1 p) (powers 15)) + (15-pickCount (omitBits 2 p) (powers 15)) := by
  have h7 : bit (p 7) = 0 := by
    have z := pairMissing 7 (by decide) (by decide)
    simp [bit, z]
  have h11 : bit (p 11) = 0 := by
    have z := pairMissing 11 (by decide) (by decide)
    simp [bit, z]
  have h19 : bit (p 19) = 0 := by
    have z := pairMissing 19 (by decide) (by decide)
    simp [bit, z]
  have h35 : bit (p 35) = 0 := by
    have z := pairMissing 35 (by decide) (by decide)
    simp [bit, z]
  have h67 : bit (p 67) = 0 := by
    have z := pairMissing 67 (by decide) (by decide)
    simp [bit, z]
  have h131 : bit (p 131) = 0 := by
    have z := pairMissing 131 (by decide) (by decide)
    simp [bit, z]
  have c13 := complementary (p 13)
  have c14 := complementary (p 14)
  have c21 := complementary (p 21)
  have c22 := complementary (p 22)
  have c25 := complementary (p 25)
  have c26 := complementary (p 26)
  have c37 := complementary (p 37)
  have c38 := complementary (p 38)
  have c41 := complementary (p 41)
  have c42 := complementary (p 42)
  have c49 := complementary (p 49)
  have c50 := complementary (p 50)
  have c69 := complementary (p 69)
  have c70 := complementary (p 70)
  have c73 := complementary (p 73)
  have c74 := complementary (p 74)
  have c81 := complementary (p 81)
  have c82 := complementary (p 82)
  have c97 := complementary (p 97)
  have c98 := complementary (p 98)
  have c133 := complementary (p 133)
  have c134 := complementary (p 134)
  have c137 := complementary (p 137)
  have c138 := complementary (p 138)
  have c145 := complementary (p 145)
  have c146 := complementary (p 146)
  have c161 := complementary (p 161)
  have c162 := complementary (p 162)
  have c193 := complementary (p 193)
  have c194 := complementary (p 194)
  change (bit (p 7) + (bit (p 11) + (bit (p 13) + (bit (p 14) + (bit (p 19) + (bit (p 21) + (bit (p 22) + (bit (p 25) + (bit (p 26) + (bit (p 28) + (bit (p 35) + (bit (p 37) + (bit (p 38) + (bit (p 41) + (bit (p 42) + (bit (p 44) + (bit (p 49) + (bit (p 50) + (bit (p 52) + (bit (p 56) + (bit (p 67) + (bit (p 69) + (bit (p 70) + (bit (p 73) + (bit (p 74) + (bit (p 76) + (bit (p 81) + (bit (p 82) + (bit (p 84) + (bit (p 88) + (bit (p 97) + (bit (p 98) + (bit (p 100) + (bit (p 104) + (bit (p 112) + (bit (p 131) + (bit (p 133) + (bit (p 134) + (bit (p 137) + (bit (p 138) + (bit (p 140) + (bit (p 145) + (bit (p 146) + (bit (p 148) + (bit (p 152) + (bit (p 161) + (bit (p 162) + (bit (p 164) + (bit (p 168) + (bit (p 176) + (bit (p 193) + (bit (p 194) + (bit (p 196) + (bit (p 200) + (bit (p 208) + (bit (p 224) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))) =
    (bit (p 28) + (bit (p 44) + (bit (p 52) + (bit (p 56) + (bit (p 76) + (bit (p 84) + (bit (p 88) + (bit (p 100) + (bit (p 104) + (bit (p 112) + (bit (p 140) + (bit (p 148) + (bit (p 152) + (bit (p 164) + (bit (p 168) + (bit (p 176) + (bit (p 196) + (bit (p 200) + (bit (p 208) + (bit (p 224) + 0)))))))))))))))))))) +
    (15-(bit (!p 13) + (bit (!p 21) + (bit (!p 25) + (bit (!p 37) + (bit (!p 41) + (bit (!p 49) + (bit (!p 69) + (bit (!p 73) + (bit (!p 81) + (bit (!p 97) + (bit (!p 133) + (bit (!p 137) + (bit (!p 145) + (bit (!p 161) + (bit (!p 193) + 0)))))))))))))))) +
    (15-(bit (!p 14) + (bit (!p 22) + (bit (!p 26) + (bit (!p 38) + (bit (!p 42) + (bit (!p 50) + (bit (!p 70) + (bit (!p 74) + (bit (!p 82) + (bit (!p 98) + (bit (!p 134) + (bit (!p 138) + (bit (!p 146) + (bit (!p 162) + (bit (!p 194) + 0))))))))))))))))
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
