import HallReflection
import Init.Data.Nat.Bitwise.Lemmas

namespace PrimeWidth.BitSlots

open PrimeWidth.Hall

/-- Store an offset y as bit y, starting with the first integer at offset zero. -/
def encode : List Nat → Nat
  | [] => 0
  | y :: ys => 2^y ||| encode ys

theorem encode_spec (ys : List Nat) (y : Nat) : (encode ys).testBit y = true ↔ y ∈ ys := by
  induction ys with
  | nil => simp [encode]
  | cons z zs ih =>
    simp only [encode, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true_iff,
      beq_iff_eq, decide_eq_true_eq, ih, List.mem_cons]
    simp only [Eq.comm (a := z) (b := y)]

def slots (width bits : Nat) : List Nat := (List.range width).filter (bits.testBit ·)
def size (width bits : Nat) : Nat := (slots width bits).length

theorem size_grows (width a b : Nat) : size width a ≤ size width (a ||| b) := by
  suffices ∀ xs : List Nat,
    (xs.filter (a.testBit ·)).length ≤ (xs.filter ((a ||| b).testBit ·)).length by
    exact this (List.range width)
  intro xs
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    cases ha : a.testBit y <;> cases hb : b.testBit y <;>
      simp [Nat.testBit_or, ha, hb] at * <;> omega

def phase (width p r : Nat) : Nat :=
  encode ((List.range width).filter (fun y => (r+y)%p==0))

/-- The order agrees with the integer residues 0, 1, ..., p-1. -/
def allowed (width p : Nat) : List Nat := (List.range p).map (phase width p)

theorem phase_mem (width first p : Nat) (hp : 0 < p) :
    phase width p (first%p) ∈ allowed width p :=
  List.mem_map.mpr ⟨first%p, List.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩

theorem phase_spec (width first p y : Nat) :
    (phase width p (first%p)).testBit y = true ↔ y < width ∧ p ∣ first+y := by
  rw [phase, encode_spec]
  simp only [List.mem_filter, List.mem_range, beq_iff_eq, Nat.mod_add_mod,
    Nat.dvd_iff_mod_eq_zero]

def occupied (width first : Nat) : List Nat → Nat → Nat
  | [], used => used
  | p::ps, used => occupied width first ps (used ||| phase width p (first%p))

theorem occupied_spec (width first y : Nat) (ps : List Nat) (used : Nat) :
    (occupied width first ps used).testBit y = true ↔
      used.testBit y = true ∨ ∃ p ∈ ps, y < width ∧ p ∣ first+y := by
  induction ps generalizing used with
  | nil => simp [occupied]
  | cons p ps ih =>
    rw [occupied, ih, Nat.testBit_or, Bool.or_eq_true_iff, phase_spec]
    simp only [List.mem_cons]
    constructor
    · rintro ((hy|hp)|⟨d,hd,hy⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨p,Or.inl rfl,hp⟩
      · exact Or.inr ⟨d,Or.inr hd,hy⟩
    · rintro (hy|⟨d,(rfl|hd),h⟩)
      · exact Or.inl (Or.inl hy)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨d,hd,h⟩

theorem neighbor_spec (width first y : Nat) (ps : List Nat) :
    y ∈ slots width (occupied width first ps 0) ↔
      y < width ∧ ∃ p ∈ ps, p ∣ first+y := by
  simp only [slots,List.mem_filter,List.mem_range,occupied_spec,Nat.zero_testBit,
    Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨hy, d, hd, _, hit⟩
    exact ⟨hy, d, hd, hit⟩
  · rintro ⟨hy, d, hd, hit⟩
    exact ⟨hy, d, hd, hy, hit⟩

theorem slots_nodup (width bits : Nat) : (slots width bits).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_range (n := width))

/-- A sublist of rows in an actual translated interval is a branch of the abstract check. -/
theorem sublist_selection (width first : Nat) {ds ps : List Nat} (sub : ds.Sublist ps)
    (positive : ∀ p ∈ ps, 0 < p) (used : Nat) :
    Selection (· ||| ·) (ps.map (allowed width)) ds.length used
      (occupied width first ds used) := by
  induction sub generalizing used with
  | slnil => exact .nil _
  | cons p ps ih =>
    exact .skip _ (ih (fun d hd => positive d (List.mem_cons_of_mem _ hd)) used)
  | cons_cons p ps ih =>
    exact .take _ (phase_mem _ _ _ (positive p (List.mem_cons_self ..)))
      (ih (fun d hd => positive d (List.mem_cons_of_mem _ hd)) _)

theorem actual_selection (width first : Nat) (ps : List Nat) (keep : Nat → Bool)
    (positive : ∀ p ∈ ps, 0 < p) (used : Nat) :
    Selection (· ||| ·) (ps.map (allowed width)) (ps.filter keep).length used
      (occupied width first (ps.filter keep) used) :=
  sublist_selection width first List.filter_sublist positive used

theorem uniform_hall_sublist (width : Nat) {ds ps : List Nat} (sub : ds.Sublist ps)
    (positive : ∀ p ∈ ps, 0 < p)
    (verified : ∀ k, k ≤ ps.length →
      passes (· ||| ·) (size width) k (ps.map (allowed width)) k 0 = true)
    (first : Nat) :
    ds.length ≤ (slots width (occupied width first ds 0)).length :=
  passes_sound _ _ (size_grows width) _ _ _ _ _
    (verified _ sub.length_le) (sublist_selection width first sub positive 0)

/-- A true certificate for each cardinality bounds the distinct actual neighbors
of every selected prime family in each interval of the given width. -/
theorem uniform_hall (width : Nat) (ps : List Nat) (positive : ∀ p ∈ ps, 0 < p)
    (verified : ∀ k, k ≤ ps.length →
      passes (· ||| ·) (size width) k (ps.map (allowed width)) k 0 = true)
    (first : Nat) (keep : Nat → Bool) :
    (ps.filter keep).length ≤ (slots width (occupied width first (ps.filter keep) 0)).length :=
  passes_sound _ _ (size_grows width) _ _ _ _ _
    (verified _ (List.length_filter_le _ _)) (actual_selection _ _ ps keep positive 0)

#print axioms uniform_hall
#print axioms slots_nodup
#print axioms neighbor_spec

end PrimeWidth.BitSlots
