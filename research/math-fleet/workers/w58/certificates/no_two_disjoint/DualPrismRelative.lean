import DualPrismMask

/-! Relative encodings of the two horizontal layers. An omitted coordinate
part and the marked dual edge leave eleven variable face flags. -/

namespace MathFleet.W58.DualPrismRelative

open NoTwoIncidenceCNF DualPrismCertificate DualPrismGraph DualPrismMask

def marked (lower : Bool) : Fin 24 := if lower then 20 else 0

def omitted (lower choice : Bool) : Fin 4 :=
  if lower then (if choice then 1 else 0) else (if choice then 3 else 2)

def others (lower choice : Bool) : List Nat :=
  (List.range 24).filter fun k =>
    k != (marked lower).val && movesIn (omitted lower choice).val (dualPairs[k]!)

def position (lower choice : Bool) (j : Fin 11) : Fin 24 :=
  ⟨(others lower choice)[j.val]! % 24, Nat.mod_lt _ (by decide)⟩

def actions (lower choice : Bool) : List (Nat × Nat) :=
  List.ofFn fun j : Fin 11 => ((position lower choice j).val, j.val)

private def install (raw acc : Nat) (p : Nat × Nat) : Nat :=
  if raw.testBit p.2 then acc ||| (1 <<< p.1) else acc

private theorem read_fold (l : List (Nat × Nat)) (raw seed k : Nat) :
    (l.foldl (install raw) seed).testBit k = true ↔
      seed.testBit k = true ∨ ∃ p ∈ l, p.1 = k ∧ raw.testBit p.2 = true := by
  induction l generalizing seed with
  | nil => simp
  | cons p t ih =>
    rw [List.foldl_cons, ih]
    have hinstall :
        (install raw seed p).testBit k = true ↔
          seed.testBit k = true ∨ p.1 = k ∧ raw.testBit p.2 = true := by
      cases hp : raw.testBit p.2 with
      | false => simp [install, hp]
      | true => simp [install, hp, Nat.shiftLeft_eq, Nat.testBit_two_pow]
    rw [hinstall]
    constructor
    · rintro ((hs | ⟨hk, hr⟩) | ⟨q, hq, hk, hr⟩)
      · exact Or.inl hs
      · exact Or.inr ⟨p, List.mem_cons.mpr (Or.inl rfl), hk, hr⟩
      · exact Or.inr ⟨q, List.mem_cons.mpr (Or.inr hq), hk, hr⟩
    · rintro (hs | ⟨q, hq, hk, hr⟩)
      · exact Or.inl (Or.inl hs)
      · rcases List.mem_cons.mp hq with heq | ht
        · subst q
          exact Or.inl (Or.inr ⟨hk, hr⟩)
        · exact Or.inr ⟨q, ht, hk, hr⟩

/-- The action list agrees definitionally with the finite certificate's
low-bit-first scatter on all four choices of marked face and omitted part. -/
private theorem decode_by_actions (lower choice : Bool) (raw : Nat) :
    decode lower choice raw =
      (actions lower choice).foldl (install raw) (1 <<< (marked lower).val) := by
  cases lower <;> cases choice <;> rfl

theorem decode_bit (lower choice : Bool) (raw : Nat) (k : Fin 24) :
    (decode lower choice raw).testBit k.val = true ↔
      marked lower = k ∨ ∃ j : Fin 11, position lower choice j = k ∧ raw.testBit j.val = true := by
  rw [decode_by_actions, read_fold]
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨p, hp, hk, hr⟩)
    · exact Or.inl (Fin.ext h)
    · obtain ⟨j, hj⟩ := List.mem_ofFn.mp hp
      subst p
      exact Or.inr ⟨j, Fin.ext hk, hr⟩
  · rintro (h | ⟨j, h, hr⟩)
    · exact Or.inl (congrArg Fin.val h)
    · exact Or.inr ⟨((position lower choice j).val, j.val),
        List.mem_ofFn.mpr ⟨j, rfl⟩, congrArg Fin.val h, hr⟩

private theorem scatter_layout :
    (∀ (lower : Bool) (i : Fin 4), movesIn i.val (dual (marked lower)) = true →
      ∃ choice : Bool, omitted lower choice = i) ∧
    (∀ (lower choice : Bool) (k : Fin 24), movesIn (omitted lower choice).val (dual k) = true →
      marked lower = k ∨ ∃ j : Fin 11, position lower choice j = k) := by
  decide +kernel

theorem bits_bound (bs : List Bool) : bits bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    change 2 * bits bs + (if b then 1 else 0) < 2^(bs.length+1)
    rw [Nat.pow_succ]
    cases b <;> simp <;> omega

def rawWord (lower choice : Bool) (flags : Fin 24 → Bool) : Fin 2048 :=
  let data := List.ofFn fun j : Fin 11 => flags (position lower choice j)
  ⟨bits data, by
    have hlen : data.length = 11 := by simp [data]
    have hpow : (2 : ℕ)^11 = 2048 := by decide
    have hb := bits_bound data
    rw [hlen, hpow] at hb
    exact hb⟩

private theorem raw_bit (lower choice : Bool) (flags : Fin 24 → Bool) (j : Fin 11) :
    (rawWord lower choice flags).val.testBit j.val = flags (position lower choice j) := by
  unfold rawWord
  rw [bits_lookup, List.getElem?_ofFn, dif_pos j.isLt]
  rfl

/-- The raw word is constructed from the displayed eleven graph flags.
All other bits in the relative decoding are determined by its marked edge
or by the absent coordinate part. -/
theorem exists_relative (lower : Bool) (flags : Fin 24 → Bool)
    (hm : flags (marked lower) = true)
    (ha : ∃ i : Fin 4, ∀ k : Fin 24, flags k = true → movesIn i.val (dual k) = true) :
    ∃ (choice : Bool) (raw : Fin 2048), ∀ k : Fin 24,
      (decode lower choice raw.val).testBit k.val = flags k := by
  obtain ⟨i, hi⟩ := ha
  obtain ⟨choice, heq⟩ := scatter_layout.1 lower i (hi _ hm)
  refine ⟨choice, rawWord lower choice flags, ?_⟩
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [decode_bit]
  constructor
  · rintro (h | ⟨j, h, hr⟩)
    · exact h ▸ hm
    · rw [raw_bit] at hr
      exact h ▸ hr
  · intro hk
    have haxis := hi k hk
    rw [← heq] at haxis
    rcases scatter_layout.2 lower choice k haxis with h | ⟨j, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨j, h, by rw [raw_bit, h]; exact hk⟩

/-- The same common-moving-axis property as for the side facets,
now restricted to one of the two horizontal four-cubes. -/
def LayerCommon (H : SimpleGraph (Cube 5)) (upper : Bool) : Prop :=
  ∃ i : Fin 4, ∀ k : Fin 24, graphEmpty H (number (horizontal k upper)) = true →
    movesIn i.val (dual k) = true

private theorem marked_squares :
    horizontal (marked true) false = ⟨0, 1, 0⟩ ∧
    horizontal (marked false) true = ⟨2, 3, 16⟩ := by decide +kernel

theorem prescribed_layer_encodings (H : SimpleGraph (Cube 5))
    (hl : graphEmpty H (number ⟨0, 1, 0⟩) = true)
    (hu : graphEmpty H (number ⟨2, 3, 16⟩) = true)
    (cl : LayerCommon H false) (cu : LayerCommon H true) :
    ∃ (ol ou : Bool) (a b : Fin 2048),
      Represents H false (decode true ol a.val) ∧ Represents H true (decode false ou b.val) := by
  obtain ⟨ol, a, ha⟩ := exists_relative true
    (fun k => graphEmpty H (number (horizontal k false))) (by rwa [marked_squares.1]) cl
  obtain ⟨ou, b, hb⟩ := exists_relative false
    (fun k => graphEmpty H (number (horizontal k true))) (by rwa [marked_squares.2]) cu
  exact ⟨ol, ou, a, b, ha, hb⟩

#print axioms decode_bit
#print axioms exists_relative
#print axioms prescribed_layer_encodings

end MathFleet.W58.DualPrismRelative
