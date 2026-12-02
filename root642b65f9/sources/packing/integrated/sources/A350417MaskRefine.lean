module
public import A350417Vertical
public import A350417PackedEngine
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace A350417.Event

def sideMask (S : Finset Nat) : Nat := (S.sort.map (fun i => 2^i)).sum

theorem sideMask_bit (S : Finset Nat) (s : Nat) : (sideMask S).testBit s = true ↔ s∈S := by
  rw [← Nat.mem_bitIndices, sideMask, Nat.bitIndices_sum_map_two_pow S.sortedLT_sort]
  exact Finset.mem_sort (· ≤ ·)

theorem sideMask_inj {S V : Finset Nat} (h : sideMask S=sideMask V) : S=V := by
  ext s
  rw [← sideMask_bit, ← sideMask_bit, h]

def encodeBatch (b : Batch) : Numeric.Key := (b.time,sideMask b.sides)

theorem encodeBatch_injective : Function.Injective encodeBatch := by
  rintro ⟨t,S⟩ ⟨u,V⟩ h
  change (t,sideMask S)=(u,sideMask V) at h
  obtain ⟨rfl,hm⟩ := Prod.mk.inj h
  rw [sideMask_inj hm]

def coversMask (A : Finset Nat) (m : Nat) : Prop :=
  ∀ s∈A, m.testBit s=true

theorem eligible_mask {A S : Finset Nat} {m : Nat} (sub : S⊆A) (h : coversMask A m) :
    sideMask S &&& m=sideMask S := by
  apply Nat.eq_of_testBit_eq
  intro s
  rw [Nat.testBit_and]
  by_cases mem : s∈S
  · simp [(sideMask_bit S s).mpr mem,h s (sub mem)]
  · have no : (sideMask S).testBit s=false := by
      cases hbit : (sideMask S).testBit s with
      | false => rfl
      | true => exact False.elim (mem ((sideMask_bit S s).mp hbit))
    simp [no]

theorem erase_covered {A S : Finset Nat} {m : Nat} (h : coversMask A m) :
    coversMask (A\S) (m ^^^ sideMask S) := by
  intro s hs
  obtain ⟨ha,hn⟩ := Finset.mem_sdiff.mp hs
  have no : (sideMask S).testBit s=false := by
    cases hbit : (sideMask S).testBit s with
    | false => rfl
    | true => exact False.elim (hn ((sideMask_bit S s).mp hbit))
  simp [Nat.testBit_xor,h s ha,no]

/-- Facts the arithmetic representation needs at a terminal or nonterminal
release. The calendar module supplies these from base-64 positional arithmetic. -/
structure CalendarSpec (n H : Nat) where
  pack : Nat → (Nat → Nat) → Nat
  sizeCode : Finset Nat → Nat
  ok : Nat → Nat → (Nat → Nat) → Prop
  terminal : ∀ {t F c S}, ok t F c → S.Nonempty → (∀ s∈S, 0<s ∧ s<n) →
    (∑ s ∈ S,s)=F → t<H → (∀ j,t<j→j<H→addRelease c t S j=0) →
    H ≤ t+Numeric.firstDigit (n+1) (pack t c+sizeCode S)
  step : ∀ {t F c S u}, ok t F c → S.Nonempty → (∀ s∈S,0<s ∧ s<n) →
    (∑ s ∈ S,s)=F → t<u → u<H → 0<addRelease c t S u →
    (∀ j,t<j→j<u→addRelease c t S j=0) →
    let z := pack t c+sizeCode S
    let d := Numeric.firstDigit (n+1) z
    let shifted := z/(64^d)
    t+d=u ∧ shifted%64=addRelease c t S u ∧
      shifted-shifted%64=pack u (addRelease c t S) ∧
      ok u (addRelease c t S u) (addRelease c t S)

def atlasCovers (n : Nat) (c : Finset Nat → Nat) (atlas : Nat → List (Nat × Nat)) : Prop :=
  ∀ F S, (∀ s∈S,0<s ∧ s<n) → (∑ s∈S,s)=F → (sideMask S,c S)∈atlas F

/-- The fast arithmetic checker accepts only a member of the permitted trace
list, provided the calendar and candidate atlas refine their semantic models. -/
theorem packedCheck_sound {n H : Nat} (spec : CalendarSpec n H)
    {atlas : Nat → List (Nat × Nat)} (complete : atlasCovers n spec.sizeCode atlas) :
    ∀ {fuel t F A c avail L tr}, (∀ s∈A,0<s ∧ s<n) → coversMask A avail →
    spec.ok t F c → Numeric.check atlas n H fuel t F avail (spec.pack t c) L=true →
    EventRun H t F A c tr → tr.map encodeBatch ∈ L := by
  intro fuel
  induction fuel with
  | zero => simp [Numeric.check]
  | succ fuel ih =>
    intro t F A c avail L tr hstock maskok calok checked run
    simp only [Numeric.check, List.all_eq_true] at checked
    cases run with
    | terminal ht nonempty sub sum current =>
      rename_i S
      have valid := fun s hs => hstock s (sub hs)
      have q := checked _ (complete _ _ valid sum)
      have endAt := spec.terminal calok nonempty valid sum ht current
      simp only [if_pos (eligible_mask sub maskok), Numeric.strict_eq, if_pos endAt] at q
      have empty : [] ∈ Numeric.tails (t,sideMask S) L := by simpa using q
      exact (Numeric.mem_tails _ _ _).mp empty
    | step ht nonempty sub sum hlo hhi pos early more =>
      rename_i S u rest
      have valid := fun s hs => hstock s (sub hs)
      have q := checked _ (complete _ _ valid sum)
      obtain ⟨same, released, future, invariant⟩ := spec.step calok nonempty valid sum hlo hhi pos early
      rw [released] at future
      simp only [if_pos (eligible_mask sub maskok), Numeric.strict_eq, same, if_neg (not_le.mpr hhi),
        released, future] at q
      have tail := ih (fun s hs => hstock s (Finset.mem_sdiff.mp hs).1)
        (erase_covered (S:=S) maskok) invariant q more
      exact (Numeric.mem_tails _ _ _).mp tail

#print axioms packedCheck_sound
end A350417.Event
