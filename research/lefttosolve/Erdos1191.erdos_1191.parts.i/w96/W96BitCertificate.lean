import FormalConjecturesUtil
import Init.Data.Nat.Bitwise.Lemmas

/-! A boolean certificate for a sorted list of natural Sidon marks. The bit at
position `last - a` in `front` represents an old mark `a`; the bit at `b - a`
in `used` represents a used positive gap. No large literal is evaluated here. -/

namespace W96BitCertificate

def scan : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _ => true
  | x :: xs, last, front, used =>
      if last < x then
        let fresh := front <<< (x - last)
        if (fresh &&& used) = 0 then
          scan xs x (fresh ||| 1) (used ||| fresh)
        else false
      else false

def check : List ℕ → Bool
  | [] => true
  | x :: xs => scan xs x 1 0

private def UniqueGaps (S : Set ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a < b → c < d → b - a = d - c → a = c ∧ b = d

private structure Valid (S : Set ℕ) (last front used : ℕ) : Prop where
  bounded : ∀ a ∈ S, a ≤ last
  marks : ∀ a ∈ S, front.testBit (last - a) = true
  gaps : ∀ a ∈ S, ∀ b ∈ S, a < b → used.testBit (b - a) = true
  unique : UniqueGaps S

private theorem singleton_valid (x : ℕ) : Valid ({x} : Set ℕ) x 1 0 := by
  constructor
  · intro a ha
    have e : a = x := ha
    omega
  · intro a ha
    have e : a = x := ha
    subst a
    simp
  · intro a ha b hb hab
    have ea : a = x := ha
    have eb : b = x := hb
    omega
  · intro a ha b hb c hc d hd hab hcd he
    have ea : a = x := ha
    have eb : b = x := hb
    omega

private theorem advance {S : Set ℕ} {last front used x : ℕ}
    (h : Valid S last front used) (inc : last < x)
    (clear : ((front <<< (x-last)) &&& used) = 0) :
    Valid (insert x S) x ((front <<< (x-last)) ||| 1)
      (used ||| (front <<< (x-last))) := by
  let fresh := front <<< (x-last)
  have generated (a : ℕ) (ha : a ∈ S) : fresh.testBit (x-a) = true := by
    have old := h.bounded a ha
    have hle : x-last ≤ x-a := by omega
    have he : x-a-(x-last) = last-a := by omega
    simp [fresh, Nat.testBit_shiftLeft, hle, he, h.marks a ha]
  have different (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S)
      (c : ℕ) (hc : c ∈ S) (hab : a < b) :
      x-c ≠ b-a := by
    intro eq
    have hnew := generated c hc
    rw [eq] at hnew
    have hold := h.gaps a ha b hb hab
    have hz : (fresh &&& used) = 0 := clear
    have bit := congrArg (fun m : ℕ => m.testBit (b-a)) hz
    change (fresh &&& used).testBit (b-a) = (0 : ℕ).testBit (b-a) at bit
    simpa [Nat.testBit_and, hnew, hold] using bit
  have old_lower (a b : ℕ) (ha : a ∈ insert x S) (hb : b ∈ insert x S)
      (hab : a < b) : a ∈ S := by
    rcases ha with rfl | ha
    · rcases hb with rfl | hb
      · omega
      · have bound := h.bounded b hb
        omega
    · exact ha
  constructor
  · intro a ha
    rcases ha with rfl | ha
    · omega
    · exact le_trans (h.bounded a ha) (Nat.le_of_lt inc)
  · intro a ha
    change (fresh ||| 1).testBit (x-a) = true
    rcases ha with rfl | ha
    · simp [Nat.testBit_or]
    · simp [Nat.testBit_or, generated a ha]
  · intro a ha b hb hab
    have haS := old_lower a b ha hb hab
    change (used ||| fresh).testBit (b-a) = true
    rcases hb with rfl | hb
    · simp [Nat.testBit_or, generated a haS]
    · simp [Nat.testBit_or, h.gaps a haS b hb hab]
  · intro a ha b hb c hc d hd hab hcd he
    have haS := old_lower a b ha hb hab
    have hcS := old_lower c d hc hd hcd
    rcases hb with rfl | hb <;> rcases hd with rfl | hd
    · constructor <;> omega
    · exact False.elim (different c hcS d hd a haS hcd he)
    · exact False.elim (different a haS b hb c hcS hab he.symm)
    · exact h.unique a haS b hb c hcS d hd hab hcd he

private theorem scan_sound (xs : List ℕ) :
    ∀ (S : Set ℕ) (last front used : ℕ), Valid S last front used →
    scan xs last front used = true → UniqueGaps {a | a ∈ S ∨ a ∈ xs} := by
  induction xs with
  | nil =>
    intro S last front used h _
    simpa using h.unique
  | cons x xs ih =>
    intro S last front used h passed
    by_cases inc : last < x
    · by_cases clear : ((front <<< (x-last)) &&& used) = 0
      · have tail : scan xs x ((front <<< (x-last)) ||| 1)
            (used ||| (front <<< (x-last))) = true := by
          simpa only [scan, if_pos inc, if_pos clear] using passed
        have hs : {a : ℕ | a ∈ S ∨ a ∈ x :: xs} =
            {a : ℕ | a ∈ insert x S ∨ a ∈ xs} := by
          ext a
          simp only [Set.mem_setOf_eq, Set.mem_insert_iff, List.mem_cons]
          tauto
        rw [hs]
        exact ih _ _ _ _ (advance h inc clear) tail
      · simp [scan, inc, clear] at passed
    · simp [scan, inc] at passed

private theorem sidon_of_gaps {S : Set ℕ} (h : UniqueGaps S) : IsSidon S := by
  intro a ha b hb c hc d hd he
  rcases lt_trichotomy a b with hab | hab | hba
  · have hdc : d < c := by omega
    obtain ⟨e₁,e₂⟩ := h a ha b hb d hd c hc hab hdc (by omega)
    omega
  · omega
  · have hcd : c < d := by omega
    obtain ⟨e₁,e₂⟩ := h b hb a ha c hc d hd hba hcd (by omega)
    omega

/-- A true bitmask certificate implies the canonical natural-number Sidon
predicate for the marks in the supplied list. -/
theorem isSidon_of_check (xs : List ℕ) (passed : check xs = true) :
    IsSidon {a : ℕ | a ∈ xs} := by
  apply sidon_of_gaps
  cases xs with
  | nil =>
    intro a ha
    simp at ha
  | cons x xs =>
    have h := scan_sound xs ({x} : Set ℕ) x 1 0 (singleton_valid x) passed
    simpa only [Set.mem_singleton_iff, List.mem_cons] using h

example : IsSidon {a : ℕ | a ∈ ([0,1,3,7] : List ℕ)} :=
  isSidon_of_check _ (by decide)

example : check [0,1,2] = false := by decide

end W96BitCertificate
