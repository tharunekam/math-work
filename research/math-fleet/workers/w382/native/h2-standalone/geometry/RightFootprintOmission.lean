import PhysicalMaskedDecision

namespace Erdos142Interval90.RightFootprint
open FourTermInterval Erdos142Interval90.PhysicalDecision
open Erdos142Interval90.PhysicalMaskedDecision

/-- Every selected near site of the right half occurs in the allowed mask. -/
def Supports (s : Nat → Bool) (mask : Nat) : Prop :=
  ∀ j, j < 22 → s (45+j) = true → mask.testBit j = true

def Covers (target : Nat) (possible : Nat → Bool) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → target ≤ count s 45 45 →
    ∀ mask, Supports s mask → possible mask = true

def Excludes (target held mask : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → Known s held → Supports s mask → target ≤ count s 45 45 → False

private theorem count_pointwise {s t : Nat → Bool} (a b n : Nat)
    (included : ∀ i, i < n → s (a+i) = true → t (b+i) = true) :
    count s a n ≤ count t b n := by
  induction n generalizing a b with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail (i : Nat) (small : i < n) : s (a+1+i) = true → t (b+1+i) = true := by
      rw [show a+1+i = a+(i+1) by omega, show b+1+i = b+(i+1) by omega]
      exact included (i+1) (by omega)
    have comp := ih (a+1) (b+1) tail
    have first := included 0 (by omega)
    simp only [Nat.add_zero] at first
    cases x : s a <;> cases y : t b <;> simp_all [count] <;> omega

/-- Use a known interval capacity for the last 45-k positions. -/
def intervalPossible (target k capacity mask : Nat) : Bool :=
  decide (target ≤ count mask.testBit 0 k + capacity)

theorem interval_covers (target k capacity : Nat) (small : k ≤ 22)
    (tail : ∀ s : Nat → Bool, Free s 90 → count s (45+k) (45-k) ≤ capacity) :
    Covers target (intervalPossible target k capacity) := by
  intro s free high mask supported
  have room : k + (45-k) = 45 := by omega
  have split := count_append s 45 k (45-k)
  rw [room] at split
  have front := count_pointwise (s := s) (t := mask.testBit) 45 0 k
    (fun i hi present => by simpa only [Nat.zero_add] using supported i (by omega) present)
  have back := tail s free
  exact decide_eq_true (by omega)

theorem leaf {target held mask : Nat} {possible : Nat → Bool}
    (covers : Covers target possible) (rejected : possible mask = false) : Excludes target held mask := by
  intro s free _ supported population
  exact Bool.noConfusion ((covers s free population mask supported).symm.trans rejected)

theorem omit {s : Nat → Bool} {mask j : Nat} (supported : Supports s mask)
    (off : s (45+j) = false) : Supports s (mask ^^^ 2^j) := by
  intro i inside selected
  by_cases same : i = j
  · subst i
    exact False.elim (Bool.noConfusion (selected.symm.trans off))
  · have reversed : j ≠ i := Ne.symm same
    rw [Nat.testBit_xor, supported i inside selected, Nat.testBit_two_pow]
    simp_all

/-- A progression with two mandatory left points excludes joint selection of its two near points. -/
theorem two {target held mask a d u v : Nat}
    (positive : 0 < d) (within : a+3*d < 90)
    (front₀ : held.testBit a = true) (front₁ : held.testBit (a+d) = true)
    (at₂ : 45+u = a+2*d) (at₃ : 45+v = a+3*d)
    (omitU : Excludes target held (mask ^^^ 2^u)) (omitV : Excludes target held (mask ^^^ 2^v)) :
    Excludes target held mask := by
  intro s free known supported population
  cases hu : s (45+u) with
  | false => exact omitU s free known (omit supported hu) population
  | true =>
    cases hv : s (45+v) with
    | false => exact omitV s free known (omit supported hv) population
    | true =>
      exact free a d positive within (known _ front₀).2 (known _ front₁).2
        (at₂ ▸ hu) (at₃ ▸ hv)

/-- A progression with one mandatory left point excludes joint selection of its three near points. -/
theorem three {target held mask a d u v w : Nat}
    (positive : 0 < d) (within : a+3*d < 90) (front : held.testBit a = true)
    (at₁ : 45+u = a+d) (at₂ : 45+v = a+2*d) (at₃ : 45+w = a+3*d)
    (omitU : Excludes target held (mask ^^^ 2^u)) (omitV : Excludes target held (mask ^^^ 2^v))
    (omitW : Excludes target held (mask ^^^ 2^w)) : Excludes target held mask := by
  intro s free known supported population
  cases hu : s (45+u) with
  | false => exact omitU s free known (omit supported hu) population
  | true =>
    cases hv : s (45+v) with
    | false => exact omitV s free known (omit supported hv) population
    | true =>
      cases hw : s (45+w) with
      | false => exact omitW s free known (omit supported hw) population
      | true =>
        exact free a d positive within (known _ front).2 (at₁ ▸ hu) (at₂ ▸ hv) (at₃ ▸ hw)

inductive Certificate
  | leaf
  | pair (a d u v : Nat) (first second : Certificate)
  | triple (a d u v w : Nat) (first second third : Certificate)

def validPair (held a d u v : Nat) : Bool :=
  decide (0 < d ∧ a+3*d < 90 ∧ held.testBit a = true ∧ held.testBit (a+d) = true ∧
    45+u = a+2*d ∧ 45+v = a+3*d)

def validTriple (held a d u v w : Nat) : Bool :=
  decide (0 < d ∧ a+3*d < 90 ∧ held.testBit a = true ∧
    45+u = a+d ∧ 45+v = a+2*d ∧ 45+w = a+3*d)

def verify (possible : Nat → Bool) (held mask : Nat) : Certificate → Bool
  | .leaf => !(possible mask)
  | .pair a d u v x y => validPair held a d u v &&
      verify possible held (mask ^^^ 2^u) x && verify possible held (mask ^^^ 2^v) y
  | .triple a d u v w x y z => validTriple held a d u v w &&
      verify possible held (mask ^^^ 2^u) x && verify possible held (mask ^^^ 2^v) y &&
      verify possible held (mask ^^^ 2^w) z

theorem accepts {target : Nat} {possible : Nat → Bool} (covers : Covers target possible)
    (tree : Certificate) (held mask : Nat) (ok : verify possible held mask tree = true) :
    Excludes target held mask := by
  induction tree generalizing mask with
  | leaf =>
    cases h : possible mask with
    | false => exact leaf covers h
    | true => simp [verify,h] at ok
  | pair a d u v x y hx hy =>
    simp only [verify, Bool.and_eq_true, validPair, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨positive,within,front₀,front₁,at₂,at₃⟩,left⟩,right⟩ := ok
    exact two positive within front₀ front₁ at₂ at₃ (hx _ left) (hy _ right)
  | triple a d u v w x y z hx hy hz =>
    simp only [verify, Bool.and_eq_true, validTriple, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨positive,within,front,at₁,at₂,at₃⟩,left⟩,middle⟩,right⟩ := ok
    exact three positive within front at₁ at₂ at₃ (hx _ left) (hy _ middle) (hz _ right)

def initial (held : Nat) : Nat := (availableWord held 0 >>> 45) % 2^22

theorem initial_support {s : Nat → Bool} (free : Free s 90) {held : Nat}
    (known : Known s held) : Supports s (initial held) := by
  intro i inside selected
  have live : (availableWord held 0).testBit (45+i) = true :=
    available_on free known (by intro j h; simp at h) (by omega) selected
  have other : (availableWord held 0).testBit (i+45) = true := by
    simpa only [Nat.add_comm] using live
  simp only [initial, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp_all

theorem bound {s : Nat → Bool} {target held : Nat} (free : Free s 90) (known : Known s held)
    (proof : Excludes target held (initial held)) : count s 45 45 < target := by
  by_contra notLess
  exact proof s free known (initial_support free known) (by omega)

end Erdos142Interval90.RightFootprint
