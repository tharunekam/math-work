import Init

namespace W40Mask

/-- Bit 2k represents the negative literal on k, bit 2k+1 the positive one.
A state stores literals already known to be false. -/
def Holds (v : Nat → Bool) (i : Nat) : Prop := v (i / 2) = (i % 2 == 1)
def Fits (v : Nat → Bool) (s : Nat) : Prop :=
  ∀ i, s.testBit i = true → ¬ Holds v i
def ClauseSat (v : Nat → Bool) (c : Nat) : Prop :=
  ∃ i, c.testBit i = true ∧ Holds v i
def FormulaSat (v : Nat → Bool) (cs : List Nat) : Prop :=
  ∀ c ∈ cs, ClauseSat v c

def opposite (i : Nat) := if i % 2 = 0 then i + 1 else i - 1

theorem incompatible {v : Nat → Bool} {i : Nat} (h : Holds v i) :
    ¬ Holds v (opposite i) := by
  unfold Holds at *
  by_cases hi : i % 2 = 0
  · have hd : (i + 1) / 2 = i / 2 := by omega
    have hm : (i + 1) % 2 = 1 := by omega
    simp [opposite, hi, hd, hm, h]
  · have hd : (i - 1) / 2 = i / 2 := by omega
    have hm : (i - 1) % 2 = 0 := by omega
    have hh : i % 2 = 1 := by omega
    simp [opposite, hd, hm, h, hh]

def block (s i : Nat) := s ||| 2 ^ i

theorem block_sound {v : Nat → Bool} {s i : Nat}
    (hs : Fits v s) (hi : ¬ Holds v i) : Fits v (block s i) := by
  intro k hk
  simp only [block, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at hk
  rcases hk with old | new
  · exact hs k old
  · have he : i = k := by simpa [eq_comm] using new
    simpa [← he] using hi

def assign (s k : Nat) (b : Bool) := block s (2 * k + if b then 0 else 1)

theorem assign_sound {v : Nat → Bool} {s k : Nat} {b : Bool}
    (hs : Fits v s) (hb : v k = b) : Fits v (assign s k b) := by
  apply block_sound hs
  have hd : (k * 2 + 1) / 2 = k := by omega
  cases b <;> simp [Holds, Nat.mul_comm 2 k, hb, hd]

def residual (c s : Nat) := c ^^^ (c &&& s)

theorem residual_sat {v : Nat → Bool} {c s : Nat} (hc : ClauseSat v c)
    (hs : Fits v s) : ClauseSat v (residual c s) := by
  obtain ⟨i, hi, hv⟩ := hc
  have hz : s.testBit i = false := by
    cases h : s.testBit i with
    | false => rfl
    | true => exact False.elim (hs i h hv)
  exact ⟨i, by simp [residual, hi, hz], hv⟩

def step (c s : Nat) : Option Nat :=
  let r := residual c s
  if r = 0 then none
  else if r = 2 ^ r.log2 then some (block s (opposite r.log2)) else some s

theorem step_sound {v : Nat → Bool} {c s : Nat} (hc : ClauseSat v c)
    (hs : Fits v s) : ∃ t, step c s = some t ∧ Fits v t := by
  obtain ⟨i, hi, hv⟩ := residual_sat hc hs
  have hn : residual c s ≠ 0 := by
    intro he
    simp [he] at hi
  by_cases he : residual c s = 2 ^ (residual c s).log2
  · have hbit : (2 ^ (residual c s).log2).testBit i = true := by
      exact congrArg (fun n : Nat => n.testBit i) he ▸ hi
    have hk : (residual c s).log2 = i := by
      simpa [Nat.testBit_two_pow, eq_comm] using hbit
    exact ⟨block s (opposite (residual c s).log2), by simp only [step, if_neg hn, if_pos he], by
      rw [hk]; exact block_sound hs (incompatible hv)⟩
  · exact ⟨s, by simp only [step, if_neg hn, if_neg he], hs⟩

def sweep : List Nat → Nat → Option Nat
  | [], s => some s
  | c :: cs, s => (step c s).bind (sweep cs)

theorem sweep_sound {v : Nat → Bool} {cs : List Nat} (hf : FormulaSat v cs)
    {s : Nat} (hs : Fits v s) : ∃ t, sweep cs s = some t ∧ Fits v t := by
  induction cs generalizing s with
  | nil => exact ⟨s, rfl, hs⟩
  | cons c cs ih =>
    obtain ⟨t, ht, ht'⟩ := step_sound (hf c (by simp)) hs
    obtain ⟨u, hu, hu'⟩ := ih (fun d hd => hf d (by simp [hd])) ht'
    exact ⟨u, by simp [sweep, ht, hu], hu'⟩

def close (cs : List Nat) : Nat → Nat → Option Nat
  | 0, s => some s
  | n+1, s => (sweep cs s).bind fun t => if t = s then some t else close cs n t

theorem close_sound {v : Nat → Bool} {cs : List Nat} (hf : FormulaSat v cs)
    (n s : Nat) (hs : Fits v s) : ∃ t, close cs n s = some t ∧ Fits v t := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, hs⟩
  | succ n ih =>
    obtain ⟨t, ht, hm⟩ := sweep_sound hf hs
    by_cases he : t = s
    · exact ⟨t, by simp [close, ht, he], hm⟩
    · obtain ⟨u, hu, hu'⟩ := ih t hm
      exact ⟨u, by simp [close, ht, he, hu], hu'⟩

theorem empty_fits (v : Nat → Bool) : Fits v 0 := by simp [Fits]

end W40Mask

#print axioms W40Mask.close_sound
