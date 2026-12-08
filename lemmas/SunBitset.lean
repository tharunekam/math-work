import Init

/-! A bit vector for bounded additive representation tests. -/

namespace SunBitset

/-- The bitwise union of all translates of the supplied base mask. -/
def offsetMask (xs : List Nat) (base : Nat) : Nat :=
  xs.foldr (fun t acc => (base <<< t) ||| acc) 0

theorem offsetMask_spec (xs : List Nat) (base n : Nat) :
    (offsetMask xs base).testBit n = true ↔
      ∃ t ∈ xs, t ≤ n ∧ base.testBit (n-t) = true := by
  induction xs with
  | nil => simp [offsetMask, Nat.zero_testBit]
  | cons a xs ih =>
    change ((base <<< a) ||| offsetMask xs base).testBit n = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (ha | ⟨t, ht, h⟩)
      · exact ⟨a, List.mem_cons_self .., ha⟩
      · exact ⟨t, List.mem_cons_of_mem _ ht, h⟩
    · rintro ⟨t, ht, h⟩
      rcases List.mem_cons.mp ht with rfl | ht
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, h⟩

private theorem one_bit (i : Nat) : (1 : Nat).testBit i = true ↔ i=0 := by
  change ((2:Nat)^0).testBit i = true ↔ i=0
  rw [Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm

/-- Each element of the input is a square value. Indices encode pair sums. -/
def squarePairMask (squares : List Nat) : Nat :=
  offsetMask squares (offsetMask squares 1)

theorem squarePairMask_spec (squares : List Nat) (n : Nat) :
    (squarePairMask squares).testBit n = true ↔
      ∃ x ∈ squares, ∃ y ∈ squares, n = x+y := by
  unfold squarePairMask
  rw [offsetMask_spec]
  constructor
  · rintro ⟨x,hx,hxn,hb⟩
    obtain ⟨y,hy,hyn,last⟩ := (offsetMask_spec squares 1 (n-x)).mp hb
    have z := (one_bit _).mp last
    exact ⟨x,hx,y,hy,by omega⟩
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨x,hx,by omega,(offsetMask_spec squares 1 _).mpr ⟨y,hy,by omega,?_⟩⟩
    exact (one_bit _).mpr (by omega)

/-- One translate by an admissible offset and two unrestricted square values. -/
def representedMask (offsets squares : List Nat) : Nat :=
  offsetMask offsets (squarePairMask squares)

theorem representedMask_spec (offsets squares : List Nat) (n : Nat) :
    (representedMask offsets squares).testBit n = true ↔
      ∃ t ∈ offsets, ∃ x ∈ squares, ∃ y ∈ squares, n = t+x+y := by
  unfold representedMask
  rw [offsetMask_spec]
  constructor
  · rintro ⟨t,ht,htn,hb⟩
    obtain ⟨x,hx,y,hy,he⟩ := (squarePairMask_spec squares (n-t)).mp hb
    exact ⟨t,ht,x,hx,y,hy,by omega⟩
  · rintro ⟨t,ht,x,hx,y,hy,rfl⟩
    exact ⟨t,ht,by omega,(squarePairMask_spec squares _).mpr ⟨x,hx,y,hy,by omega⟩⟩

/-- A single equality of integers certifies every set bit in the interval
starting at `L` and ending just before `L+k`. -/
theorem covers_interval {mask L k : Nat} (allBits : (mask >>> L) % 2^k = 2^k-1)
    (n : Nat) (lo : L ≤ n) (hi : n < L+k) : mask.testBit n = true := by
  have lt : n-L < k := by omega
  have h := congrArg (fun x : Nat => x.testBit (n-L)) allBits
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true lt, Bool.true_and, Nat.add_sub_of_le lo] at h
  exact h

end SunBitset
