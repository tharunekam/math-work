import W51SparseWindows

/-! Prefix and last-gap operations used to turn finite eastern driver
certificates into restrictions on complete center periods. The nine
black ticks here use the two-cell reset of Rule30PrizeKit. -/
namespace W51.SparseGapRules
open W51.SevenHistory W51.StripTemplates W51.SparseWindows

theorem black_at (s : Nat → Int → Bool) (t n : Nat)
    (drive : follows s t (List.replicate n true)) (i : Nat) (inside : i<n) :
    s (t+i) 0=true := by
  induction n generalizing t i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => exact drive.1
    | succ i =>
      rw [show t+(i+1)=t+1+i by omega]
      exact ih (t+1) drive.2 i (by omega)

theorem last_nine : Forces (word 9 []) false := by
  intro s update a drive
  have dark : follows s a (List.replicate 9 true) := by
    simpa only [word,more,List.append_nil] using drive
  exact (W51.BlackWave.pair_nine s update a 0 (black_at s a 9 dark)).1

theorem from_run (a b : Nat) (rs : List Nat) (bit : Bool)
    (before : a≤b) (forced : Forces (word a rs) bit) : Known (cycle (b::rs)) :=
  ⟨bit,extend [false] (word b rs) bit (longer a b rs bit before forced)⟩

theorem prepend_gap (g : Nat) (rs : List Nat) (known : Known (cycle rs)) :
    Known (cycle (g::rs)) :=
  prefix_known (false::List.replicate g true) (cycle rs) known

theorem twice (rs : List Nat) (known : Known (cycle rs)) : Known (cycle rs++cycle rs) :=
  prefix_known _ _ known

private theorem more_append (u v : List Nat) : more (u++v)=more u++more v := by
  induction u with
  | nil => rfl
  | cons n u ih => simp only [List.cons_append,more,ih,List.append_assoc]

theorem repeated_three (a b c : Nat) (bit : Bool) (forced : Forces (word a [b,c,a,b,c]) bit) :
    Known (cycle [a,b,c]++cycle [a,b,c]) := by
  change Known (more [a,b,c]++more [a,b,c])
  rw [←more_append]
  exact ⟨bit,extend [false] (word a [b,c,a,b,c]) bit forced⟩

theorem twice_from_word (a : Nat) (rs : List Nat) (bit : Bool)
    (forced : Forces (word a (rs++a::rs)) bit) :
    Known (cycle (a::rs)++cycle (a::rs)) := by
  change Known (more (a::rs)++more (a::rs))
  rw [←more_append]
  exact ⟨bit,extend [false] (word a (rs++a::rs)) bit forced⟩

theorem two_gaps (xs : List Nat) (eq : xs.length=2) : ∃ a b, xs=[a,b] := by
  cases xs with
  | nil => simp at eq
  | cons a xs =>
    cases xs with
    | nil => simp at eq
    | cons b xs =>
      cases xs with
      | nil => exact ⟨a,b,rfl⟩
      | cons c xs => simp at eq

theorem three_gaps (xs : List Nat) (eq : xs.length=3) : ∃ a b c, xs=[a,b,c] := by
  cases xs with
  | nil => simp at eq
  | cons a xs =>
    cases xs with
    | nil => simp at eq
    | cons b xs =>
      cases xs with
      | nil => simp at eq
      | cons c xs =>
        cases xs with
        | nil => exact ⟨a,b,c,rfl⟩
        | cons d xs => simp at eq

#print axioms black_at
#print axioms last_nine
#print axioms from_run
#print axioms prepend_gap
#print axioms twice
#print axioms twice_from_word
#print axioms repeated_three
#print axioms two_gaps
#print axioms three_gaps
end W51.SparseGapRules
