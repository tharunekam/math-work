import W51SparseForces
import W51SparseGapRules
import W51SparseContinuation

/-! Two and three white phases in a period of the singleton center
trace. A putative longer period contains a white endpoint at which
two copies of its preceding cycle fail to fix the eastern bit. The
finite, free-exterior strip certificates exclude each such rotation.
The masked Jen obstruction and the nine-tick reset follow Rule30PrizeKit. -/
namespace W51.SparsePeriodStripBounds
open W51.SevenHistory W51.StripTemplates W51.SparseWindows W51.SparseGapRules
open W51.SparseWhiteExtremal W51.SparseForces

private theorem two_long (b c : Nat) (large : 24≤b+c+2) : Known (cycle [b,c]) := by
  by_cases long : 9≤c
  · exact prepend_gap b [c] (from_run 9 c [] false long last_nine)
  have parts : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact from_run 8 b [0] true (by omega) two_0
  · exact from_run 8 b [1] false (by omega) two_1
  · exact from_run 8 b [2] true (by omega) two_2
  · exact from_run 8 b [3] false (by omega) two_3
  · exact from_run 15 b [4] true (by omega) two_4
  · exact from_run 8 b [5] false (by omega) two_5
  · exact from_run 16 b [6] true (by omega) two_6
  · exact from_run 4 b [7] false (by omega) two_7
  · exact from_run 14 b [8] false (by omega) two_8

private def Resolved (a b c : Nat) : Prop :=
  Known (cycle [a,b,c]) ∨ (a+b+c+3=48 ∧ Known (cycle [a,b,c]++cycle [a,b,c]))

private theorem end_0 (a b : Nat) (large : 48≤a+b+0+3) :
    Resolved a b 0 := by
  by_cases prior : 8≤b
  · exact Or.inl (prepend_gap a _ (from_run 8 b [0] true prior two_0))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 45 a [0,0] true (by omega) three_0_0)
  · exact Or.inl (from_run 44 a [1,0] false (by omega) three_1_0)
  · exact Or.inl (from_run 43 a [2,0] true (by omega) three_2_0)
  · exact Or.inl (from_run 42 a [3,0] false (by omega) three_3_0)
  · exact Or.inl (from_run 41 a [4,0] true (by omega) three_4_0)
  · exact Or.inl (from_run 40 a [5,0] false (by omega) three_5_0)
  · exact Or.inl (from_run 39 a [6,0] true (by omega) three_6_0)
  · exact Or.inl (from_run 38 a [7,0] true (by omega) three_7_0)

private theorem end_1 (a b : Nat) (large : 48≤a+b+1+3) :
    Resolved a b 1 := by
  by_cases prior : 8≤b
  · exact Or.inl (prepend_gap a _ (from_run 8 b [1] false prior two_1))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 44 a [0,1] false (by omega) three_0_1)
  · exact Or.inl (from_run 43 a [1,1] true (by omega) three_1_1)
  · exact Or.inl (from_run 42 a [2,1] false (by omega) three_2_1)
  · exact Or.inl (from_run 41 a [3,1] false (by omega) three_3_1)
  · exact Or.inl (from_run 40 a [4,1] false (by omega) three_4_1)
  · exact Or.inl (from_run 39 a [5,1] true (by omega) three_5_1)
  · exact Or.inl (from_run 38 a [6,1] false (by omega) three_6_1)
  · exact Or.inl (from_run 37 a [7,1] false (by omega) three_7_1)

private theorem end_2 (a b : Nat) (large : 48≤a+b+2+3) :
    Resolved a b 2 := by
  by_cases prior : 8≤b
  · exact Or.inl (prepend_gap a _ (from_run 8 b [2] true prior two_2))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 43 a [0,2] false (by omega) three_0_2)
  · exact Or.inl (from_run 42 a [1,2] false (by omega) three_1_2)
  · exact Or.inl (from_run 41 a [2,2] true (by omega) three_2_2)
  · exact Or.inl (from_run 40 a [3,2] false (by omega) three_3_2)
  · exact Or.inl (from_run 39 a [4,2] false (by omega) three_4_2)
  · exact Or.inl (from_run 38 a [5,2] false (by omega) three_5_2)
  · exact Or.inl (from_run 37 a [6,2] true (by omega) three_6_2)
  · exact Or.inl (from_run 36 a [7,2] true (by omega) three_7_2)

private theorem end_3 (a b : Nat) (large : 48≤a+b+3+3) :
    Resolved a b 3 := by
  by_cases prior : 8≤b
  · exact Or.inl (prepend_gap a _ (from_run 8 b [3] false prior two_3))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 42 a [0,3] false (by omega) three_0_3)
  · exact Or.inl (from_run 41 a [1,3] true (by omega) three_1_3)
  · exact Or.inl (from_run 40 a [2,3] false (by omega) three_2_3)
  · exact Or.inl (from_run 39 a [3,3] false (by omega) three_3_3)
  · exact Or.inl (from_run 38 a [4,3] false (by omega) three_4_3)
  · exact Or.inl (from_run 37 a [5,3] false (by omega) three_5_3)
  · exact Or.inl (from_run 36 a [6,3] false (by omega) three_6_3)
  · exact Or.inl (from_run 35 a [7,3] false (by omega) three_7_3)

private theorem end_4 (a b : Nat) (large : 48≤a+b+4+3) :
    Resolved a b 4 := by
  by_cases prior : 15≤b
  · exact Or.inl (prepend_gap a _ (from_run 15 b [4] true prior two_4))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 41 a [0,4] false (by omega) three_0_4)
  · exact Or.inl (from_run 40 a [1,4] false (by omega) three_1_4)
  · exact Or.inl (from_run 39 a [2,4] true (by omega) three_2_4)
  · exact Or.inl (from_run 38 a [3,4] false (by omega) three_3_4)
  · exact Or.inl (from_run 37 a [4,4] false (by omega) three_4_4)
  · exact Or.inl (from_run 36 a [5,4] false (by omega) three_5_4)
  · exact Or.inl (from_run 35 a [6,4] true (by omega) three_6_4)
  · exact Or.inl (from_run 34 a [7,4] false (by omega) three_7_4)
  · exact Or.inl (from_run 33 a [8,4] true (by omega) three_8_4)
  · exact Or.inl (from_run 32 a [9,4] false (by omega) three_9_4)
  · exact Or.inl (from_run 31 a [10,4] true (by omega) three_10_4)
  · exact Or.inl (from_run 30 a [11,4] true (by omega) three_11_4)
  · exact Or.inl (from_run 29 a [12,4] true (by omega) three_12_4)
  · exact Or.inl (from_run 28 a [13,4] true (by omega) three_13_4)
  · exact Or.inl (from_run 27 a [14,4] true (by omega) three_14_4)

private theorem end_5 (a b : Nat) (large : 48≤a+b+5+3) :
    Resolved a b 5 := by
  by_cases prior : 8≤b
  · exact Or.inl (prepend_gap a _ (from_run 8 b [5] false prior two_5))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 40 a [0,5] false (by omega) three_0_5)
  · exact Or.inl (from_run 39 a [1,5] true (by omega) three_1_5)
  · exact Or.inl (from_run 38 a [2,5] false (by omega) three_2_5)
  · exact Or.inl (from_run 37 a [3,5] false (by omega) three_3_5)
  · exact Or.inl (from_run 36 a [4,5] false (by omega) three_4_5)
  · exact Or.inl (from_run 35 a [5,5] false (by omega) three_5_5)
  · exact Or.inl (from_run 34 a [6,5] false (by omega) three_6_5)
  · exact Or.inl (from_run 33 a [7,5] false (by omega) three_7_5)

private theorem end_6 (a b : Nat) (large : 48≤a+b+6+3) :
    Resolved a b 6 := by
  by_cases prior : 16≤b
  · exact Or.inl (prepend_gap a _ (from_run 16 b [6] true prior two_6))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 39 a [0,6] false (by omega) three_0_6)
  · exact Or.inl (from_run 38 a [1,6] false (by omega) three_1_6)
  · exact Or.inl (from_run 37 a [2,6] true (by omega) three_2_6)
  · exact Or.inl (from_run 36 a [3,6] false (by omega) three_3_6)
  · exact Or.inl (from_run 35 a [4,6] false (by omega) three_4_6)
  · exact Or.inl (from_run 34 a [5,6] false (by omega) three_5_6)
  · exact Or.inl (from_run 33 a [6,6] false (by omega) three_6_6)
  · exact Or.inl (from_run 32 a [7,6] false (by omega) three_7_6)
  · exact Or.inl (from_run 31 a [8,6] true (by omega) three_8_6)
  · exact Or.inl (from_run 30 a [9,6] false (by omega) three_9_6)
  · by_cases enough : 30≤a
    · exact Or.inl (from_run 30 a [10,6] false enough three_10_6)
    · have fixed : a=29 := by omega
      subst a
      exact Or.inr ⟨by decide,repeated_three 29 10 6 false twice_29_10_6⟩
  · exact Or.inl (from_run 28 a [11,6] true (by omega) three_11_6)
  · by_cases enough : 28≤a
    · exact Or.inl (from_run 28 a [12,6] true enough three_12_6)
    · have fixed : a=27 := by omega
      subst a
      exact Or.inr ⟨by decide,repeated_three 27 12 6 true twice_27_12_6⟩
  · exact Or.inl (from_run 26 a [13,6] true (by omega) three_13_6)
  · exact Or.inl (from_run 25 a [14,6] true (by omega) three_14_6)
  · exact Or.inl (from_run 24 a [15,6] true (by omega) three_15_6)

private theorem end_7 (a b : Nat) (large : 48≤a+b+7+3) :
    Resolved a b 7 := by
  by_cases prior : 4≤b
  · exact Or.inl (prepend_gap a _ (from_run 4 b [7] false prior two_7))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 := by omega
  rcases parts with rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 38 a [0,7] false (by omega) three_0_7)
  · exact Or.inl (from_run 37 a [1,7] true (by omega) three_1_7)
  · exact Or.inl (from_run 36 a [2,7] false (by omega) three_2_7)
  · exact Or.inl (from_run 35 a [3,7] false (by omega) three_3_7)

private theorem end_8 (a b : Nat) (large : 48≤a+b+8+3) :
    Resolved a b 8 := by
  by_cases prior : 14≤b
  · exact Or.inl (prepend_gap a _ (from_run 14 b [8] false prior two_8))
  have parts : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inl (from_run 37 a [0,8] false (by omega) three_0_8)
  · exact Or.inl (from_run 36 a [1,8] false (by omega) three_1_8)
  · exact Or.inl (from_run 35 a [2,8] true (by omega) three_2_8)
  · exact Or.inl (from_run 34 a [3,8] false (by omega) three_3_8)
  · exact Or.inl (from_run 33 a [4,8] false (by omega) three_4_8)
  · exact Or.inl (from_run 32 a [5,8] false (by omega) three_5_8)
  · exact Or.inl (from_run 31 a [6,8] false (by omega) three_6_8)
  · exact Or.inl (from_run 30 a [7,8] false (by omega) three_7_8)
  · by_cases enough : 30≤a
    · exact Or.inl (from_run 30 a [8,8] true enough three_8_8)
    · have fixed : a=29 := by omega
      subst a
      exact Or.inr ⟨by decide,repeated_three 29 8 8 true twice_29_8_8⟩
  · exact Or.inl (from_run 28 a [9,8] false (by omega) three_9_8)
  · by_cases enough : 28≤a
    · exact Or.inl (from_run 28 a [10,8] false enough three_10_8)
    · have fixed : a=27 := by omega
      subst a
      exact Or.inr ⟨by decide,repeated_three 27 10 8 false twice_27_10_8⟩
  · exact Or.inl (from_run 26 a [11,8] false (by omega) three_11_8)
  · exact Or.inl (from_run 25 a [12,8] false (by omega) three_12_8)
  · exact Or.inl (from_run 24 a [13,8] false (by omega) three_13_8)

private theorem three_long (a b c : Nat) (large : 48≤a+b+c+3) :
    Resolved a b c := by
  by_cases long : 9≤c
  · exact Or.inl (prepend_gap a _ (prepend_gap b _ (from_run 9 c [] false long last_nine)))
  have parts : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
  rcases parts with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact end_0 a b large
  · exact end_1 a b large
  · exact end_2 a b large
  · exact end_3 a b large
  · exact end_4 a b large
  · exact end_5 a b large
  · exact end_6 a b large
  · exact end_7 a b large
  · exact end_8 a b large

theorem period_le_twenty_three (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) (two : count (fun t => s t 0) T P=2) :
    P≤23 := by
  obtain ⟨rs,n,length,miss⟩ := uncovered_cycle s start update T P positive clock
  obtain ⟨b,c,rfl⟩ := two_gaps rs (n.trans two)
  have size : P=b+c+2 := by simp [cycle,word,more] at length; omega
  by_cases small : P≤23
  · exact small
  · exact False.elim (miss (twice _ (two_long b c (by omega))))

theorem period_le_forty_seven (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) (three : count (fun t => s t 0) T P=3) :
    P≤47 := by
  obtain ⟨rs,n,length,miss⟩ := uncovered_cycle s start update T P positive clock
  obtain ⟨a,b,c,rfl⟩ := three_gaps rs (n.trans three)
  have size : P=a+b+c+3 := by simp [cycle,word,more] at length; omega
  by_cases small : P≤47
  · exact small
  · rcases three_long a b c (by omega) with once | ⟨_,both⟩
    · exact False.elim (miss (twice _ once))
    · exact False.elim (miss both)

theorem window_two : W51.SparseContinuation.WindowBound 2 23 := by
  apply W51.SparseContinuation.of_one_pass
  intro rs size enough
  obtain ⟨a,b,rfl⟩ := two_gaps rs size
  apply two_long
  simp [cycle,word,more] at enough
  omega

theorem window_three : W51.SparseContinuation.WindowBound 3 48 := by
  apply W51.SparseContinuation.of_one_pass
  intro rs size enough
  obtain ⟨a,b,c,rfl⟩ := three_gaps rs size
  have large : 49≤a+b+c+3 := by
    simp [cycle,word,more] at enough
    omega
  rcases three_long a b c (by omega) with once | ⟨short,_⟩
  · exact once
  · omega

/-- Starting the recurrence at the one-pass three-white bound improves
all its subsequent numerical estimates without an unproved table premise. -/
theorem later_white_periods (r : Nat) (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : Evolves s) (T P : Nat) (positive : 0<P)
    (clock : ∀ t, T≤t → s (t+P) 0=s t 0) (quantity : count (fun t => s t 0) T P=3+r) :
    P≤W51.SparseContinuation.grow 48 r :=
  W51.SparseContinuation.period_bound (3+r) _ (W51.SparseContinuation.iterated 3 48 window_three r)
    s start update T P positive clock quantity

#print axioms window_two
#print axioms window_three
#print axioms later_white_periods

#print axioms period_le_twenty_three
#print axioms period_le_forty_seven
end W51.SparsePeriodStripBounds
