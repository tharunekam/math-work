import Support53791Supplier

/-! A binary certificate for classifying the low support of an arbitrary
unknown actual support. All masks use a common indexing of ordinary primes. -/
namespace Erdos1052.Support53791

inductive Tree where
  | over (lo hi : Nat)
  | short (lo hi : Nat)
  | keep (lo hi : Nat)
  | split (lo hi index : Nat) (yes no : Tree)

def Tree.lo : Tree → Nat
  | .over l _ | .short l _ | .keep l _ | .split l _ _ _ _ => l

def Tree.hi : Tree → Nat
  | .over _ h | .short _ h | .keep _ h | .split _ h _ _ _ => h

structure Gates where
  over : Nat → Nat → Bool
  short : Nat → Nat → Bool

def Between (actual lo hi : Nat) : Prop := Sub lo actual ∧ Sub actual hi

structure GateSound (actual : Nat) (g : Gates) : Prop where
  over : ∀ l h, Between actual l h → g.over l h = true → False
  short : ∀ l h, Between actual l h → g.short l h = true → False

def subsetTest (a b : Nat) : Bool := (a &&& b) == a

theorem subsetTest_iff {a b : Nat} : subsetTest a b = true ↔ Sub a b := by
  simp [subsetTest, Sub]

def Tree.check (need ban down : Nat → Nat) (g : Gates) (low : Nat)
    (patterns : List Nat) : Tree → Bool
  | .over l h => g.over l h
  | .short l h => g.short l h
  | .keep l h => ((l &&& low) == (h &&& low)) && patterns.contains (l &&& low)
  | .split l h i yes no =>
    subsetTest yes.lo (l ||| need i) &&
    subsetTest h (yes.hi ||| ban i) &&
    subsetTest no.lo l &&
    subsetTest h (no.hi ||| down i) &&
    yes.check need ban down g low patterns &&
    no.check need ban down g low patterns

private theorem has_union {a b i : Nat} : Has (a ||| b) i ↔ Has a i ∨ Has b i := by
  simp [Has, Nat.testBit_or]

private theorem has_inter {a b i : Nat} : Has (a &&& b) i ↔ Has a i ∧ Has b i := by
  simp [Has, Nat.testBit_and]

private theorem sub_transitive {a b c : Nat} (h : Sub a b) (k : Sub b c) : Sub a c :=
  sub_iff.mpr fun _ hi => sub_apply k (sub_apply h hi)

private theorem sub_union_from {a b c : Nat} (h : Sub a c) (k : Sub b c) : Sub (a ||| b) c :=
  sub_iff.mpr fun _ hi => (has_union.mp hi).elim (sub_apply h) (sub_apply k)

private theorem after_exclusion {a h h' off : Nat} (ah : Sub a h)
    (split : Sub h (h' ||| off)) (absent : a &&& off = 0) : Sub a h' := by
  apply sub_iff.mpr
  intro i ai
  rcases has_union.mp (sub_apply split (sub_apply ah ai)) with keep | block
  · exact keep
  · have bad := has_inter.mpr ⟨ai, block⟩
    have z : Has 0 i := absent ▸ bad
    simp [Has] at z

private theorem fixed_low {a l h low : Nat} (bound : Between a l h)
    (eq : l &&& low = h &&& low) : a &&& low = l &&& low := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  change Has (a &&& low) i ↔ Has (l &&& low) i
  constructor
  · intro hi
    obtain ⟨ai, li⟩ := has_inter.mp hi
    exact eq ▸ (has_inter.mpr ⟨sub_apply bound.2 ai, li⟩)
  · intro hi
    obtain ⟨li, xi⟩ := has_inter.mp hi
    exact has_inter.mpr ⟨sub_apply bound.1 li, xi⟩

/-- The verifier preserves every actual support at a split. A kept leaf
computes its exact low mask; a discarded leaf contradicts one physical bound. -/
theorem Tree.classifies {actual initial blocked low : Nat} {need ban down : Nat → Nat}
    {g : Gates} {patterns : List Nat} (rules : RuleSound actual initial blocked need ban down)
    (gates : GateSound actual g) (tree : Tree) (bound : Between actual tree.lo tree.hi)
    (checked : tree.check need ban down g low patterns = true) : actual &&& low ∈ patterns := by
  induction tree with
  | over l h => exact False.elim (gates.over l h bound checked)
  | short l h => exact False.elim (gates.short l h bound checked)
  | keep l h =>
    simp only [Tree.check, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at checked
    rw [fixed_low bound checked.1]
    exact checked.2
  | split l h i yes no ihYes ihNo =>
    simp only [Tree.check, Bool.and_eq_true, subsetTest_iff] at checked
    obtain ⟨⟨⟨⟨⟨ylo, yhi⟩, nlo⟩, nhi⟩, yc⟩, nc⟩ := checked
    by_cases occurs : Has actual i
    · apply ihYes _ yc
      exact ⟨sub_transitive ylo (sub_union_from bound.1 (rules.yesNeed i occurs)),
        after_exclusion bound.2 yhi (rules.yesBan i occurs)⟩
    · apply ihNo _ nc
      exact ⟨sub_transitive nlo bound.1, after_exclusion bound.2 nhi (rules.noDown i occurs)⟩

theorem root_between {actual initial blocked catalogueMask : Nat} {need ban down : Nat → Nat}
    (rules : RuleSound actual initial blocked need ban down)
    (covered : Sub actual catalogueMask) (tree : Tree)
    (lo : Sub tree.lo initial) (hi : Sub catalogueMask (tree.hi ||| blocked)) :
    Between actual tree.lo tree.hi :=
  ⟨sub_transitive lo rules.initialOn, after_exclusion covered hi rules.initialOff⟩

end Erdos1052.Support53791
