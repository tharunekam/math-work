import PronicHalfSums

namespace WilsonCRT
namespace OrderedResidues

/-- A sorted half-sum list is split into interval boxes. Bounds are stored
explicitly so each empty interval query uses constant-time integer comparisons. -/
inductive Tree where
  | empty
  | leaf (y : ℕ)
  | fork (lower upper : ℕ) (left right : Tree)
deriving Inhabited

def Tree.lower : Tree → ℕ
  | .empty => 0
  | .leaf y => y
  | .fork a _ _ _ => a

def Tree.upper : Tree → ℕ
  | .empty => 0
  | .leaf y => y
  | .fork _ b _ _ => b

def Tree.Has : Tree → ℕ → Prop
  | .empty,_ => False
  | .leaf z,y => z=y
  | .fork _ _ l r,y => l.Has y ∨ r.Has y

def Tree.Valid : Tree → Prop
  | .empty | .leaf _ => True
  | .fork lo hi l r => l.Valid ∧ r.Valid ∧ lo ≤ l.lower ∧ lo ≤ r.lower ∧
      l.upper ≤ hi ∧ r.upper ≤ hi

def Tree.join (l r : Tree) : Tree :=
  .fork (min l.lower r.lower) (max l.upper r.upper) l r

theorem Tree.join_valid {l r : Tree} (hl : l.Valid) (hr : r.Valid) : (l.join r).Valid :=
  ⟨hl,hr,min_le_left _ _,min_le_right _ _,le_max_left _ _,le_max_right _ _⟩

theorem Tree.contains_bounds (t : Tree) {y : ℕ} (ok : t.Valid) (hy : t.Has y) :
    t.lower ≤ y ∧ y ≤ t.upper := by
  induction t with
  | empty => exact False.elim hy
  | leaf z => exact ⟨le_of_eq hy,le_of_eq hy.symm⟩
  | fork lo hi l r left right =>
    obtain ⟨vl,vr,loL,loR,hiL,hiR⟩ := ok
    rcases hy with hl | hr
    · obtain ⟨a,b⟩ := left vl hl
      exact ⟨loL.trans a,b.trans hiL⟩
    · obtain ⟨a,b⟩ := right vr hr
      exact ⟨loR.trans a,b.trans hiR⟩

/-- Apply f only to sums lying inside the requested inclusive interval. -/
def Tree.intervalAll (x lo hi : ℕ) (f : ℕ → Bool) : Tree → Bool
  | .empty => true
  | .leaf y => if lo≤x+y ∧ x+y≤hi then f (x+y) else true
  | .fork a b l r =>
    if x+b<lo ∨ hi<x+a then true else intervalAll x lo hi f l && intervalAll x lo hi f r

theorem Tree.intervalAll_sound (t : Tree) {x y lo hi : ℕ} {f : ℕ → Bool}
    (ok : t.Valid) (member : t.Has y) (lower : lo≤x+y) (upper : x+y≤hi)
    (checked : Tree.intervalAll x lo hi f t = true) : f (x+y)=true := by
  induction t with
  | empty => exact False.elim member
  | leaf z =>
    change z=y at member
    subst z
    simpa only [intervalAll,if_pos (And.intro lower upper)] using checked
  | fork a b l r left right =>
    have bounds := Tree.contains_bounds (.fork a b l r) ok member
    change a≤y ∧ y≤b at bounds
    have meets : ¬(x+b<lo ∨ hi<x+a) := by omega
    change (if x+b<lo ∨ hi<x+a then true else intervalAll x lo hi f l && intervalAll x lo hi f r)=true at checked
    rw [if_neg meets,Bool.and_eq_true] at checked
    rcases member with hl | hr
    · exact left ok.1 hl checked.1
    · exact right ok.2.1 hr checked.2

/-- For halves in [0,D), the raw sum reaches a given modular window through
one of exactly two ordinary intervals. -/
theorem implies_cyclic_check (t : Tree) {D x y m lo hi : ℕ} {f : ℕ → Bool}
    (ok : t.Valid) (member : t.Has y) (hx : x<D) (hy : y<D)
    (repr : m=(x+y)%D) (lower : lo≤m) (upper : m≤hi)
    (first : Tree.intervalAll x lo hi f t = true)
    (second : Tree.intervalAll x (D+lo) (D+hi) (fun v => f (v-D)) t = true) :
    f m = true := by
  by_cases h : x+y<D
  · rw [Nat.mod_eq_of_lt h] at repr
    subst m
    exact Tree.intervalAll_sound t ok member lower upper first
  · have reduce : x+y-D < D := by omega
    rw [Nat.mod_eq_sub_mod (by omega : D≤x+y),Nat.mod_eq_of_lt reduce] at repr
    subst m
    exact Tree.intervalAll_sound t ok member (by omega) (by omega) second

#print axioms Tree.intervalAll_sound
#print axioms implies_cyclic_check
end OrderedResidues
end WilsonCRT
#print "W9061635_GENERIC_AUDIT_9258e280596b00bef5d7fd83b18e6c27"
#print axioms _root_.WilsonCRT.OrderedResidues.Tree.intervalAll_sound
#print axioms _root_.WilsonCRT.OrderedResidues.implies_cyclic_check
