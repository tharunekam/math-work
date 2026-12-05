import Init

namespace Erdos132.ThirteenMatchings

/-- The two low bits in each of the four adjacent vertex pairs encode the first matching.
An edge is the bit mask consisting of its two endpoints, numbered 0 through 12. -/
def edges : List Nat := [5, 6, 9, 10, 17, 18, 20, 24, 33, 34, 36, 40, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 257, 258, 260, 264, 272, 288, 320, 384, 513, 514, 516, 520, 528, 544, 576, 640, 768, 1025, 1026, 1028, 1032, 1040, 1056, 1088, 1152, 1280, 1536, 2049, 2050, 2052, 2056, 2064, 2080, 2112, 2176, 2304, 2560, 3072, 4097, 4098, 4100, 4104, 4112, 4128, 4160, 4224, 4352, 4608, 5120, 6144]

/-- Deleting one of the two endpoints in each fixed edge gives these sixteen masks. -/
def transversals : List Nat := [85, 86, 89, 90, 101, 102, 105, 106, 149, 150, 153, 154, 165, 166, 169, 170]

def disjoint (a b : Nat) : Bool := a &&& b == 0

def countAfter (v a b c d : Nat) : Nat :=
  (if disjoint v a then 1 else 0) + (if disjoint v b then 1 else 0) +
  (if disjoint v c then 1 else 0) + (if disjoint v d then 1 else 0)

def usable (v a b c d : Nat) : Bool :=
  let n := countAfter v a b c d
  n == 1 || n == 2

def checkLast (a b c : Nat) : Bool := edges.all fun d =>
  !(c < d && disjoint a d && disjoint b d && disjoint c d) ||
  transversals.any (fun v => usable v a b c d)

def checkThird (a b : Nat) : Bool := edges.all fun c =>
  !(b < c && disjoint a c && disjoint b c) || checkLast a b c

def checkSecond (a : Nat) : Bool := edges.all fun b =>
  !(a < b && disjoint a b) || checkThird a b

/-- Recover a particular transversal from the Boolean test for the first edge. -/
theorem extract {a b c d : Nat} (tested : checkSecond a = true)
    (hb : b ∈ edges) (hc : c ∈ edges) (hd : d ∈ edges)
    (ab : a < b) (bc : b < c) (cd : c < d)
    (pab : disjoint a b = true) (pac : disjoint a c = true) (pad : disjoint a d = true)
    (pbc : disjoint b c = true) (pbd : disjoint b d = true) (pcd : disjoint c d = true) :
    ∃ v ∈ transversals, countAfter v a b c d = 1 ∨ countAfter v a b c d = 2 := by
  have third := List.all_eq_true.mp tested b hb
  have third' : checkThird a b = true := by simpa [ab,pab] using third
  have last := List.all_eq_true.mp third' c hc
  have last' : checkLast a b c = true := by simpa [bc,pac,pbc] using last
  have final := List.all_eq_true.mp last' d hd
  have result : transversals.any (fun v => usable v a b c d) = true := by
    simpa [cd,pad,pbd,pcd] using final
  obtain ⟨v,hv,ok⟩ := List.any_eq_true.mp result
  exact ⟨v,hv,by simpa [usable] using ok⟩

def partners (a : Nat) : List Nat := edges.filter fun b => a < b && disjoint a b

theorem combine (a : Nat) (h : (partners a).all (checkThird a) = true) : checkSecond a = true := by
  apply List.all_eq_true.mpr
  intro b hb
  by_cases ok : (decide (a < b) && disjoint a b) = true
  · have member : b ∈ partners a := List.mem_filter.mpr ⟨hb,ok⟩
    have yes := List.all_eq_true.mp h b member
    simp [ok,yes]
  · have no : (decide (a < b) && disjoint a b) = false := Bool.eq_false_iff.mpr ok
    simp [no]

theorem packCons {α : Type} {p : α → Bool} {x : α} {xs : List α}
    (hx : p x = true) (tail : xs.all p = true) : (x :: xs).all p = true := by
  simp [hx,tail]

end Erdos132.ThirteenMatchings
#print axioms Erdos132.ThirteenMatchings.extract
