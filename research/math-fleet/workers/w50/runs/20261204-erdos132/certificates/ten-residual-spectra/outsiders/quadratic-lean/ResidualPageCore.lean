import Init.Data.List.Lemmas
import Init.Data.Array.Lemmas

namespace Erdos132.QuadraticPages

/-- A local edge table includes ten fixed old sites, its first outsider, and
every compatible later outsider. All edge colours are local equality IDs. -/
structure Page where
  extra : Nat
  oldCounts : List Nat
  /-- Edges from the j-th optional site to the eleven fixed sites. -/
  fixed : Array (List Nat)
  /-- Rectangular colour table on pairs of optional sites. -/
  edge : Array (Array Nat)
deriving Repr, Inhabited

def Page.atEdge (p : Page) (i j : Nat) : Nat := (p.edge.getD i #[]).getD j 0

/-- Additional edges issued by a selection in the order of insertion. -/
def newEdges (p : Page) : List Nat → List Nat
  | [] => []
  | x::xs => p.fixed.getD x [] ++ xs.map (p.atEdge x) ++ newEdges p xs

def Page.hues (p : Page) : Nat := p.oldCounts.length

def Page.frequencies (p : Page) (s : List Nat) : List Nat :=
  let delta := newEdges p s
  (List.range p.hues).map (fun h => p.oldCounts.getD h 0 + delta.count h)

/-- The boolean contains the exact statements subsequently recovered by
`local_bound`. Every nonempty colour class has its full unordered count. -/
def Page.accepts (p : Page) (bound maxSites : Nat) (loRare : Nat→Nat) (s : List Nat) : Bool :=
  let n:=11+s.length
  let freq:=p.frequencies s
  let used:=freq.filter (fun v=>decide (0<v))
  let rare:=used.filter (fun v=>decide (v≤n))
  decide (used.length≤bound → n≤maxSites ∧ loRare n≤rare.length)

def checkSublists (pred : List Nat → Bool) (taken : List Nat) : List Nat → Bool
  | [] => pred taken
  | a::l => checkSublists pred taken l && checkSublists pred (a::taken) l

theorem checked_sublist {pred : List Nat→Bool} {s todo : List Nat} (sub : s.Sublist todo) :
    ∀ taken,checkSublists pred taken todo=true → pred (s.reverse++taken)=true := by
  induction sub with
  | slnil =>
    intro taken ok
    simpa only [List.reverse_nil,List.nil_append,checkSublists] using ok
  | cons x _ ih =>
    intro taken ok
    exact ih taken (Bool.and_eq_true.mp ok).1
  | cons_cons x _ ih =>
    intro taken ok
    have next:=ih (x::taken) (Bool.and_eq_true.mp ok).2
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using next

def Page.checked (p : Page) (cap maxSites : Nat) (loRare : Nat→Nat) : Bool :=
  checkSublists (p.accepts cap maxSites loRare) [] (List.range p.extra)

theorem local_bound (p : Page) {cap maxSites : Nat} {loRare : Nat→Nat}
    (ok : p.checked cap maxSites loRare=true)
    {s : List Nat} (sub : s.Sublist (List.range p.extra))
    (budget : ((p.frequencies s.reverse).filter (fun v=>decide (0<v))).length≤cap) :
    11+s.length≤maxSites ∧ loRare (11+s.length)≤
      (((p.frequencies s.reverse).filter (fun v=>decide (0<v))).filter
        (fun v=>decide (v≤11+s.length))).length := by
  have result:=checked_sublist sub [] ok
  rw [List.append_nil] at result
  have measure:=of_decide_eq_true result
  simpa only [List.length_reverse] using measure budget

#print axioms checked_sublist
#print axioms local_bound
end Erdos132.QuadraticPages
