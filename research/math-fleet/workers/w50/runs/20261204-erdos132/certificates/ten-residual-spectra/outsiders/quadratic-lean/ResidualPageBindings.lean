import ResidualPageCore

namespace Erdos132.QuadraticPages

/-- F_(p²) is packed as re+p*im with the chosen nonsquare nu. -/
structure RawChart where
  p : Nat
  nu : Nat
  a : Nat
  u : Nat
  b : Nat
  old : Array (Nat×Nat)
  extra : Array (Nat×Nat)
  later : Array (List Nat)
deriving Repr, Inhabited

def plus (p x y : Nat) : Nat := (x%p+y%p)%p + p*((x/p+y/p)%p)
def minus (p x y : Nat) : Nat := (x%p+p-y%p)%p + p*((x/p+p-y/p)%p)
def product (p nu x y : Nat) : Nat :=
  ((x%p)*(y%p)+nu*(x/p)*(y/p))%p + p*(((x%p)*(y/p)+(x/p)*(y%p))%p)
def scaled (p k x : Nat) : Nat := ((x%p)*k)%p + p*(((x/p)*k)%p)

def RawChart.squared (c : RawChart) (z w : Nat×Nat) : Nat :=
  let x:=minus c.p z.1 w.1
  let y:=minus c.p z.2 w.2
  let mul:=product c.p c.nu
  plus c.p (plus c.p (scaled c.p c.a (mul x x)) (scaled c.p (2*c.u) (mul x y)))
    (scaled c.p c.b (mul y y))

def RawChart.oldSite (c : RawChart) (i : Nat) : Nat×Nat := c.old.getD i (0,0)
def RawChart.newSite (c : RawChart) (i : Nat) : Nat×Nat := c.extra.getD i (0,0)
def RawChart.pair (c : RawChart) (i j : Nat) : Nat := c.squared (c.newSite i) (c.newSite j)
def RawChart.row (c : RawChart) (i : Nat) : List Nat := (List.range 10).map
  (fun k=>c.squared (c.oldSite k) (c.newSite i))
def RawChart.oldPairs (c : RawChart) : List Nat :=
  (List.range 10).flatMap (fun i=>(List.range 10).filterMap (fun j=>
    if i<j then some (c.squared (c.oldSite i) (c.oldSite j)) else none))

def RawChart.compatible (c : RawChart) (cap i j : Nat) : Bool :=
  decide ((c.oldPairs ++ c.row i ++ c.row j ++ [c.pair i j]).eraseDups.length≤cap)

def RawChart.diagram (c : RawChart) (i : Nat) : List Nat := c.later.getD i []

/-- Checks one first-site row, using cached old and spoke palettes. -/
def RawChart.coversRow (c : RawChart) (cap i : Nat) : Bool :=
  let old:=c.oldPairs.eraseDups
  let ri:=(c.row i).eraseDups
  let small:=(old++ri).eraseDups
  (List.range c.extra.size).all (fun j=>(decide (j≤i) || (c.diagram i).contains j) ||
    decide (cap<(small++(c.row j).eraseDups++[c.pair i j]).eraseDups.length))

/-- Use the numerical form with its cached palette exactly as it is
graded. Site labels may repeat across the two individual rows. -/
def RawChart.compactCompatible (c : RawChart) (cap i j : Nat) : Prop :=
  (((c.oldPairs.eraseDups++(c.row i).eraseDups).eraseDups++
    (c.row j).eraseDups++[c.pair i j]).eraseDups.length≤cap)

theorem forward (c : RawChart) {cap i j : Nat} (ok : c.coversRow cap i=true)
    (higher : i<j) (bound : j<c.extra.size) (allowed : c.compactCompatible cap i j) :
    j∈c.diagram i := by
  have row:=List.all_eq_true.mp ok j (List.mem_range.mpr bound)
  rcases Bool.or_eq_true.mp row with previous|bad
  · rcases Bool.or_eq_true.mp previous with early|member
    · exact False.elim ((Nat.not_le_of_lt higher) (of_decide_eq_true early))
    · exact List.contains_iff_mem.mp member
  · exact False.elim ((Nat.not_lt_of_ge allowed) (of_decide_eq_true bad))

structure MeasuredPage where
  page : Page
  palette : Array Nat
deriving Repr, Inhabited

def MeasuredPage.decode (q : MeasuredPage) (h : Nat) : Nat := q.palette.getD h 0

def MeasuredPage.boundTo (q : MeasuredPage) (c : RawChart) (anchor : Nat) : Bool :=
  let ns:=c.diagram anchor
  let base:=c.oldPairs++c.row anchor
  decide (q.palette.toList.Nodup ∧ q.page.extra=ns.length ∧
    q.page.oldCounts.length=q.palette.size ∧
    q.page.fixed.size=ns.length ∧ q.page.edge.size=ns.length) &&
  base.all (fun h=>(q.palette.toList).contains h) &&
  (List.range q.palette.size).all (fun h=>decide
    (q.page.oldCounts.getD h 0=base.count (q.decode h))) &&
  (List.range ns.length).all (fun i=>
    let j:=ns.getD i 0
    let fixed:=q.page.fixed.getD i []
    let edges:=q.page.edge.getD i #[]
    decide (anchor<j ∧ j<c.extra.size ∧ edges.size=ns.length) &&
    fixed.all (fun h=>decide (h<q.palette.size)) &&
    decide (fixed.map q.decode=c.row j++[c.pair anchor j]) &&
    (List.range ns.length).all (fun k=>
      let h:=edges.getD k 0
      decide (h<q.palette.size ∧ q.decode h=c.pair j (ns.getD k 0))))

def nineFloor (n : Nat) : Nat := if n≤13 then 5 else if n≤17 then 6 else 8

#print axioms forward
end Erdos132.QuadraticPages
