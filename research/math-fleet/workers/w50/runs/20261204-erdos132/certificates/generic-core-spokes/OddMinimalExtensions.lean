import Init

namespace Erdos132.OddMinimalExtensions

set_option maxHeartbeats 0
set_option maxRecDepth 100000

abbrev Point := Int × Int
abbrev Line := Int × Int × Int

def adjacent : Nat → Point
  | 0 => (0,0)
  | 1 => (2,0)
  | 2 => (1,5)
  | 3 => (7,13)
  | _ => (23,31)

def disjoint : Nat → Point
  | 0 => (0,0)
  | 1 => (5,0)
  | 2 => (23,31)
  | 3 => (26,35)
  | _ => (53,89)

def ds (p q : Point) : Int := (p.1-q.1)^2+(p.2-q.2)^2

def spectrum (core : Nat→Point) (count : Nat) : List Int :=
  ((List.range count).flatMap (fun i => (List.range i).map (fun j => ds (core i) (core j)))).eraseDups

def line (p q : Point) (difference : Int) : Line :=
  (2*(q.1-p.1),2*(q.2-p.2),ds q (0,0)-ds p (0,0)+difference)

def intersection (L M : Line) : Line :=
  (L.2.2*M.2.1-L.2.1*M.2.2,L.1*M.2.2-L.2.2*M.1,L.1*M.2.1-L.2.1*M.1)

def measure (X : Line) (p : Point) : Int :=
  (X.1-X.2.2*p.1)^2+(X.2.1-X.2.2*p.2)^2

def excluded (core : Nat→Point) (count : Nat) (L : List Int) (u v w : Int) : Bool :=
  let X := intersection (line (core 0) (core 1) (u-v)) (line (core 0) (core 2) (u-w))
  let t := X.2.2
  (t != 0) && ((measure X (core 0) != u*t^2) ||
    (List.range count).any (fun i => L.all (fun d => measure X (core i) != d*t^2)))

def complete (core : Nat→Point) (count palette : Nat) : Bool :=
  let L := spectrum core count
  (L.length == palette) && L.all (fun u => L.all (fun v => L.all (excluded core count L u v)))

theorem adjacent_three : complete adjacent 3 2=true := by decide +kernel
theorem adjacent_four : complete adjacent 4 5=true := by decide +kernel
theorem adjacent_five : complete adjacent 5 9=true := by decide +kernel
theorem disjoint_four : complete disjoint 4 5=true := by decide +kernel
theorem disjoint_five : complete disjoint 5 9=true := by decide +kernel

end Erdos132.OddMinimalExtensions

#print axioms Erdos132.OddMinimalExtensions.adjacent_three
#print axioms Erdos132.OddMinimalExtensions.adjacent_four
#print axioms Erdos132.OddMinimalExtensions.adjacent_five
#print axioms Erdos132.OddMinimalExtensions.disjoint_four
#print axioms Erdos132.OddMinimalExtensions.disjoint_five
