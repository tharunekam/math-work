import Init

namespace Erdos132.NonagonGram
abbrev Site := Fin 9
abbrev Gap := Fin 5
abbrev Basis := Fin 35
abbrev Linear := Gap → Int
abbrev Cubic := Basis → Int

/-- A level of zero is the diagonal. The five remaining levels are
the successive positive squared distances, in increasing order. -/
def level (code : Nat) (i j : Site) : Nat :=
  let offset := (j.val+9-i.val)%9
  let pin := if offset≤4 then i.val else j.val
  let t := min offset (9-offset)
  if t=0 then 0 else if t=4 then 5 else
    t + (if (code/4^pin)%4<t then 1 else 0)

def distance (code : Nat) (i j : Site) : Linear :=
  fun k => if k.val<level code i j then 1 else 0

def linearGram (code : Nat) (o i j : Site) : Linear :=
  fun k => distance code o i k + distance code o j k - distance code i j k

def monomial (i : Basis) : Gap × Gap × Gap :=
  match i.val with
  | 0 => (0,0,0)
  | 1 => (0,0,1)
  | 2 => (0,0,2)
  | 3 => (0,0,3)
  | 4 => (0,0,4)
  | 5 => (0,1,1)
  | 6 => (0,1,2)
  | 7 => (0,1,3)
  | 8 => (0,1,4)
  | 9 => (0,2,2)
  | 10 => (0,2,3)
  | 11 => (0,2,4)
  | 12 => (0,3,3)
  | 13 => (0,3,4)
  | 14 => (0,4,4)
  | 15 => (1,1,1)
  | 16 => (1,1,2)
  | 17 => (1,1,3)
  | 18 => (1,1,4)
  | 19 => (1,2,2)
  | 20 => (1,2,3)
  | 21 => (1,2,4)
  | 22 => (1,3,3)
  | 23 => (1,3,4)
  | 24 => (1,4,4)
  | 25 => (2,2,2)
  | 26 => (2,2,3)
  | 27 => (2,2,4)
  | 28 => (2,3,3)
  | 29 => (2,3,4)
  | 30 => (2,4,4)
  | 31 => (3,3,3)
  | 32 => (3,3,4)
  | 33 => (3,4,4)
  | _ => (4,4,4)

/-- Coefficients of the commutative product of three five-term linear forms,
in lexicographic order on the exponent multisets. -/
def product (x y z : Linear) (i : Basis) : Int :=
  match i.val with
  | 0 => x 0*y 0*z 0
  | 1 => x 0*y 0*z 1 + x 0*y 1*z 0 + x 1*y 0*z 0
  | 2 => x 0*y 0*z 2 + x 0*y 2*z 0 + x 2*y 0*z 0
  | 3 => x 0*y 0*z 3 + x 0*y 3*z 0 + x 3*y 0*z 0
  | 4 => x 0*y 0*z 4 + x 0*y 4*z 0 + x 4*y 0*z 0
  | 5 => x 0*y 1*z 1 + x 1*y 0*z 1 + x 1*y 1*z 0
  | 6 => x 0*y 1*z 2 + x 0*y 2*z 1 + x 1*y 0*z 2 + x 1*y 2*z 0 + x 2*y 0*z 1 + x 2*y 1*z 0
  | 7 => x 0*y 1*z 3 + x 0*y 3*z 1 + x 1*y 0*z 3 + x 1*y 3*z 0 + x 3*y 0*z 1 + x 3*y 1*z 0
  | 8 => x 0*y 1*z 4 + x 0*y 4*z 1 + x 1*y 0*z 4 + x 1*y 4*z 0 + x 4*y 0*z 1 + x 4*y 1*z 0
  | 9 => x 0*y 2*z 2 + x 2*y 0*z 2 + x 2*y 2*z 0
  | 10 => x 0*y 2*z 3 + x 0*y 3*z 2 + x 2*y 0*z 3 + x 2*y 3*z 0 + x 3*y 0*z 2 + x 3*y 2*z 0
  | 11 => x 0*y 2*z 4 + x 0*y 4*z 2 + x 2*y 0*z 4 + x 2*y 4*z 0 + x 4*y 0*z 2 + x 4*y 2*z 0
  | 12 => x 0*y 3*z 3 + x 3*y 0*z 3 + x 3*y 3*z 0
  | 13 => x 0*y 3*z 4 + x 0*y 4*z 3 + x 3*y 0*z 4 + x 3*y 4*z 0 + x 4*y 0*z 3 + x 4*y 3*z 0
  | 14 => x 0*y 4*z 4 + x 4*y 0*z 4 + x 4*y 4*z 0
  | 15 => x 1*y 1*z 1
  | 16 => x 1*y 1*z 2 + x 1*y 2*z 1 + x 2*y 1*z 1
  | 17 => x 1*y 1*z 3 + x 1*y 3*z 1 + x 3*y 1*z 1
  | 18 => x 1*y 1*z 4 + x 1*y 4*z 1 + x 4*y 1*z 1
  | 19 => x 1*y 2*z 2 + x 2*y 1*z 2 + x 2*y 2*z 1
  | 20 => x 1*y 2*z 3 + x 1*y 3*z 2 + x 2*y 1*z 3 + x 2*y 3*z 1 + x 3*y 1*z 2 + x 3*y 2*z 1
  | 21 => x 1*y 2*z 4 + x 1*y 4*z 2 + x 2*y 1*z 4 + x 2*y 4*z 1 + x 4*y 1*z 2 + x 4*y 2*z 1
  | 22 => x 1*y 3*z 3 + x 3*y 1*z 3 + x 3*y 3*z 1
  | 23 => x 1*y 3*z 4 + x 1*y 4*z 3 + x 3*y 1*z 4 + x 3*y 4*z 1 + x 4*y 1*z 3 + x 4*y 3*z 1
  | 24 => x 1*y 4*z 4 + x 4*y 1*z 4 + x 4*y 4*z 1
  | 25 => x 2*y 2*z 2
  | 26 => x 2*y 2*z 3 + x 2*y 3*z 2 + x 3*y 2*z 2
  | 27 => x 2*y 2*z 4 + x 2*y 4*z 2 + x 4*y 2*z 2
  | 28 => x 2*y 3*z 3 + x 3*y 2*z 3 + x 3*y 3*z 2
  | 29 => x 2*y 3*z 4 + x 2*y 4*z 3 + x 3*y 2*z 4 + x 3*y 4*z 2 + x 4*y 2*z 3 + x 4*y 3*z 2
  | 30 => x 2*y 4*z 4 + x 4*y 2*z 4 + x 4*y 4*z 2
  | 31 => x 3*y 3*z 3
  | 32 => x 3*y 3*z 4 + x 3*y 4*z 3 + x 4*y 3*z 3
  | 33 => x 3*y 4*z 4 + x 4*y 3*z 4 + x 4*y 4*z 3
  | _ => x 4*y 4*z 4

structure Minor where
  origin : Site
  u : Site
  v : Site
  w : Site
  x : Site
  y : Site
  z : Site

abbrev Term := Minor × Int

def determinant (c : Nat) (s : Minor) : Cubic :=
  let g := linearGram c s.origin
  fun j =>
    product (g s.u s.x) (g s.v s.y) (g s.w s.z) j +
    product (g s.u s.y) (g s.v s.z) (g s.w s.x) j +
    product (g s.u s.z) (g s.v s.x) (g s.w s.y) j -
    product (g s.u s.x) (g s.v s.z) (g s.w s.y) j -
    product (g s.u s.y) (g s.v s.x) (g s.w s.z) j -
    product (g s.u s.z) (g s.v s.y) (g s.w s.x) j

def combination (c : Nat) : List Term → Cubic
  | [] => fun _ => 0
  | (s,w)::rest => fun j => w*determinant c s j+combination c rest j

def accepted (item : Nat × List Term) : Bool :=
  let q := combination item.1 item.2
  ((List.finRange 35).all fun j => decide (0≤q j)) &&
  ((List.finRange 35).any fun j => decide (0<q j))

end Erdos132.NonagonGram
