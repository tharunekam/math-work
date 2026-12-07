import Init

namespace Erdos132.ReflectedSparse

/-- A monomial is the product of the distinct primes chosen for its variables,
with repetition for powers. The coefficient is an unrestricted signed integer. -/
abbrev Term := Nat × Int
abbrev Poly := List Term

def insert (k : Nat) (c : Int) : Poly → Poly
  | [] => [(k,c)]
  | (l,d) :: rest =>
    if k=l then
      if c+d=0 then rest else (k,c+d)::rest
    else if k<l then (k,c)::(l,d)::rest
    else (l,d)::insert k c rest

def add : Poly → Poly → Poly
  | [], q => q
  | (k,c)::p, q => insert k c (add p q)

def neg (p : Poly) : Poly := p.map (fun t => (t.1,-t.2))
def sub (p q : Poly) : Poly := add p (neg q)

def shift (k : Nat) (c : Int) (q : Poly) : Poly :=
  q.map (fun t => (k*t.1,c*t.2))

def mul : Poly → Poly → Poly
  | [], _ => []
  | (k,c)::p, q => add (shift k c q) (mul p q)

def constant (c : Int) : Poly := [(1,c)]
def indeterminate (k : Nat) : Poly := [(k,1)]
def isZero (p : Poly) : Bool := p.all (fun t => t.2 == 0)

def determinant (m : Fin 3 → Fin 3 → Poly) : Poly :=
  add (sub (mul (m 0 0) (sub (mul (m 1 1) (m 2 2)) (mul (m 1 2) (m 2 1))))
           (mul (m 0 1) (sub (mul (m 1 0) (m 2 2)) (mul (m 1 2) (m 2 0)))))
      (mul (m 0 2) (sub (mul (m 1 0) (m 2 1)) (mul (m 1 1) (m 2 0))))

end Erdos132.ReflectedSparse
