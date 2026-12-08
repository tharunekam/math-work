module
public import Init
@[expose] public section
namespace Erdos552.FinitePairScan

/-- Enumerate the low-to-high neighbor count after recovering the other
three class counts from the two column sums and the balance equation. -/
def rejectBeta (q a b A beta : Nat) : Bool :=
  let product := b*beta
  let gamma := product/a
  let alpha := A-(q+1+gamma)
  decide (product%a≠0 ∨ A<q+1+gamma ∨
    A+alpha+beta < alpha*alpha+beta*gamma+1)

/-- The larger positive weight determines the smaller one modulo itself. -/
def rejectWeight (q b : Nat) : Bool :=
  let h := q*q+q+1
  let a := b-h%b
  let m := h+a+b
  if a=b ∨ a+b≤q+4 ∨ m%4≠0 ∨ m%a≠0 ∨ m<b*(q+1) then true
  else (List.range (m/b-q)).all (rejectBeta q a b (m/a))

def rejectDegree (q : Nat) : Bool :=
  (List.range' (q/2+3) (q-q/2)).all (rejectWeight q)

/-- The index counts even quotient degrees. -/
def rejectBlock (start len : Nat) : Bool :=
  (List.range' start len).all (fun i => rejectDegree (2*i))
end Erdos552.FinitePairScan
