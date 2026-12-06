import Component

/-! Normalized finite upper bound and a globally admissible attaining tuple. -/

namespace Fleet687.Component.Case5
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def wheel : List Nat := [3,5,7,11]
def primes : List Nat := [3,5,7,11,13,17,19,23]
def support : List Nat := ((List.range 1155).map (fun i => 323+i)).filter
  (fun n => wheel.all (fun p => n % p != 0))

def domain0 : List Nat := support
def domain1 : List Nat := domain0.filter (fun n => decide (n ≤ 832))
def domain2 : List Nat := domain0.filter (fun n => decide (832 < n))
def domain3 : List Nat := domain2.filter (fun n => n % 13 != 0)
def domain4 : List Nat := domain2.filter (fun n => n % 13 != 1)
def domain5 : List Nat := domain2.filter (fun n => n % 13 != 2)
def domain6 : List Nat := domain2.filter (fun n => n % 13 != 3)
def domain7 : List Nat := domain2.filter (fun n => n % 13 != 4)
def domain8 : List Nat := domain2.filter (fun n => n % 13 != 5)
def domain9 : List Nat := domain2.filter (fun n => n % 13 != 6)
def domain10 : List Nat := domain2.filter (fun n => n % 13 != 7)
def domain11 : List Nat := domain2.filter (fun n => n % 13 != 8)
def domain12 : List Nat := domain2.filter (fun n => n % 13 != 9)
def domain13 : List Nat := domain2.filter (fun n => n % 13 != 10)
def domain14 : List Nat := domain2.filter (fun n => n % 13 != 11)
def domain15 : List Nat := domain2.filter (fun n => n % 13 != 12)

end Fleet687.Component.Case5
