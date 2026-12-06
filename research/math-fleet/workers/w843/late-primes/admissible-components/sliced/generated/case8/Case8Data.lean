import Component

/-! Normalized finite upper bound and a globally admissible attaining tuple. -/

namespace Fleet687.Component.Case8
open Fleet687.Component
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def wheel : List Nat := [3,5,7,11,13]
def primes : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
def support : List Nat := ((List.range 15015).map (fun i => 838+i)).filter
  (fun n => wheel.all (fun p => n % p != 0))

def domain0 : List Nat := support
def domain1 : List Nat := domain0.filter (fun n => decide (n ≤ 8599))
def domain2 : List Nat := domain1.filter (fun n => decide (n ≤ 4624))
def domain3 : List Nat := domain2.filter (fun n => decide (n ≤ 2944))
def domain4 : List Nat := domain2.filter (fun n => decide (2944 < n))
def domain5 : List Nat := domain1.filter (fun n => decide (4624 < n))
def domain6 : List Nat := domain0.filter (fun n => decide (8599 < n))
def domain7 : List Nat := domain6.filter (fun n => decide (n ≤ 12227))
def domain8 : List Nat := domain7.filter (fun n => decide (n ≤ 10382))
def domain9 : List Nat := domain7.filter (fun n => decide (10382 < n))
def domain10 : List Nat := domain6.filter (fun n => decide (12227 < n))

end Fleet687.Component.Case8
