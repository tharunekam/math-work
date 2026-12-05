module
prelude
public import FibreCap

@[expose] public section
namespace FibonacciCover.OrderNineteen
open FibonacciCover.FibreCap

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def exponent1EvenCatalogue : List Nat :=
  List.replicate 211 5 ++ List.replicate 506 6 ++ List.replicate 2 7 ++ List.replicate 38 8 ++ List.replicate 1 9 ++ List.replicate 1 10 ++ List.replicate 1 15

theorem exponent1Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent1EvenCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    45 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 44 361 sub (by omega) (by decide)

def exponent1OddCatalogue : List Nat :=
  List.replicate 111 5 ++ List.replicate 282 6 ++ List.replicate 19 8 ++ List.replicate 1 9 ++ List.replicate 1 10 ++ List.replicate 2 12 ++ List.replicate 1 14 ++ List.replicate 1 15

theorem exponent1Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent1OddCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    48 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 47 361 sub (by omega) (by decide)

def exponent2EvenCatalogue : List Nat :=
  List.replicate 16 5 ++ List.replicate 30 6 ++ List.replicate 2 8

theorem exponent2Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent2EvenCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    70 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 69 361 sub (by omega) (by decide)

def exponent2OddCatalogue : List Nat :=
  List.replicate 4 5 ++ List.replicate 17 6 ++ List.replicate 2 8

theorem exponent2Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent2OddCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    79 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 78 361 sub (by omega) (by decide)

def exponent3EvenCatalogue : List Nat :=
  List.replicate 2 5 ++ List.replicate 2 6

theorem exponent3Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent3EvenCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    89 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 88 361 sub (by omega) (by decide)

def exponent3OddCatalogue : List Nat :=
  []

theorem exponent3Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent3OddCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    91 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 90 361 sub (by omega) (by decide)

def exponent4EvenCatalogue : List Nat :=
  []

theorem exponent4Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent4EvenCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    91 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 90 361 sub (by omega) (by decide)

def exponent4OddCatalogue : List Nat :=
  []

theorem exponent4Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist exponent4OddCatalogue)
    (cover : 361 ≤ mass selected + 4 * ordinary) :
    91 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 90 361 sub (by omega) (by decide)

#print axioms exponent1Even
#print axioms exponent1Odd
#print axioms exponent2Even
#print axioms exponent2Odd
#print axioms exponent3Even
#print axioms exponent3Odd
#print axioms exponent4Even
#print axioms exponent4Odd
end FibonacciCover.OrderNineteen
