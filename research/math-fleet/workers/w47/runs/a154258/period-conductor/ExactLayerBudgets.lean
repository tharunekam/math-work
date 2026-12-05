module
prelude
public import FibreCap

@[expose] public section
namespace FibonacciCover.ExactLayerBudgets

open FibonacciCover.FibreCap

/- The lists give the complete exceptional-prime histograms in the W47
   cyclotomic census. Each theorem states its finite arithmetic implication
   explicitly. The last exponent row at each q is the ordinary-only tail.
   Counts for a fixed first index parity may exceed the uniform bound. -/

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def q7Exponent1EvenCatalogue : List Nat :=
  List.replicate 3 5 ++ List.replicate 3 6 ++ List.replicate 1 8

theorem q7Exponent1Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q7Exponent1EvenCatalogue)
    (cover : 49 ≤ mass selected + 4 * ordinary) :
    9 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 8 49 sub (by omega) (by decide)

def q7Exponent1OddCatalogue : List Nat :=
  List.replicate 1 5 ++ List.replicate 1 6 ++ List.replicate 1 7 ++ List.replicate 1 8

theorem q7Exponent1Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q7Exponent1OddCatalogue)
    (cover : 49 ≤ mass selected + 4 * ordinary) :
    10 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 9 49 sub (by omega) (by decide)

def q7Exponent2EvenCatalogue : List Nat :=
  List.replicate 1 5 ++ List.replicate 1 6

theorem q7Exponent2Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q7Exponent2EvenCatalogue)
    (cover : 49 ≤ mass selected + 4 * ordinary) :
    12 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 11 49 sub (by omega) (by decide)

def q7Exponent2OddCatalogue : List Nat :=
  []

theorem q7Exponent2Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q7Exponent2OddCatalogue)
    (cover : 49 ≤ mass selected + 4 * ordinary) :
    13 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 12 49 sub (by omega) (by decide)

def q7Exponent3EvenCatalogue : List Nat :=
  []

theorem q7Exponent3Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q7Exponent3EvenCatalogue)
    (cover : 49 ≤ mass selected + 4 * ordinary) :
    13 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 12 49 sub (by omega) (by decide)

def q7Exponent3OddCatalogue : List Nat :=
  []

theorem q7Exponent3Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q7Exponent3OddCatalogue)
    (cover : 49 ≤ mass selected + 4 * ordinary) :
    13 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 12 49 sub (by omega) (by decide)

def q11Exponent1EvenCatalogue : List Nat :=
  List.replicate 25 5 ++ List.replicate 16 6 ++ List.replicate 5 8 ++ List.replicate 1 12

theorem q11Exponent1Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent1EvenCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    18 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 17 121 sub (by omega) (by decide)

def q11Exponent1OddCatalogue : List Nat :=
  List.replicate 11 5 ++ List.replicate 14 6 ++ List.replicate 2 7 ++ List.replicate 5 8

theorem q11Exponent1Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent1OddCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    19 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 18 121 sub (by omega) (by decide)

def q11Exponent2EvenCatalogue : List Nat :=
  List.replicate 3 5 ++ List.replicate 3 6

theorem q11Exponent2Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent2EvenCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    28 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 27 121 sub (by omega) (by decide)

def q11Exponent2OddCatalogue : List Nat :=
  List.replicate 2 6

theorem q11Exponent2Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent2OddCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    30 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 29 121 sub (by omega) (by decide)

def q11Exponent3EvenCatalogue : List Nat :=
  []

theorem q11Exponent3Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent3EvenCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    31 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 30 121 sub (by omega) (by decide)

def q11Exponent3OddCatalogue : List Nat :=
  List.replicate 1 6

theorem q11Exponent3Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent3OddCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    30 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 29 121 sub (by omega) (by decide)

def q11Exponent4EvenCatalogue : List Nat :=
  []

theorem q11Exponent4Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent4EvenCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    31 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 30 121 sub (by omega) (by decide)

def q11Exponent4OddCatalogue : List Nat :=
  []

theorem q11Exponent4Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q11Exponent4OddCatalogue)
    (cover : 121 ≤ mass selected + 4 * ordinary) :
    31 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 30 121 sub (by omega) (by decide)

def q13Exponent1EvenCatalogue : List Nat :=
  List.replicate 46 5 ++ List.replicate 70 6 ++ List.replicate 1 7 ++ List.replicate 5 8 ++ List.replicate 1 9 ++ List.replicate 1 10

theorem q13Exponent1Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q13Exponent1EvenCatalogue)
    (cover : 169 ≤ mass selected + 4 * ordinary) :
    26 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 25 169 sub (by omega) (by decide)

def q13Exponent1OddCatalogue : List Nat :=
  List.replicate 16 5 ++ List.replicate 33 6 ++ List.replicate 1 7 ++ List.replicate 5 8 ++ List.replicate 2 10

theorem q13Exponent1Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q13Exponent1OddCatalogue)
    (cover : 169 ≤ mass selected + 4 * ordinary) :
    25 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 24 169 sub (by omega) (by decide)

def q13Exponent2EvenCatalogue : List Nat :=
  List.replicate 1 5 ++ List.replicate 7 6 ++ List.replicate 1 7 ++ List.replicate 1 8

theorem q13Exponent2Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q13Exponent2EvenCatalogue)
    (cover : 169 ≤ mass selected + 4 * ordinary) :
    37 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 36 169 sub (by omega) (by decide)

def q13Exponent2OddCatalogue : List Nat :=
  List.replicate 3 5 ++ List.replicate 6 6

theorem q13Exponent2Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q13Exponent2OddCatalogue)
    (cover : 169 ≤ mass selected + 4 * ordinary) :
    39 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 38 169 sub (by omega) (by decide)

def q13Exponent3EvenCatalogue : List Nat :=
  []

theorem q13Exponent3Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q13Exponent3EvenCatalogue)
    (cover : 169 ≤ mass selected + 4 * ordinary) :
    43 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 42 169 sub (by omega) (by decide)

def q13Exponent3OddCatalogue : List Nat :=
  []

theorem q13Exponent3Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q13Exponent3OddCatalogue)
    (cover : 169 ≤ mass selected + 4 * ordinary) :
    43 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 42 169 sub (by omega) (by decide)

def q17Exponent1EvenCatalogue : List Nat :=
  List.replicate 151 5 ++ List.replicate 284 6 ++ List.replicate 3 7 ++ List.replicate 21 8 ++ List.replicate 1 14

theorem q17Exponent1Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent1EvenCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    40 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 39 289 sub (by omega) (by decide)

def q17Exponent1OddCatalogue : List Nat :=
  List.replicate 74 5 ++ List.replicate 184 6 ++ List.replicate 2 7 ++ List.replicate 22 8 ++ List.replicate 1 12

theorem q17Exponent1Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent1OddCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    40 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 6 ordinary 39 289 sub (by omega) (by decide)

def q17Exponent2EvenCatalogue : List Nat :=
  List.replicate 9 5 ++ List.replicate 22 6 ++ List.replicate 2 8

theorem q17Exponent2Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent2EvenCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    57 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 56 289 sub (by omega) (by decide)

def q17Exponent2OddCatalogue : List Nat :=
  List.replicate 1 5 ++ List.replicate 14 6 ++ List.replicate 1 8

theorem q17Exponent2Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent2OddCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    64 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 63 289 sub (by omega) (by decide)

def q17Exponent3EvenCatalogue : List Nat :=
  List.replicate 1 5

theorem q17Exponent3Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent3EvenCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    72 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 71 289 sub (by omega) (by decide)

def q17Exponent3OddCatalogue : List Nat :=
  []

theorem q17Exponent3Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent3OddCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    73 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 72 289 sub (by omega) (by decide)

def q17Exponent4EvenCatalogue : List Nat :=
  []

theorem q17Exponent4Even (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent4EvenCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    73 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 72 289 sub (by omega) (by decide)

def q17Exponent4OddCatalogue : List Nat :=
  []

theorem q17Exponent4Odd (ordinary : Nat) {selected : List Nat}
    (sub : selected.Sublist q17Exponent4OddCatalogue)
    (cover : 289 ≤ mass selected + 4 * ordinary) :
    73 ≤ selected.length + ordinary := by
  exact more_slots_of_dual_deficit 4 ordinary 72 289 sub (by omega) (by decide)

#print axioms q7Exponent1Even
#print axioms q11Exponent1Even
#print axioms q13Exponent1Odd
#print axioms q17Exponent1Even
end FibonacciCover.ExactLayerBudgets
