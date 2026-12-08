prelude
import PrimePathThreeVertices
open BranchPathGain BranchMultiplierInterval BranchPathTail PrimePathBarrier PrimePathCyclotomic

example {L q : Nat} (ss : List Step) (hL : 1 ≤ L)
    (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor (2 * 2^L - 1) ss) :
    (let X := 2^L
     eulerNumerator (2*X-1) ss * (X^q+1) =
       eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) ↔
      (L=1 ∧ ((q=3 ∧ ss.map factor=[]) ∨
              (q=5 ∧ ss.map factor=[4]) ∨ (q=7 ∧ ss.map factor=[4,4]))) ∨
      (L=2 ∧ q=3 ∧ ss.map factor=[2]) :=
  PrimePathThreeVertices.all_multiplier_words_iff ss hL hq odd hall

example {L q : Nat} (ss : List Step) (hL : 1 ≤ L)
    (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor (2 * 2^L - 1) ss)
    (identity : let X := 2^L
        eulerNumerator (2*X-1) ss * (X^q+1) =
          eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) :
    let vs := (ss.map factor).scanl (fun v m => m*v-1) (2*2^L-1)
    (L=1 ∧ ((q=3 ∧ vs=[3]) ∨ (q=5 ∧ vs=[3,11]) ∨ (q=7 ∧ vs=[3,11,43]))) ∨
      (L=2 ∧ q=3 ∧ vs=[7,13]) :=
  PrimePathThreeVertices.all_vertex_lists ss hL hq odd hall identity

example {q : Nat} (ss : List Step) (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor 3 ss) :
    eulerNumerator 3 ss * (2^q+1) = eulerDenominator 3 ss * (3*2^(q-1)) ↔
      (q=3 ∧ ss.map factor=[]) ∨ (q=5 ∧ ss.map factor=[4]) ∨ (q=7 ∧ ss.map factor=[4,4])  :=
  PrimePathThreeVertices.three_vertices_iff ss hq odd hall

example {q : Nat} (ss : List Step) (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor 3 ss)
    (identity : eulerNumerator 3 ss * (2^q+1) = eulerDenominator 3 ss * (3*2^(q-1))) :
    let vs := (ss.map factor).scanl (fun v m => m*v-1) 3
    (q=3 ∧ vs=[3]) ∨ (q=5 ∧ vs=[3,11]) ∨ (q=7 ∧ vs=[3,11,43])  :=
  PrimePathThreeVertices.three_vertex_lists ss hq odd hall identity

#print axioms PrimePathThreeVertices.all_multiplier_words_iff
#print axioms PrimePathThreeVertices.all_vertex_lists
#print axioms PrimePathThreeVertices.three_vertices_iff
#print axioms PrimePathThreeVertices.three_vertex_lists
