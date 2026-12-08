prelude
import PrimePathVertexBridge
open PrimePathWordEuler PrimePathEndpointWords
example {p : List Nat} (ok : admissible p) (hp : terminalIsPrime (terminal 3 p)) :
    (numerator 3 p * 9 = denominator 3 p * 12 ↔ p = []) ∧
    (numerator 3 p * 33 = denominator 3 p * 48 ↔ p = [4]) ∧
    (numerator 3 p * 129 = denominator 3 p * 192 ↔ p = [4,4]) :=
  ⟨at_three ok hp, at_five ok hp, at_seven ok hp⟩
example {p : List Nat} (ok : admissible p) (hp : terminalIsPrime (terminal 7 p)) :
    numerator 7 p * 65 = denominator 7 p * 80 ↔ p = [2] := from_seven ok hp
#print axioms PrimePathWordEuler.at_three
#print axioms PrimePathWordEuler.at_five
#print axioms PrimePathWordEuler.at_seven
#print axioms PrimePathWordEuler.from_seven

#print axioms PrimePathEndpointWords.to_three
#print axioms PrimePathEndpointWords.to_eleven
#print axioms PrimePathEndpointWords.to_fortythree
#print axioms PrimePathEndpointWords.to_thirteen
#print axioms PrimePathWordClassification.classify
#print axioms PrimePathVertexBridge.all_multiplier_words_iff
#print axioms PrimePathVertexBridge.all_vertex_lists
