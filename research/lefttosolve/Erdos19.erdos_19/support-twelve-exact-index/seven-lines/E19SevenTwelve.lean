import E19SevenTwelve0
import E19SevenTwelve1
import E19SevenTwelve2
import E19SevenTwelve3
import E19SevenTwelve4
import E19SevenTwelve5

namespace E19SevenTwelve
open E19Packed

def bank : List (List Nat × Nat) :=
  E19SevenTwelve0.rows ++ E19SevenTwelve1.rows ++ E19SevenTwelve2.rows ++ E19SevenTwelve3.rows ++ E19SevenTwelve4.rows ++ E19SevenTwelve5.rows

theorem bank_cardinality : bank.length = 48 := by decide +kernel

theorem all_colorings : bank.all (good 12) = true := by
  simp only [bank, List.all_append, E19SevenTwelve0.certified, E19SevenTwelve1.certified, E19SevenTwelve2.certified, E19SevenTwelve3.certified, E19SevenTwelve4.certified, E19SevenTwelve5.certified, Bool.true_and]

#print axioms bank_cardinality
#print axioms all_colorings
end E19SevenTwelve
