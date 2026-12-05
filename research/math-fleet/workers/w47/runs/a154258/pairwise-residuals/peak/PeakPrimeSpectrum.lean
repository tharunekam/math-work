import LucasCheck
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Ring.Parity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace A154258.Peak

open A154258.Block.Lucas

private theorem prime_2 : Nat.Prime 2 := by decide

private theorem prime_3 : Nat.Prime 3 := by decide

private theorem prime_5 : Nat.Prime 5 := by decide

private theorem prime_7 : Nat.Prime 7 := by decide

private theorem prime_11 : Nat.Prime 11 := by decide

private theorem prime_13 : Nat.Prime 13 := by decide

private theorem prime_17 : Nat.Prime 17 := by decide

private theorem prime_19 : Nat.Prime 19 := by decide

private theorem prime_23 : Nat.Prime 23 := by decide

private theorem prime_29 : Nat.Prime 29 := by decide

private theorem prime_31 : Nat.Prime 31 := by decide

private theorem prime_37 : Nat.Prime 37 := by decide

private theorem prime_41 : Nat.Prime 41 := by decide

private theorem prime_43 : Nat.Prime 43 := by decide

private theorem prime_47 : Nat.Prime 47 := by decide

private theorem prime_53 : Nat.Prime 53 := by decide

private theorem prime_59 : Nat.Prime 59 := by decide

private theorem prime_61 : Nat.Prime 61 := by decide

private theorem prime_79 : Nat.Prime 79 := by decide

private theorem prime_83 : Nat.Prime 83 := by decide

private theorem prime_89 : Nat.Prime 89 := by decide

private theorem prime_97 : Nat.Prime 97 := by decide

private theorem prime_101 : Nat.Prime 101 :=
  prime_of_checks 101 2 [2,2,5,5] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_5 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_103 : Nat.Prime 103 :=
  prime_of_checks 103 5 [2,3,17] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_17 .nil))) (by decide) (by decide) (by decide)

private theorem prime_107 : Nat.Prime 107 :=
  prime_of_checks 107 2 [2,53] (by decide)
    (.cons prime_2 (.cons prime_53 .nil)) (by decide) (by decide) (by decide)

private theorem prime_109 : Nat.Prime 109 :=
  prime_of_checks 109 6 [2,2,3,3,3] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_131 : Nat.Prime 131 :=
  prime_of_checks 131 2 [2,5,13] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_13 .nil))) (by decide) (by decide) (by decide)

private theorem prime_137 : Nat.Prime 137 :=
  prime_of_checks 137 3 [2,2,2,17] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_17 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_149 : Nat.Prime 149 :=
  prime_of_checks 149 2 [2,2,37] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_37 .nil))) (by decide) (by decide) (by decide)

private theorem prime_151 : Nat.Prime 151 :=
  prime_of_checks 151 6 [2,3,5,5] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_5 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_157 : Nat.Prime 157 :=
  prime_of_checks 157 5 [2,2,3,13] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_13 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_163 : Nat.Prime 163 :=
  prime_of_checks 163 2 [2,3,3,3,3] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_167 : Nat.Prime 167 :=
  prime_of_checks 167 5 [2,83] (by decide)
    (.cons prime_2 (.cons prime_83 .nil)) (by decide) (by decide) (by decide)

private theorem prime_173 : Nat.Prime 173 :=
  prime_of_checks 173 2 [2,2,43] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_43 .nil))) (by decide) (by decide) (by decide)

private theorem prime_179 : Nat.Prime 179 :=
  prime_of_checks 179 2 [2,89] (by decide)
    (.cons prime_2 (.cons prime_89 .nil)) (by decide) (by decide) (by decide)

private theorem prime_181 : Nat.Prime 181 :=
  prime_of_checks 181 2 [2,2,3,3,5] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_5 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_191 : Nat.Prime 191 :=
  prime_of_checks 191 19 [2,5,19] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_19 .nil))) (by decide) (by decide) (by decide)

private theorem prime_223 : Nat.Prime 223 :=
  prime_of_checks 223 3 [2,3,37] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_37 .nil))) (by decide) (by decide) (by decide)

private theorem prime_229 : Nat.Prime 229 :=
  prime_of_checks 229 6 [2,2,3,19] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_19 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_233 : Nat.Prime 233 :=
  prime_of_checks 233 3 [2,2,2,29] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_29 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_239 : Nat.Prime 239 :=
  prime_of_checks 239 7 [2,7,17] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_17 .nil))) (by decide) (by decide) (by decide)

private theorem prime_281 : Nat.Prime 281 :=
  prime_of_checks 281 3 [2,2,2,5,7] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_7 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_283 : Nat.Prime 283 :=
  prime_of_checks 283 3 [2,3,47] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_47 .nil))) (by decide) (by decide) (by decide)

private theorem prime_311 : Nat.Prime 311 :=
  prime_of_checks 311 17 [2,5,31] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_31 .nil))) (by decide) (by decide) (by decide)

private theorem prime_313 : Nat.Prime 313 :=
  prime_of_checks 313 10 [2,2,2,3,13] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_13 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_347 : Nat.Prime 347 :=
  prime_of_checks 347 2 [2,173] (by decide)
    (.cons prime_2 (.cons prime_173 .nil)) (by decide) (by decide) (by decide)

private theorem prime_359 : Nat.Prime 359 :=
  prime_of_checks 359 7 [2,179] (by decide)
    (.cons prime_2 (.cons prime_179 .nil)) (by decide) (by decide) (by decide)

private theorem prime_383 : Nat.Prime 383 :=
  prime_of_checks 383 5 [2,191] (by decide)
    (.cons prime_2 (.cons prime_191 .nil)) (by decide) (by decide) (by decide)

private theorem prime_397 : Nat.Prime 397 :=
  prime_of_checks 397 5 [2,2,3,3,11] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_11 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_431 : Nat.Prime 431 :=
  prime_of_checks 431 7 [2,5,43] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_43 .nil))) (by decide) (by decide) (by decide)

private theorem prime_443 : Nat.Prime 443 :=
  prime_of_checks 443 2 [2,13,17] (by decide)
    (.cons prime_2 (.cons prime_13 (.cons prime_17 .nil))) (by decide) (by decide) (by decide)

private theorem prime_463 : Nat.Prime 463 :=
  prime_of_checks 463 3 [2,3,7,11] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_7 (.cons prime_11 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_487 : Nat.Prime 487 :=
  prime_of_checks 487 3 [2,3,3,3,3,3] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_577 : Nat.Prime 577 :=
  prime_of_checks 577 5 [2,2,2,2,2,2,3,3] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 .nil)))))))) (by decide) (by decide) (by decide)

private theorem prime_619 : Nat.Prime 619 :=
  prime_of_checks 619 2 [2,3,103] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_103 .nil))) (by decide) (by decide) (by decide)

private theorem prime_643 : Nat.Prime 643 :=
  prime_of_checks 643 11 [2,3,107] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_107 .nil))) (by decide) (by decide) (by decide)

private theorem prime_659 : Nat.Prime 659 :=
  prime_of_checks 659 2 [2,7,47] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_47 .nil))) (by decide) (by decide) (by decide)

private theorem prime_673 : Nat.Prime 673 :=
  prime_of_checks 673 5 [2,2,2,2,2,3,7] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_7 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_733 : Nat.Prime 733 :=
  prime_of_checks 733 6 [2,2,3,61] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_61 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_761 : Nat.Prime 761 :=
  prime_of_checks 761 6 [2,2,2,5,19] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_19 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_859 : Nat.Prime 859 :=
  prime_of_checks 859 2 [2,3,11,13] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_11 (.cons prime_13 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_863 : Nat.Prime 863 :=
  prime_of_checks 863 5 [2,431] (by decide)
    (.cons prime_2 (.cons prime_431 .nil)) (by decide) (by decide) (by decide)

private theorem prime_919 : Nat.Prime 919 :=
  prime_of_checks 919 7 [2,3,3,3,17] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_17 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_941 : Nat.Prime 941 :=
  prime_of_checks 941 2 [2,2,5,47] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_47 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_1039 : Nat.Prime 1039 :=
  prime_of_checks 1039 3 [2,3,173] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_173 .nil))) (by decide) (by decide) (by decide)

private theorem prime_1097 : Nat.Prime 1097 :=
  prime_of_checks 1097 3 [2,2,2,137] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_137 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_1103 : Nat.Prime 1103 :=
  prime_of_checks 1103 5 [2,19,29] (by decide)
    (.cons prime_2 (.cons prime_19 (.cons prime_29 .nil))) (by decide) (by decide) (by decide)

private theorem prime_1193 : Nat.Prime 1193 :=
  prime_of_checks 1193 3 [2,2,2,149] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_149 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_1201 : Nat.Prime 1201 :=
  prime_of_checks 1201 11 [2,2,2,2,3,5,5] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_5 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_1319 : Nat.Prime 1319 :=
  prime_of_checks 1319 13 [2,659] (by decide)
    (.cons prime_2 (.cons prime_659 .nil)) (by decide) (by decide) (by decide)

private theorem prime_1787 : Nat.Prime 1787 :=
  prime_of_checks 1787 2 [2,19,47] (by decide)
    (.cons prime_2 (.cons prime_19 (.cons prime_47 .nil))) (by decide) (by decide) (by decide)

private theorem prime_1949 : Nat.Prime 1949 :=
  prime_of_checks 1949 2 [2,2,487] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_487 .nil))) (by decide) (by decide) (by decide)

private theorem prime_2089 : Nat.Prime 2089 :=
  prime_of_checks 2089 7 [2,2,2,3,3,29] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_29 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_2207 : Nat.Prime 2207 :=
  prime_of_checks 2207 5 [2,1103] (by decide)
    (.cons prime_2 (.cons prime_1103 .nil)) (by decide) (by decide) (by decide)

private theorem prime_2213 : Nat.Prime 2213 :=
  prime_of_checks 2213 2 [2,2,7,79] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_79 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_2293 : Nat.Prime 2293 :=
  prime_of_checks 2293 2 [2,2,3,191] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_191 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_2339 : Nat.Prime 2339 :=
  prime_of_checks 2339 2 [2,7,167] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_167 .nil))) (by decide) (by decide) (by decide)

private theorem prime_2341 : Nat.Prime 2341 :=
  prime_of_checks 2341 7 [2,2,3,3,5,13] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_5 (.cons prime_13 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_2593 : Nat.Prime 2593 :=
  prime_of_checks 2593 7 [2,2,2,2,2,3,3,3,3] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 .nil))))))))) (by decide) (by decide) (by decide)

private theorem prime_2617 : Nat.Prime 2617 :=
  prime_of_checks 2617 5 [2,2,2,3,109] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_109 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_2621 : Nat.Prime 2621 :=
  prime_of_checks 2621 2 [2,2,5,131] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_131 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_2647 : Nat.Prime 2647 :=
  prime_of_checks 2647 3 [2,3,3,3,7,7] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_7 (.cons prime_7 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_2663 : Nat.Prime 2663 :=
  prime_of_checks 2663 5 [2,11,11,11] (by decide)
    (.cons prime_2 (.cons prime_11 (.cons prime_11 (.cons prime_11 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_3011 : Nat.Prime 3011 :=
  prime_of_checks 3011 2 [2,5,7,43] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_7 (.cons prime_43 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_3299 : Nat.Prime 3299 :=
  prime_of_checks 3299 2 [2,17,97] (by decide)
    (.cons prime_2 (.cons prime_17 (.cons prime_97 .nil))) (by decide) (by decide) (by decide)

private theorem prime_3301 : Nat.Prime 3301 :=
  prime_of_checks 3301 6 [2,2,3,5,5,11] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_5 (.cons prime_11 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_3889 : Nat.Prime 3889 :=
  prime_of_checks 3889 11 [2,2,2,2,3,3,3,3,3] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 .nil))))))))) (by decide) (by decide) (by decide)

private theorem prime_4057 : Nat.Prime 4057 :=
  prime_of_checks 4057 5 [2,2,2,3,13,13] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_13 (.cons prime_13 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_4441 : Nat.Prime 4441 :=
  prime_of_checks 4441 21 [2,2,2,3,5,37] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_37 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_4567 : Nat.Prime 4567 :=
  prime_of_checks 4567 3 [2,3,761] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_761 .nil))) (by decide) (by decide) (by decide)

private theorem prime_4679 : Nat.Prime 4679 :=
  prime_of_checks 4679 11 [2,2339] (by decide)
    (.cons prime_2 (.cons prime_2339 .nil)) (by decide) (by decide) (by decide)

private theorem prime_4993 : Nat.Prime 4993 :=
  prime_of_checks 4993 5 [2,2,2,2,2,2,2,3,13] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_13 .nil))))))))) (by decide) (by decide) (by decide)

private theorem prime_5237 : Nat.Prime 5237 :=
  prime_of_checks 5237 3 [2,2,7,11,17] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_11 (.cons prime_17 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_5653 : Nat.Prime 5653 :=
  prime_of_checks 5653 5 [2,2,3,3,157] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_157 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_5857 : Nat.Prime 5857 :=
  prime_of_checks 5857 7 [2,2,2,2,2,3,61] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_61 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_6361 : Nat.Prime 6361 :=
  prime_of_checks 6361 19 [2,2,2,3,5,53] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_53 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_6661 : Nat.Prime 6661 :=
  prime_of_checks 6661 6 [2,2,3,3,5,37] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_5 (.cons prime_37 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_6733 : Nat.Prime 6733 :=
  prime_of_checks 6733 2 [2,2,3,3,11,17] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_11 (.cons prime_17 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_6947 : Nat.Prime 6947 :=
  prime_of_checks 6947 2 [2,23,151] (by decide)
    (.cons prime_2 (.cons prime_23 (.cons prime_151 .nil))) (by decide) (by decide) (by decide)

private theorem prime_7159 : Nat.Prime 7159 :=
  prime_of_checks 7159 3 [2,3,1193] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_1193 .nil))) (by decide) (by decide) (by decide)

private theorem prime_8221 : Nat.Prime 8221 :=
  prime_of_checks 8221 2 [2,2,3,5,137] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_137 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_8329 : Nat.Prime 8329 :=
  prime_of_checks 8329 7 [2,2,2,3,347] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_347 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_9173 : Nat.Prime 9173 :=
  prime_of_checks 9173 2 [2,2,2293] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2293 .nil))) (by decide) (by decide) (by decide)

private theorem prime_9227 : Nat.Prime 9227 :=
  prime_of_checks 9227 2 [2,7,659] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_659 .nil))) (by decide) (by decide) (by decide)

private theorem prime_10253 : Nat.Prime 10253 :=
  prime_of_checks 10253 2 [2,2,11,233] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_11 (.cons prime_233 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_10589 : Nat.Prime 10589 :=
  prime_of_checks 10589 2 [2,2,2647] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2647 .nil))) (by decide) (by decide) (by decide)

private theorem prime_11071 : Nat.Prime 11071 :=
  prime_of_checks 11071 3 [2,3,3,3,5,41] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_5 (.cons prime_41 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_13693 : Nat.Prime 13693 :=
  prime_of_checks 13693 6 [2,2,3,7,163] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_7 (.cons prime_163 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_14293 : Nat.Prime 14293 :=
  prime_of_checks 14293 6 [2,2,3,3,397] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_397 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_15727 : Nat.Prime 15727 :=
  prime_of_checks 15727 3 [2,3,2621] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_2621 .nil))) (by decide) (by decide) (by decide)

private theorem prime_16127 : Nat.Prime 16127 :=
  prime_of_checks 16127 5 [2,11,733] (by decide)
    (.cons prime_2 (.cons prime_11 (.cons prime_733 .nil))) (by decide) (by decide) (by decide)

private theorem prime_18451 : Nat.Prime 18451 :=
  prime_of_checks 18451 3 [2,3,3,5,5,41] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_5 (.cons prime_5 (.cons prime_41 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_18899 : Nat.Prime 18899 :=
  prime_of_checks 18899 2 [2,11,859] (by decide)
    (.cons prime_2 (.cons prime_11 (.cons prime_859 .nil))) (by decide) (by decide) (by decide)

private theorem prime_19973 : Nat.Prime 19973 :=
  prime_of_checks 19973 2 [2,2,4993] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_4993 .nil))) (by decide) (by decide) (by decide)

private theorem prime_20233 : Nat.Prime 20233 :=
  prime_of_checks 20233 5 [2,2,2,3,3,281] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_281 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_23971 : Nat.Prime 23971 :=
  prime_of_checks 23971 10 [2,3,5,17,47] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_17 (.cons prime_47 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_26557 : Nat.Prime 26557 :=
  prime_of_checks 26557 2 [2,2,3,2213] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_2213 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_27947 : Nat.Prime 27947 :=
  prime_of_checks 27947 2 [2,89,157] (by decide)
    (.cons prime_2 (.cons prime_89 (.cons prime_157 .nil))) (by decide) (by decide) (by decide)

private theorem prime_33317 : Nat.Prime 33317 :=
  prime_of_checks 33317 2 [2,2,8329] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_8329 .nil))) (by decide) (by decide) (by decide)

private theorem prime_39383 : Nat.Prime 39383 :=
  prime_of_checks 39383 5 [2,7,29,97] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_29 (.cons prime_97 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_46187 : Nat.Prime 46187 :=
  prime_of_checks 46187 2 [2,7,3299] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_3299 .nil))) (by decide) (by decide) (by decide)

private theorem prime_56531 : Nat.Prime 56531 :=
  prime_of_checks 56531 2 [2,5,5653] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_5653 .nil))) (by decide) (by decide) (by decide)

private theorem prime_57383 : Nat.Prime 57383 :=
  prime_of_checks 57383 5 [2,13,2207] (by decide)
    (.cons prime_2 (.cons prime_13 (.cons prime_2207 .nil))) (by decide) (by decide) (by decide)

private theorem prime_71317 : Nat.Prime 71317 :=
  prime_of_checks 71317 2 [2,2,3,3,7,283] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_7 (.cons prime_283 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_80933 : Nat.Prime 80933 :=
  prime_of_checks 80933 2 [2,2,20233] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_20233 .nil))) (by decide) (by decide) (by decide)

private theorem prime_82141 : Nat.Prime 82141 :=
  prime_of_checks 82141 6 [2,2,3,5,37,37] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_37 (.cons prime_37 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_84223 : Nat.Prime 84223 :=
  prime_of_checks 84223 6 [2,3,3,4679] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_4679 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_119839 : Nat.Prime 119839 :=
  prime_of_checks 119839 6 [2,3,19973] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_19973 .nil))) (by decide) (by decide) (by decide)

private theorem prime_184511 : Nat.Prime 184511 :=
  prime_of_checks 184511 13 [2,5,18451] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_18451 .nil))) (by decide) (by decide) (by decide)

private theorem prime_214771 : Nat.Prime 214771 :=
  prime_of_checks 214771 2 [2,3,5,7159] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_7159 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_301247 : Nat.Prime 301247 :=
  prime_of_checks 301247 5 [2,11,13693] (by decide)
    (.cons prime_2 (.cons prime_11 (.cons prime_13693 .nil))) (by decide) (by decide) (by decide)

private theorem prime_346373 : Nat.Prime 346373 :=
  prime_of_checks 346373 2 [2,2,13,6661] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_13 (.cons prime_6661 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_646619 : Nat.Prime 646619 :=
  prime_of_checks 646619 2 [2,7,46187] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_46187 .nil))) (by decide) (by decide) (by decide)

private theorem prime_697727 : Nat.Prime 697727 :=
  prime_of_checks 697727 5 [2,167,2089] (by decide)
    (.cons prime_2 (.cons prime_167 (.cons prime_2089 .nil))) (by decide) (by decide) (by decide)

private theorem prime_726623 : Nat.Prime 726623 :=
  prime_of_checks 726623 5 [2,13,27947] (by decide)
    (.cons prime_2 (.cons prime_13 (.cons prime_27947 .nil))) (by decide) (by decide) (by decide)

private theorem prime_884899 : Nat.Prime 884899 :=
  prime_of_checks 884899 3 [2,3,3,3,7,2341] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_7 (.cons prime_2341 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_951373 : Nat.Prime 951373 :=
  prime_of_checks 951373 2 [2,2,3,3,3,23,383] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_23 (.cons prime_383 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_1187489 : Nat.Prime 1187489 :=
  prime_of_checks 1187489 3 [2,2,2,2,2,43,863] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_43 (.cons prime_863 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_1266047 : Nat.Prime 1266047 :=
  prime_of_checks 1266047 5 [2,19,33317] (by decide)
    (.cons prime_2 (.cons prime_19 (.cons prime_33317 .nil))) (by decide) (by decide) (by decide)

private theorem prime_1347569 : Nat.Prime 1347569 :=
  prime_of_checks 1347569 3 [2,2,2,2,84223] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_84223 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_1724741 : Nat.Prime 1724741 :=
  prime_of_checks 1724741 2 [2,2,5,83,1039] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_83 (.cons prime_1039 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_1822477 : Nat.Prime 1822477 :=
  prime_of_checks 1822477 2 [2,2,3,29,5237] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_29 (.cons prime_5237 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_1965497 : Nat.Prime 1965497 :=
  prime_of_checks 1965497 3 [2,2,2,13,18899] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_13 (.cons prime_18899 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_2096807 : Nat.Prime 2096807 :=
  prime_of_checks 2096807 5 [2,179,5857] (by decide)
    (.cons prime_2 (.cons prime_179 (.cons prime_5857 .nil))) (by decide) (by decide) (by decide)

private theorem prime_2299949 : Nat.Prime 2299949 :=
  prime_of_checks 2299949 2 [2,2,7,82141] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_82141 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_2647163 : Nat.Prime 2647163 :=
  prime_of_checks 2647163 2 [2,7,23,8221] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_23 (.cons prime_8221 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_3449483 : Nat.Prime 3449483 :=
  prime_of_checks 3449483 2 [2,1724741] (by decide)
    (.cons prime_2 (.cons prime_1724741 .nil)) (by decide) (by decide) (by decide)

private theorem prime_7090549 : Nat.Prime 7090549 :=
  prime_of_checks 7090549 2 [2,2,3,179,3301] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_179 (.cons prime_3301 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_8243857 : Nat.Prime 8243857 :=
  prime_of_checks 8243857 5 [2,2,2,2,3,3,3,3,6361] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_6361 .nil))))))))) (by decide) (by decide) (by decide)

private theorem prime_10545833 : Nat.Prime 10545833 :=
  prime_of_checks 10545833 3 [2,2,2,11,119839] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_11 (.cons prime_119839 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_12489629 : Nat.Prime 12489629 :=
  prime_of_checks 12489629 2 [2,2,17,61,3011] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_17 (.cons prime_61 (.cons prime_3011 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_27333953 : Nat.Prime 27333953 :=
  prime_of_checks 27333953 3 [2,2,2,2,2,2,239,1787] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_239 (.cons prime_1787 .nil)))))))) (by decide) (by decide) (by decide)

private theorem prime_36875017 : Nat.Prime 36875017 :=
  prime_of_checks 36875017 5 [2,2,2,3,3,673,761] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_673 (.cons prime_761 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_67733401 : Nat.Prime 67733401 :=
  prime_of_checks 67733401 17 [2,2,2,3,5,5,7,16127] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_5 (.cons prime_7 (.cons prime_16127 .nil)))))))) (by decide) (by decide) (by decide)

private theorem prime_84105803 : Nat.Prime 84105803 :=
  prime_of_checks 84105803 2 [2,11,23,359,463] (by decide)
    (.cons prime_2 (.cons prime_11 (.cons prime_23 (.cons prime_359 (.cons prime_463 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_122087899 : Nat.Prime 122087899 :=
  prime_of_checks 122087899 2 [2,3,3,3,3,283,2663] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_283 (.cons prime_2663 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_140949481 : Nat.Prime 140949481 :=
  prime_of_checks 140949481 23 [2,2,2,3,5,7,7,23971] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_7 (.cons prime_7 (.cons prime_23971 .nil)))))))) (by decide) (by decide) (by decide)

private theorem prime_159642061 : Nat.Prime 159642061 :=
  prime_of_checks 159642061 6 [2,2,3,5,383,6947] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_383 (.cons prime_6947 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_175811411 : Nat.Prime 175811411 :=
  prime_of_checks 175811411 2 [2,5,311,56531] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_311 (.cons prime_56531 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_291596321 : Nat.Prime 291596321 :=
  prime_of_checks 291596321 3 [2,2,2,2,2,5,1822477] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_1822477 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_393518029 : Nat.Prime 393518029 :=
  prime_of_checks 393518029 2 [2,2,3,47,697727] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_47 (.cons prime_697727 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_602638373 : Nat.Prime 602638373 :=
  prime_of_checks 602638373 2 [2,2,7,17,1266047] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_17 (.cons prime_1266047 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_627580201 : Nat.Prime 627580201 :=
  prime_of_checks 627580201 29 [2,2,2,3,5,5,13,61,1319] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_5 (.cons prime_13 (.cons prime_61 (.cons prime_1319 .nil))))))))) (by decide) (by decide) (by decide)

private theorem prime_1205276747 : Nat.Prime 1205276747 :=
  prime_of_checks 1205276747 2 [2,602638373] (by decide)
    (.cons prime_2 (.cons prime_602638373 .nil)) (by decide) (by decide) (by decide)

private theorem prime_1409494811 : Nat.Prime 1409494811 :=
  prime_of_checks 1409494811 7 [2,5,140949481] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_140949481 .nil))) (by decide) (by decide) (by decide)

private theorem prime_2410219681 : Nat.Prime 2410219681 :=
  prime_of_checks 2410219681 19 [2,2,2,2,2,3,5,11,23,89,223] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_11 (.cons prime_23 (.cons prime_89 (.cons prime_223 .nil))))))))))) (by decide) (by decide) (by decide)

private theorem prime_3389282423 : Nat.Prime 3389282423 :=
  prime_of_checks 3389282423 5 [2,239,7090549] (by decide)
    (.cons prime_2 (.cons prime_239 (.cons prime_7090549 .nil))) (by decide) (by decide) (by decide)

private theorem prime_6875677189 : Nat.Prime 6875677189 :=
  prime_of_checks 6875677189 2 [2,2,3,3,47,443,9173] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_47 (.cons prime_443 (.cons prime_9173 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_7325273941 : Nat.Prime 7325273941 :=
  prime_of_checks 7325273941 2 [2,2,3,5,122087899] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_122087899 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_12452080759 : Nat.Prime 12452080759 :=
  prime_of_checks 12452080759 3 [2,3,13,159642061] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_13 (.cons prime_159642061 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_27546262031 : Nat.Prime 27546262031 :=
  prime_of_checks 27546262031 14 [2,5,7,393518029] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_7 (.cons prime_393518029 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_31337195423 : Nat.Prime 31337195423 :=
  prime_of_checks 31337195423 5 [2,13,1205276747] (by decide)
    (.cons prime_2 (.cons prime_13 (.cons prime_1205276747 .nil))) (by decide) (by decide) (by decide)

private theorem prime_409264017703 : Nat.Prime 409264017703 :=
  prime_of_checks 409264017703 3 [2,3,19,4057,884899] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_19 (.cons prime_4057 (.cons prime_884899 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_439516436461 : Nat.Prime 439516436461 :=
  prime_of_checks 439516436461 2 [2,2,3,5,7325273941] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_7325273941 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_604187577113 : Nat.Prime 604187577113 :=
  prime_of_checks 604187577113 3 [2,2,2,7,37,291596321] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_37 (.cons prime_291596321 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_769230422407 : Nat.Prime 769230422407 :=
  prime_of_checks 769230422407 5 [2,3,3,89,229,2096807] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_89 (.cons prime_229 (.cons prime_2096807 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_6153249715423 : Nat.Prime 6153249715423 :=
  prime_of_checks 6153249715423 5 [2,3,59,80933,214771] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_59 (.cons prime_80933 (.cons prime_214771 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_12306460220909 : Nat.Prime 12306460220909 :=
  prime_of_checks 12306460220909 2 [2,2,7,439516436461] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_439516436461 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_14853830630503 : Nat.Prime 14853830630503 :=
  prime_of_checks 14853830630503 3 [2,3,79,31337195423] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_79 (.cons prime_31337195423 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_24770465551849 : Nat.Prime 24770465551849 :=
  prime_of_checks 24770465551849 7 [2,2,2,3,61,619,27333953] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_61 (.cons prime_619 (.cons prime_27333953 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_26584253392973 : Nat.Prime 26584253392973 :=
  prime_of_checks 26584253392973 2 [2,2,11,604187577113] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_11 (.cons prime_604187577113 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_27276543582473 : Nat.Prime 27276543582473 :=
  prime_of_checks 27276543582473 3 [2,2,2,41,59,1409494811] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_41 (.cons prime_59 (.cons prime_1409494811 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_27276543954509 : Nat.Prime 27276543954509 :=
  prime_of_checks 27276543954509 2 [2,2,646619,10545833] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_646619 (.cons prime_10545833 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_67477069137593 : Nat.Prime 67477069137593 :=
  prime_of_checks 67477069137593 3 [2,2,2,61,11071,12489629] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_61 (.cons prime_11071 (.cons prime_12489629 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_72222068402201 : Nat.Prime 72222068402201 :=
  prime_of_checks 72222068402201 6 [2,2,2,5,5,29,12452080759] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_5 (.cons prime_5 (.cons prime_29 (.cons prime_12452080759 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_72222113193257 : Nat.Prime 72222113193257 :=
  prime_of_checks 72222113193257 3 [2,2,2,13,101,6875677189] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_13 (.cons prime_101 (.cons prime_6875677189 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_72222114164401 : Nat.Prime 72222114164401 :=
  prime_of_checks 72222114164401 7 [2,2,2,2,3,3,3,5,5,149,223,313,643] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_3 (.cons prime_3 (.cons prime_5 (.cons prime_5 (.cons prime_149 (.cons prime_223 (.cons prime_313 (.cons prime_643 .nil))))))))))))) (by decide) (by decide) (by decide)

private theorem prime_82832323653049 : Nat.Prime 82832323653049 :=
  prime_of_checks 82832323653049 14 [2,2,2,3,941,10589,346373] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_941 (.cons prime_10589 (.cons prime_346373 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_82832324004413 : Nat.Prime 82832324004413 :=
  prime_of_checks 82832324004413 2 [2,2,61,577,10253,57383] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_61 (.cons prime_577 (.cons prime_10253 (.cons prime_57383 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_87577354124627 : Nat.Prime 87577354124627 :=
  prime_of_checks 87577354124627 2 [2,1187489,36875017] (by decide)
    (.cons prime_2 (.cons prime_1187489 (.cons prime_36875017 .nil))) (by decide) (by decide) (by decide)

private theorem prime_87577354124629 : Nat.Prime 87577354124629 :=
  prime_of_checks 87577354124629 2 [2,2,3,19,4567,84105803] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_19 (.cons prime_4567 (.cons prime_84105803 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_93442516402111 : Nat.Prime 93442516402111 :=
  prime_of_checks 93442516402111 12 [2,3,5,919,3389282423] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_919 (.cons prime_3389282423 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_95254974102623 : Nat.Prime 95254974102623 :=
  prime_of_checks 95254974102623 5 [2,61,4441,175811411] (by decide)
    (.cons prime_2 (.cons prime_61 (.cons prime_4441 (.cons prime_175811411 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_95254974103199 : Nat.Prime 95254974103199 :=
  prime_of_checks 95254974103199 7 [2,7,13,19,27546262031] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_13 (.cons prime_19 (.cons prime_27546262031 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_98451681767273 : Nat.Prime 98451681767273 :=
  prime_of_checks 98451681767273 3 [2,2,2,12306460220909] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_12306460220909 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_98451995446769 : Nat.Prime 98451995446769 :=
  prime_of_checks 98451995446769 3 [2,2,2,2,6153249715423] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_6153249715423 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_99081862207397 : Nat.Prime 99081862207397 :=
  prime_of_checks 99081862207397 2 [2,2,24770465551849] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_24770465551849 .nil))) (by decide) (by decide) (by decide)

private theorem prime_99307713641093 : Nat.Prime 99307713641093 :=
  prime_of_checks 99307713641093 2 [2,2,11,131,131,181,726623] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_11 (.cons prime_131 (.cons prime_131 (.cons prime_181 (.cons prime_726623 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_99860420319533 : Nat.Prime 99860420319533 :=
  prime_of_checks 99860420319533 2 [2,2,61,409264017703] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_61 (.cons prime_409264017703 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_99961422825721 : Nat.Prime 99961422825721 :=
  prime_of_checks 99961422825721 11 [2,2,2,3,5,29,1097,3889,6733] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_29 (.cons prime_1097 (.cons prime_3889 (.cons prime_6733 .nil))))))))) (by decide) (by decide) (by decide)

private theorem prime_99980460415289 : Nat.Prime 99980460415289 :=
  prime_of_checks 99980460415289 3 [2,2,2,184511,67733401] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_184511 (.cons prime_67733401 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_99987417932533 : Nat.Prime 99987417932533 :=
  prime_of_checks 99987417932533 2 [2,2,3,13,13,14293,3449483] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_13 (.cons prime_13 (.cons prime_14293 (.cons prime_3449483 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_99995194125329 : Nat.Prime 99995194125329 :=
  prime_of_checks 99995194125329 3 [2,2,2,2,2593,2410219681] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_2593 (.cons prime_2410219681 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_99997688631149 : Nat.Prime 99997688631149 :=
  prime_of_checks 99997688631149 2 [2,2,7,11,39383,8243857] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_7 (.cons prime_11 (.cons prime_39383 (.cons prime_8243857 .nil)))))) (by decide) (by decide) (by decide)

private theorem prime_99997854207109 : Nat.Prime 99997854207109 :=
  prime_of_checks 99997854207109 2 [2,2,3,11,13,13,1949,2299949] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_11 (.cons prime_13 (.cons prime_13 (.cons prime_1949 (.cons prime_2299949 .nil)))))))) (by decide) (by decide) (by decide)

private theorem prime_99999179454487 : Nat.Prime 99999179454487 :=
  prime_of_checks 99999179454487 3 [2,3,13,951373,1347569] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_13 (.cons prime_951373 (.cons prime_1347569 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_99999884386201 : Nat.Prime 99999884386201 :=
  prime_of_checks 99999884386201 13 [2,2,2,3,5,5,19,47,2617,71317] (by decide)
    (.cons prime_2 (.cons prime_2 (.cons prime_2 (.cons prime_3 (.cons prime_5 (.cons prime_5 (.cons prime_19 (.cons prime_47 (.cons prime_2617 (.cons prime_71317 .nil)))))))))) (by decide) (by decide) (by decide)

private theorem prime_99999884387743 : Nat.Prime 99999884387743 :=
  prime_of_checks 99999884387743 3 [2,3,26557,627580201] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_26557 (.cons prime_627580201 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_99999901867403 : Nat.Prime 99999901867403 :=
  prime_of_checks 99999901867403 2 [2,1201,15727,2647163] (by decide)
    (.cons prime_2 (.cons prime_1201 (.cons prime_15727 (.cons prime_2647163 .nil)))) (by decide) (by decide) (by decide)

private theorem prime_99999923475967 : Nat.Prime 99999923475967 :=
  prime_of_checks 99999923475967 3 [2,3,919,9227,1965497] (by decide)
    (.cons prime_2 (.cons prime_3 (.cons prime_919 (.cons prime_9227 (.cons prime_1965497 .nil))))) (by decide) (by decide) (by decide)

private theorem prime_99999939982559 : Nat.Prime 99999939982559 :=
  prime_of_checks 99999939982559 13 [2,7,11,29,239,311,301247] (by decide)
    (.cons prime_2 (.cons prime_7 (.cons prime_11 (.cons prime_29 (.cons prime_239 (.cons prime_311 (.cons prime_301247 .nil))))))) (by decide) (by decide) (by decide)

private theorem prime_99999954912911 : Nat.Prime 99999954912911 :=
  prime_of_checks 99999954912911 7 [2,5,13,769230422407] (by decide)
    (.cons prime_2 (.cons prime_5 (.cons prime_13 (.cons prime_769230422407 .nil)))) (by decide) (by decide) (by decide)

abbrev target : Nat := 100000004202714

private def terms : Array Nat := #[0,1,1,2,3,5,8,13,21,34,55,89,144,233,377,610,987,1597,2584,4181,6765,10946,17711,28657,46368,75025,121393,196418,317811,514229,832040,1346269,2178309,3524578,5702887,9227465,14930352,24157817,39088169,63245986,102334155,165580141,267914296,433494437,701408733,1134903170,1836311903,2971215073,4807526976,7778742049,12586269025,20365011074,32951280099,53316291173,86267571272,139583862445,225851433717,365435296162,591286729879,956722026041,1548008755920,2504730781961,4052739537881,6557470319842,10610209857723,17167680177565,27777890035288,44945570212853,72723460248141,117669030460994]

private def tab (n : Nat) : Nat := terms[n]?.getD 0

private theorem tableStep : ∀ i : Fin 68,
    tab (i.val+2) = tab i + tab (i.val+1) := by decide

private theorem tableCorrect (i : Nat) : i < 70 → tab i = Nat.fib i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        calc
          tab (i+2) = tab i + tab (i+1) := tableStep ⟨i,by omega⟩
          _ = Nat.fib i + Nat.fib (i+1) := by
            rw [ih i (by omega) (by omega), ih (i+1) (by omega) (by omega)]
          _ = Nat.fib (i+2) := Nat.fib_add_two.symm

private def primeRows : List (Nat × Nat × Nat) := [
  (49289803,33,20),
  (64220155,39,16),
  (80726747,39,19),
  (102335311,40,9),
  (119814971,10,21),
  (119816513,17,21),
  (824748227,33,23),
  (2149995605,19,24),
  (2315571565,41,24),
  (4810077385,48,17),
  (12586270181,50,9),
  (19543787425,48,26),
  (38581376993,31,27),
  (139583883181,55,12),
  (692290561621,8,30),
  (918141995317,56,30),
  (1548008755945,60,5),
  (1548322435441,60,22),
  (4745030099515,9,32),
  (4745030100091,15,32),
  (6557487800603,63,19),
  (12422650078085,2,33),
  (12422650078087,4,33),
  (17167680198301,65,12),
  (17167680549665,65,15),
  (27777890038313,66,10),
  (27777891009457,66,16),
  (27777935800513,66,20),
  (32522935065121,36,34),
  (72723460248205,68,6),
  (72723460620241,68,15),
  (73415750809741,68,30),
  (85146173572211,39,35)]

def primeShifts : List Nat := primeRows.map Prod.fst

private theorem recordsPass : primeRows.all (fun row => decide
    (1 < row.2.1 ∧ row.2.1 < 69 ∧ 1 < row.2.2 ∧ row.2.2 < 36 ∧
     (tab row.2.1 % 2 = 1 ∨ tab row.2.2 % 2 = 1) ∧
     tab row.2.1 + tab row.2.2 ^ 2 = row.1 ∧ row.1 + 3 ≤ target ∧
     (target-row.1) % 2 = 1)) = true := by decide

private theorem recordsPrime (x : Nat) (hx : x ∈ primeShifts) : Nat.Prime (target-x) := by
  change x ∈ [49289803,64220155,80726747,102335311,119814971,119816513,824748227,2149995605,2315571565,4810077385,12586270181,19543787425,38581376993,139583883181,692290561621,918141995317,1548008755945,1548322435441,4745030099515,4745030100091,6557487800603,12422650078085,12422650078087,17167680198301,17167680549665,27777890038313,27777891009457,27777935800513,32522935065121,72723460248205,72723460620241,73415750809741,85146173572211] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_99999954912911
  · exact prime_99999939982559
  · exact prime_99999923475967
  · exact prime_99999901867403
  · exact prime_99999884387743
  · exact prime_99999884386201
  · exact prime_99999179454487
  · exact prime_99997854207109
  · exact prime_99997688631149
  · exact prime_99995194125329
  · exact prime_99987417932533
  · exact prime_99980460415289
  · exact prime_99961422825721
  · exact prime_99860420319533
  · exact prime_99307713641093
  · exact prime_99081862207397
  · exact prime_98451995446769
  · exact prime_98451681767273
  · exact prime_95254974103199
  · exact prime_95254974102623
  · exact prime_93442516402111
  · exact prime_87577354124629
  · exact prime_87577354124627
  · exact prime_82832324004413
  · exact prime_82832323653049
  · exact prime_72222114164401
  · exact prime_72222113193257
  · exact prime_72222068402201
  · exact prime_67477069137593
  · exact prime_27276543954509
  · exact prime_27276543582473
  · exact prime_26584253392973
  · exact prime_14853830630503

private def factorTable : Array (Array Nat) := #[
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #[0,0,0,13,0,0,701,0,0,31,0,0,311,0,0,130643,0,0,598369,0,0,23,0,0,607,0,0,23,0,0,2297,0,0,87577354124629,0,0],
  #[0,0,3,0,11,3,0,3,19,0,3,3,0,3,3,0,11,3,0,3,2826917,0,3,3,0,3,3,0,19,3,0,3,1319,0,3,3],
  #[0,0,0,7,0,0,17,0,0,5,0,0,3,0,0,29,0,0,5,0,0,5,0,0,3,0,0,7,0,0,17,0,0,87577354124627,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,7,0,0,3,0,0,3,0,0,3,0,0,5,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,3,0,2203,3,0,3,5,0,3,3,0,3,3,0,114451,3,0,3,4457,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3],
  #[0,0,0,2203,0,0,7,0,0,5,0,0,5,0,0,7,0,0,5,0,0,5,0,0,11,0,0,677,0,0,7,0,0,7,0,0],
  #[0,0,0,19,0,0,197117,0,0,11,0,0,3,0,0,19,0,0,11,0,0,11,0,0,3,0,0,4003939,0,0,99307713641093,0,0,19,0,0],
  #[0,0,7,0,59,5,0,7,17,0,5,17,0,59,7,0,157,7,0,683,5,0,7,7,0,5,7,0,17,17,0,7,95254974103199,0,7,5],
  #[0,0,0,5,0,0,5,0,0,7,0,0,2027257,0,0,7,0,0,7,0,0,99999884387743,0,0,5,0,0,5,0,0,7,0,0,5,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,7,0,0,3,0,0,3,0,0,3,0,0,257,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,43,0,3,5,0,649937,3,0,5,13,0,17,599,0,3,13,0,227,3,0,25763,17,0,5,173,0,3,33967,0,13,3,0,607,5],
  #[0,0,0,3,0,0,3,0,0,3,0,0,5,0,0,3,0,0,3,0,0,3,0,0,11,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,17,0,0,3,0,0,3,0,0,3,0,0,17,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,17,0,5,79,0,5,19,0,19,37,0,5,5,0,5,5,0,17,17,0,1811,5,0,233,5,0,19,259813,0,157,95254974102623,0,5,17],
  #[0,0,0,6733,0,0,19,0,0,1153,0,0,3,0,0,11,0,0,12281,0,0,47,0,0,3,0,0,47,0,0,19,0,0,2693,0,0],
  #[0,0,0,179,0,0,11,0,0,17,0,0,43,0,0,17477,0,0,17,0,0,99999884386201,0,0,11,0,0,17,0,0,23,0,0,9437,0,0],
  #[0,0,11,0,1018987,5,0,17,11,0,5,11,0,19,66821,0,29,41,0,11,5,0,11,19,0,5,17,0,11,11,0,11,11,0,20897,5],
  #[0,0,0,3,0,0,3,0,0,3,0,0,48049,0,0,3,0,0,3,0,0,3,0,0,99997854207109,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,5,0,0,5,0,0,17,0,0,3,0,0,281,0,0,17,0,0,7,0,0,3,0,0,5,0,0,11,0,0,5,0,0],
  #[0,0,3,0,7,3,0,3,19,0,3,3,0,3,3,0,17,3,0,3,7,0,3,3,0,3,3,0,7,3,0,3,37,0,3,3],
  #[0,0,0,3,0,0,3,0,0,3,0,0,71,0,0,3,0,0,3,0,0,3,0,0,40879,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,17,0,0,7,0,0,7,0,0,31,0,0,7,0,0,7,0,0,13,0,0,11,0,0,79,0,0,7,0,0,7,0,0],
  #[0,0,5,0,3,400151,0,19,3,0,31,5,0,468463,79,0,3,399149,0,5,3,0,5,167,0,19,2053,0,3,5,0,5,3,0,53,19759],
  #[0,0,0,5,0,0,5,0,0,7,0,0,6553,0,0,7,0,0,7,0,0,953,0,0,5,0,0,5,0,0,7,0,0,5,0,0],
  #[0,0,0,19,0,0,7,0,0,5,0,0,5,0,0,7,0,0,5,0,0,5,0,0,257,0,0,17477,0,0,7,0,0,7,0,0],
  #[0,0,3,0,7,3,0,3,5,0,3,3,0,3,3,0,11,3,0,3,7,0,3,3,0,3,3,0,5,3,0,3,5,0,3,3],
  #[0,0,0,29,0,0,307,0,0,11,0,0,3,0,0,479,0,0,11,0,0,11,0,0,3,0,0,37,0,0,1374481,0,0,631,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,53,0,0,3,0,0,3,0,0,3,0,0,43,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,3,0,5,3,0,3,727,0,3,3,0,3,3,0,5,3,0,3,11,0,3,3,0,3,3,0,89,3,0,3,1847,0,3,3],
  #[0,0,0,16069,0,0,23,0,0,31,0,0,619,0,0,5,0,0,23,0,0,31,0,0,59,0,0,99961422825721,0,0,5,0,0,181,0,0],
  #[0,0,0,937,0,0,61,0,0,31,0,0,3,0,0,5,0,0,89,0,0,31,0,0,3,0,0,29,0,0,5,0,0,26683,0,0],
  #[0,0,5,0,11,6696853,0,13,5,0,19,5,0,31,11,0,11,31,0,5,99999954912911,0,5,99999179454487,0,101,11,0,5,5,0,5,5,0,11,13],
  #[0,0,0,43,0,0,19,0,0,17,0,0,19,0,0,31,0,0,17,0,0,2011,0,0,19,0,0,17,0,0,19,0,0,29,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,168899,0,0,3,0,0,3,0,0,3,0,0,5,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,1069,0,3,7,0,17,3,0,17,7,0,7,11117,0,3,53,0,7,3,0,60821,19,0,11,17,0,3,7,0,19,3,0,67477069137593,7],
  #[0,0,0,3,0,0,3,0,0,3,0,0,7,0,0,3,0,0,3,0,0,3,0,0,11,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,11,0,0,3,0,0,3,0,0,3,0,0,1926791,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,7,0,167,379,0,7,19,0,7,1093,0,73,7,0,99999939982559,7,0,99999923475967,61,0,7,7,0,7,7,0,19,43,0,7,277,0,7,14853830630503],
  #[0,0,0,5,0,0,5,0,0,99999901867403,0,0,3,0,0,821,0,0,61,0,0,44701,0,0,3,0,0,5,0,0,11,0,0,5,0,0],
  #[0,0,0,41,0,0,7,0,0,7,0,0,383,0,0,7,0,0,7,0,0,479,0,0,99997688631149,0,0,991979,0,0,7,0,0,7,0,0],
  #[0,0,7,0,297113,17,0,7,474241,0,7,19,0,17,7,0,2437697,7,0,479,97,0,7,7,0,7,7,0,151,19,0,7,1543,0,7,829211],
  #[0,0,0,3,0,0,3,0,0,3,0,0,7,0,0,3,0,0,3,0,0,3,0,0,11,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,19,0,0,84247,0,0,5,0,0,3,0,0,19,0,0,5,0,0,5,0,0,3,0,0,1193,0,0,8999,0,0,19,0,0],
  #[0,0,3,0,5,3,0,3,17,0,3,3,0,3,3,0,5,3,0,3,41,0,3,3,0,3,3,0,17,3,0,3,6569,0,3,3],
  #[0,0,0,3,0,0,3,0,0,3,0,0,5,0,0,3,0,0,3,0,0,3,0,0,10993,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,23,0,0,11,0,0,5,0,0,5,0,0,227,0,0,5,0,0,5,0,0,11,0,0,23,0,0,53,0,0,12721,0,0],
  #[0,0,11,0,3,17,0,13,3,0,2089,11,0,17,13,0,3,99995194125329,0,11,3,0,11,17,0,41,99980460415289,0,3,11,0,11,3,0,4813,13],
  #[0,0,0,17,0,0,43,0,0,109,0,0,433,0,0,5,0,0,37,0,0,17,0,0,4420639,0,0,23,0,0,5,0,0,17,0,0],
  #[0,0,0,5,0,0,5,0,0,99987417932533,0,0,17,0,0,167,0,0,61,0,0,13,0,0,5,0,0,5,0,0,11,0,0,5,0,0],
  #[0,0,3,0,173,3,0,3,19,0,3,3,0,3,3,0,17,3,0,3,5,0,3,3,0,3,3,0,13,3,0,3,840479,0,3,3],
  #[0,0,0,7,0,0,19,0,0,47,0,0,3,0,0,5,0,0,16699,0,0,7,0,0,3,0,0,7,0,0,5,0,0,1019,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,5,0,0,3,0,0,3,0,0,3,0,0,11,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,3,0,37,3,0,3,17,0,3,3,0,3,3,0,149,3,0,3,31,0,3,3,0,3,3,0,17,3,0,3,151357,0,3,3],
  #[0,0,0,5,0,0,5,0,0,7,0,0,99860420319533,0,0,7,0,0,7,0,0,61,0,0,5,0,0,5,0,0,7,0,0,5,0,0],
  #[0,0,0,29,0,0,239,0,0,17,0,0,3,0,0,11,0,0,17,0,0,251387,0,0,3,0,0,17,0,0,99081862207397,0,0,147197,0,0],
  #[0,0,7,0,11,97,0,7,19,0,7,13,0,31,7,0,11,7,0,17,17,0,7,7,0,7,7,0,19,67,0,7,1163,0,7,17],
  #[0,0,0,13,0,0,7,0,0,7,0,0,11,0,0,5,0,0,7,0,0,11,0,0,61,0,0,67,0,0,5,0,0,7,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,7,0,0,3,0,0,3,0,0,3,0,0,43,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,29,0,3,98451995446769,0,5,3,0,11,19,0,5,5,0,3,5,0,43,3,0,98451681767273,5,0,19,5,0,3,19,0,53,3,0,5,67],
  #[0,0,0,3,0,0,3,0,0,3,0,0,2213867,0,0,3,0,0,3,0,0,3,0,0,53,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,85793,0,0,3,0,0,3,0,0,3,0,0,103,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,193,0,11,79,0,17,17,0,17,17,0,31,11,0,11,31,0,93442516402111,197,0,281,223,0,17,11,0,17,17,0,192859,6143,0,11,547],
  #[0,0,0,1223,0,0,79,0,0,5,0,0,3,0,0,31,0,0,5,0,0,5,0,0,3,0,0,47,0,0,6143,0,0,2963,0,0],
  #[0,0,0,5,0,0,5,0,0,61,0,0,82832324004413,0,0,82832323653049,0,0,23,0,0,61,0,0,5,0,0,5,0,0,23,0,0,5,0,0],
  #[0,0,5,0,2608943,11,0,12323,5,0,72222114164401,5,0,331,2381,0,72222113193257,317,0,5,72222068402201,0,5,1087,0,11,2137,0,5,5,0,5,5,0,1721,0],
  #[0,0,0,3,0,0,3,0,0,3,0,0,5,0,0,3,0,0,3,0,0,3,0,0,11,0,0,3,0,0,3,0,0,3,0,0],
  #[0,0,0,7,0,0,27276543954509,0,0,11,0,0,3,0,0,27276543582473,0,0,11,0,0,7,0,0,3,0,0,7,0,0,26584253392973,0,0,53,0,0]]

private def smallFactor (s t : Nat) : Nat := ((factorTable[s]?.getD #[])[t]?).getD 0

private def check (s t : Nat) : Bool :=
  let x := tab s + tab t ^ 2
  let p := target-x
  let d := smallFactor s t
  decide (1 < s → 1 < t → x+3 ≤ target →
    (tab s % 2 = 1 ∨ tab t % 2 = 1) → p % 2 = 1 →
    x ∈ primeShifts ∨ (1 < d ∧ d < p ∧ p % d = 0))

private theorem allCells : ∀ s : Fin 69, ∀ t : Fin 36, check s t = true := by decide

/-- Exact original input conditions, with the shift retained as a parameter. -/
def Represented (x : Nat) : Prop :=
  ∃ p s t : Nat, p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧
    (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧ Nat.fib s + Nat.fib t ^ 2 = x ∧ p + x = target

theorem represented_iff (x : Nat) : Represented x ↔ x ∈ primeShifts := by
  constructor
  · rintro ⟨p,s,t,hp,ho,hs,ht,had,he,hN⟩
    have h3 : 3 ≤ p := by
      have two := hp.two_le
      have odd := Nat.odd_iff.mp ho
      omega
    have sb : s < 69 := by
      by_contra! h
      have hbig : target < Nat.fib 69 := by rw [← tableCorrect 69 (by decide)]; decide
      have hle := Nat.fib_mono h
      omega
    have tb : t < 36 := by
      by_contra! h
      have hbig : target < Nat.fib 36 ^ 2 := by rw [← tableCorrect 36 (by decide)]; decide
      have hle := Nat.pow_le_pow_left (Nat.fib_mono h) 2
      omega
    have sf := tableCorrect s (by omega)
    have tf := tableCorrect t (by omega)
    have cc : 1 < s → 1 < t → tab s + tab t ^ 2 + 3 ≤ target →
      (tab s % 2 = 1 ∨ tab t % 2 = 1) → (target - (tab s + tab t ^ 2)) % 2 = 1 →
      tab s + tab t ^ 2 ∈ primeShifts ∨
      (1 < smallFactor s t ∧ smallFactor s t < target - (tab s + tab t ^ 2) ∧
        (target - (tab s + tab t ^ 2)) % smallFactor s t = 0) :=
      of_decide_eq_true (allCells ⟨s,sb⟩ ⟨t,tb⟩)
    have sub : target-x = p := by omega
    rw [sf,tf,he,sub] at cc
    obtain ha | ⟨ha,hb,hc⟩ := cc hs ht (by omega) (had.imp Nat.odd_iff.mp Nat.odd_iff.mp) (Nat.odd_iff.mp ho)
    · exact ha
    · exact ((Nat.prime_def_lt'.mp hp).2 _ (by omega) hb (Nat.dvd_of_mod_eq_zero hc)).elim
  · intro hx
    obtain ⟨row,hr,he⟩ := List.mem_map.mp hx
    have valid := of_decide_eq_true (List.all_eq_true.mp recordsPass row hr)
    rcases row with ⟨y,s,t⟩
    change y=x at he
    subst y
    obtain ⟨hs,sb,ht,tb,had,he,hb,ho⟩ := valid
    change s < 69 at sb
    change t < 36 at tb
    change x+3 ≤ target at hb
    have sf := tableCorrect s (by omega)
    have tf := tableCorrect t (by omega)
    change tab s + tab t ^ 2 = x at he
    change tab s % 2 = 1 ∨ tab t % 2 = 1 at had
    rw [sf,tf] at he had
    exact ⟨target-x,s,t,recordsPrime x hx,Nat.odd_iff.mpr ho,hs,ht,
      had.imp Nat.odd_iff.mpr Nat.odd_iff.mpr,he,by omega⟩

theorem number_of_distinct_shifts : primeShifts.length = 33 ∧ primeShifts.Nodup := by decide

theorem least_shift :
    Represented 49289803 ∧ ∀ x, Represented x → 49289803 ≤ x := by
  refine ⟨(represented_iff _).mpr (by decide),?_⟩
  intro x hx
  have all : primeShifts.all (fun y => decide (49289803 ≤ y)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all x ((represented_iff x).mp hx))

end A154258.Peak
#print axioms A154258.Peak.represented_iff
#print axioms A154258.Peak.least_shift
#print axioms A154258.Peak.number_of_distinct_shifts
