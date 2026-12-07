import Sparse33Part00
import Sparse33Part01
import Sparse33Part02
import Sparse33Part03
import Sparse33Part04
import Sparse33Part05
import Sparse33Part06
import Sparse33Part07
import Sparse33Part08
import Sparse33Part09
import Sparse33Part10
import Sparse33Part11
import Sparse33Part12
import Sparse33Part13
import Sparse33Part14
import Sparse33Part15
import Sparse33Part16
import Sparse33Part17
import Sparse33Part18
import Sparse33Part19
import Sparse33Part20
import Sparse33Part21
import Sparse33Part22
import Sparse33Part23
import Sparse33Part24
import Sparse33Part25
import Sparse33Part26
import Sparse33Part27
import Sparse33Part28
import Sparse33Part29
import Sparse33Part30
import Sparse33Part31

namespace Erdos142Interval90.SparseMidpoint

theorem catalogue {s : Nat → Bool} (free : Free s 33) (large : 19 ≤ (List.range 33).countP s) :
    ∃ word ∈ words33, Known s 33 word := by
  have closed : Closed 0 [] := (close_fork (j := 16) (by decide) (close_fork (j := 15) (by decide) (close_fork (j := 14) (by decide) (close_fork (j := 25) (by decide) (close_fork (j := 12) (by decide) covered00 covered01) (close_fork (j := 23) (by decide) covered02 covered03)) (close_fork (j := 20) (by decide) (close_fork (j := 10) (by decide) covered04 covered05) (close_fork (j := 26) (by decide) covered06 covered07))) (close_fork (j := 11) (by decide) (close_fork (j := 21) (by decide) (close_fork (j := 10) (by decide) covered08 covered09) (close_fork (j := 18) (by decide) covered10 covered11)) (close_fork (j := 13) (by decide) (close_fork (j := 19) (by decide) covered12 covered13) (close_fork (j := 12) (by decide) covered14 covered15)))) (close_fork (j := 14) (by decide) (close_fork (j := 22) (by decide) (close_fork (j := 11) (by decide) (close_fork (j := 24) (by decide) covered16 covered17) (close_fork (j := 21) (by decide) covered18 covered19)) (close_fork (j := 19) (by decide) (close_fork (j := 20) (by decide) covered20 covered21) (close_fork (j := 20) (by decide) covered22 covered23))) (close_fork (j := 18) (by decide) (close_fork (j := 10) (by decide) (close_fork (j := 15) (by decide) covered24 covered25) (close_fork (j := 13) (by decide) covered26 covered27)) (close_fork (j := 15) (by decide) (close_fork (j := 10) (by decide) covered28 covered29) (close_fork (j := 22) (by decide) covered30 covered31)))))
  exact closed s free large (by intro i bad; simp at bad) (by simp)

#print axioms catalogue
end Erdos142Interval90.SparseMidpoint
