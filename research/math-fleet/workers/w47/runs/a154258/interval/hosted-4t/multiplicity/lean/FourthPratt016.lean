import KernelPratt
import FourthPratt001
import FourthPratt003
import FourthPratt015
import FourthPratt005
import FourthPratt009
import FourthPratt010
import FourthPratt008
import FourthPratt007
import FourthPratt002

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999999406857 : Nat.Prime 2999999406857 := by
  apply prime_of_checked 2999999406857 3 [2,2,2,19,89,221762227] (by decide +kernel)
  · exact power_one [false,false,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999999406857)^((2999999406857-1)/2)≠1 := power_ne_one [false,false,true,false,false,false,false,true,true,false,false,false,true,false,false,false,true,true,false,false,true,true,true,true,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 2999999406857)^((2999999406857-1)/19)≠1 := power_ne_one [false,false,false,true,true,false,true,true,true,false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (3 : ZMod 2999999406857)^((2999999406857-1)/89)≠1 := power_ne_one [false,false,false,true,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,false,false,true,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h221762227 : (3 : ZMod 2999999406857)^((2999999406857-1)/221762227)≠1 := power_ne_one [false,false,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_89,h89,prime_221762227,h221762227,True.intro⟩

theorem prime_267037 : Nat.Prime 267037 := by
  apply prime_of_checked 267037 2 [2,2,3,7,11,17,17] (by decide +kernel)
  · exact power_one [false,false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 267037)^((267037-1)/2)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 267037)^((267037-1)/3)≠1 := power_ne_one [false,false,true,false,true,true,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 267037)^((267037-1)/7)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 267037)^((267037-1)/11)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 267037)^((267037-1)/17)≠1 := power_ne_one [false,false,true,true,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_11,h11,prime_17,h17,prime_17,h17,True.intro⟩

theorem prime_2999975905397 : Nat.Prime 2999975905397 := by
  apply prime_of_checked 2999975905397 2 [2,2,59,181,263,267037] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999975905397)^((2999975905397-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,false,true,false,false,false,true,true,true,true,true,true,true,true,false,false,false,true,true,true,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (2 : ZMod 2999975905397)^((2999975905397-1)/59)≠1 := power_ne_one [false,false,true,true,true,false,false,false,false,true,true,false,false,true,true,false,false,false,false,true,true,true,false,true,false,true,true,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h181 : (2 : ZMod 2999975905397)^((2999975905397-1)/181)≠1 := power_ne_one [false,false,true,false,false,true,false,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (2 : ZMod 2999975905397)^((2999975905397-1)/263)≠1 := power_ne_one [false,false,true,true,false,true,true,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h267037 : (2 : ZMod 2999975905397)^((2999975905397-1)/267037)≠1 := power_ne_one [false,false,true,false,false,false,false,false,false,false,true,true,false,true,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_59,h59,prime_181,h181,prime_263,h263,prime_267037,h267037,True.intro⟩

theorem prime_95107 : Nat.Prime 95107 := by
  apply prime_of_checked 95107 5 [2,3,11,11,131] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 95107)^((95107-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 95107)^((95107-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 95107)^((95107-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (5 : ZMod 95107)^((95107-1)/131)≠1 := power_ne_one [false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_11,h11,prime_131,h131,True.intro⟩

theorem prime_16427 : Nat.Prime 16427 := by
  apply prime_of_checked 16427 2 [2,43,191] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 16427)^((16427-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h43 : (2 : ZMod 16427)^((16427-1)/43)≠1 := power_ne_one [false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (2 : ZMod 16427)^((16427-1)/191)≠1 := power_ne_one [false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_43,h43,prime_191,h191,True.intro⟩

theorem prime_1314161 : Nat.Prime 1314161 := by
  apply prime_of_checked 1314161 3 [2,2,2,2,5,16427] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 1314161)^((1314161-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 1314161)^((1314161-1)/5)≠1 := power_ne_one [false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h16427 : (3 : ZMod 1314161)^((1314161-1)/16427)≠1 := power_ne_one [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_16427,h16427,True.intro⟩

theorem prime_7884967 : Nat.Prime 7884967 := by
  apply prime_of_checked 7884967 5 [2,3,1314161] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 7884967)^((7884967-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 7884967)^((7884967-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1314161 : (5 : ZMod 7884967)^((7884967-1)/1314161)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_1314161,h1314161,True.intro⟩

theorem prime_2999662225877 : Nat.Prime 2999662225877 := by
  apply prime_of_checked 2999662225877 2 [2,2,95107,7884967] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999662225877)^((2999662225877-1)/2)≠1 := power_ne_one [false,true,false,true,false,true,true,true,false,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h95107 : (2 : ZMod 2999662225877)^((2999662225877-1)/95107)≠1 := power_ne_one [false,false,true,true,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7884967 : (2 : ZMod 2999662225877)^((2999662225877-1)/7884967)≠1 := power_ne_one [false,false,true,true,false,false,false,false,false,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_95107,h95107,prime_7884967,h7884967,True.intro⟩

theorem prime_12277 : Nat.Prime 12277 := by
  apply prime_of_checked 12277 2 [2,2,3,3,11,31] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 12277)^((12277-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12277)^((12277-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 12277)^((12277-1)/11)≠1 := power_ne_one [false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (2 : ZMod 12277)^((12277-1)/31)≠1 := power_ne_one [false,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3,h3,prime_11,h11,prime_31,h31,True.intro⟩

theorem prime_56547863 : Nat.Prime 56547863 := by
  apply prime_of_checked 56547863 5 [2,7,7,47,12277] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 56547863)^((56547863-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,false,false,true,false,true,true,false,true,true,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 56547863)^((56547863-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (5 : ZMod 56547863)^((56547863-1)/47)≠1 := power_ne_one [false,true,false,true,false,false,true,true,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12277 : (5 : ZMod 56547863)^((56547863-1)/12277)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_7,h7,prime_47,h47,prime_12277,h12277,True.intro⟩

theorem prime_5767882027 : Nat.Prime 5767882027 := by
  apply prime_of_checked 5767882027 3 [2,3,17,56547863] (by decide +kernel)
  · exact power_one [false,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 5767882027)^((5767882027-1)/2)≠1 := power_ne_one [true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 5767882027)^((5767882027-1)/3)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,true,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 5767882027)^((5767882027-1)/17)≠1 := power_ne_one [false,true,false,true,false,false,false,true,false,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h56547863 : (3 : ZMod 5767882027)^((5767882027-1)/56547863)≠1 := power_ne_one [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_17,h17,prime_56547863,h56547863,True.intro⟩

theorem prime_2999298654041 : Nat.Prime 2999298654041 := by
  apply prime_of_checked 2999298654041 3 [2,2,2,5,13,5767882027] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999298654041)^((2999298654041-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 2999298654041)^((2999298654041-1)/5)≠1 := power_ne_one [false,false,false,true,true,true,true,false,true,false,false,true,true,false,false,false,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 2999298654041)^((2999298654041-1)/13)≠1 := power_ne_one [false,false,false,true,true,true,false,true,false,true,true,true,false,false,true,true,true,true,false,false,true,true,false,true,true,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5767882027 : (3 : ZMod 2999298654041)^((2999298654041-1)/5767882027)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_5,h5,prime_13,h13,prime_5767882027,h5767882027,True.intro⟩

theorem prime_967 : Nat.Prime 967 := by
  decide +kernel

theorem prime_6200923 : Nat.Prime 6200923 := by
  apply prime_of_checked 6200923 5 [2,3,7,13,41,277] (by decide +kernel)
  · exact power_one [false,true,false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 6200923)^((6200923-1)/2)≠1 := power_ne_one [true,false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 6200923)^((6200923-1)/3)≠1 := power_ne_one [false,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 6200923)^((6200923-1)/7)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (5 : ZMod 6200923)^((6200923-1)/13)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 6200923)^((6200923-1)/41)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h277 : (5 : ZMod 6200923)^((6200923-1)/277)≠1 := power_ne_one [false,true,false,false,true,true,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_13,h13,prime_41,h41,prime_277,h277,True.intro⟩

theorem prime_59962925411 : Nat.Prime 59962925411 := by
  apply prime_of_checked 59962925411 2 [2,5,967,6200923] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 59962925411)^((59962925411-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 59962925411)^((59962925411-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h967 : (2 : ZMod 59962925411)^((59962925411-1)/967)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6200923 : (2 : ZMod 59962925411)^((59962925411-1)/6200923)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_967,h967,prime_6200923,h6200923,True.intro⟩

theorem prime_2998146270551 : Nat.Prime 2998146270551 := by
  apply prime_of_checked 2998146270551 11 [2,5,5,59962925411] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2998146270551)^((2998146270551-1)/2)≠1 := power_ne_one [true,true,false,true,false,true,false,true,false,true,false,false,false,false,true,true,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 2998146270551)^((2998146270551-1)/5)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h59962925411 : (11 : ZMod 2998146270551)^((2998146270551-1)/59962925411)≠1 := power_ne_one [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5,h5,prime_59962925411,h59962925411,True.intro⟩

theorem prime_6427 : Nat.Prime 6427 := by
  decide +kernel

theorem prime_19993 : Nat.Prime 19993 := by
  apply prime_of_checked 19993 10 [2,2,2,3,7,7,17] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 19993)^((19993-1)/2)≠1 := power_ne_one [false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 19993)^((19993-1)/3)≠1 := power_ne_one [false,false,false,true,false,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (10 : ZMod 19993)^((19993-1)/7)≠1 := power_ne_one [false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (10 : ZMod 19993)^((19993-1)/17)≠1 := power_ne_one [false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_17,h17,True.intro⟩

theorem prime_79973 : Nat.Prime 79973 := by
  apply prime_of_checked 79973 2 [2,2,19993] (by decide +kernel)
  · exact power_one [false,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 79973)^((79973-1)/2)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19993 : (2 : ZMod 79973)^((79973-1)/19993)≠1 := power_ne_one [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_19993,h19993,True.intro⟩

theorem prime_479839 : Nat.Prime 479839 := by
  apply prime_of_checked 479839 6 [2,3,79973] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (6 : ZMod 479839)^((479839-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,false,false,true,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 479839)^((479839-1)/3)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79973 : (6 : ZMod 479839)^((479839-1)/79973)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_79973,h79973,True.intro⟩

theorem prime_67846355567 : Nat.Prime 67846355567 := by
  apply prime_of_checked 67846355567 5 [2,11,6427,479839] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 67846355567)^((67846355567-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 67846355567)^((67846355567-1)/11)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,true,false,false,false,false,true,false,true,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6427 : (5 : ZMod 67846355567)^((67846355567-1)/6427)≠1 := power_ne_one [false,true,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h479839 : (5 : ZMod 67846355567)^((67846355567-1)/479839)≠1 := power_ne_one [false,true,false,false,true,false,true,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_6427,h6427,prime_479839,h479839,True.intro⟩

theorem prime_2985239644949 : Nat.Prime 2985239644949 := by
  apply prime_of_checked 2985239644949 2 [2,2,11,67846355567] (by decide +kernel)
  · exact power_one [false,false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2985239644949)^((2985239644949-1)/2)≠1 := power_ne_one [false,true,false,true,false,false,false,true,true,false,true,false,false,false,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,false,false,true,true,true,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 2985239644949)^((2985239644949-1)/11)≠1 := power_ne_one [false,false,true,true,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h67846355567 : (2 : ZMod 2985239644949)^((2985239644949-1)/67846355567)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_67846355567,h67846355567,True.intro⟩

theorem prime_563 : Nat.Prime 563 := by
  decide +kernel

theorem prime_9094703 : Nat.Prime 9094703 := by
  apply prime_of_checked 9094703 5 [2,41,197,563] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 9094703)^((9094703-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 9094703)^((9094703-1)/41)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h197 : (5 : ZMod 9094703)^((9094703-1)/197)≠1 := power_ne_one [false,true,true,false,true,false,true,false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (5 : ZMod 9094703)^((9094703-1)/563)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_41,h41,prime_197,h197,prime_563,h563,True.intro⟩

theorem prime_184167735751 : Nat.Prime 184167735751 := by
  apply prime_of_checked 184167735751 3 [2,3,3,3,3,5,5,5,9094703] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 184167735751)^((184167735751-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 184167735751)^((184167735751-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,true,false,true,true,false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 184167735751)^((184167735751-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,false,true,true,true,false,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9094703 : (3 : ZMod 184167735751)^((184167735751-1)/9094703)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_5,h5,prime_5,h5,prime_9094703,h9094703,True.intro⟩

theorem prime_2946683772017 : Nat.Prime 2946683772017 := by
  apply prime_of_checked 2946683772017 3 [2,2,2,2,184167735751] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683772017)^((2946683772017-1)/2)≠1 := power_ne_one [false,false,false,true,true,true,false,false,false,true,true,true,false,false,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h184167735751 : (3 : ZMod 2946683772017)^((2946683772017-1)/184167735751)≠1 := power_ne_one [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_184167735751,h184167735751,True.intro⟩

theorem prime_623279 : Nat.Prime 623279 := by
  apply prime_of_checked 623279 13 [2,179,1741] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (13 : ZMod 623279)^((623279-1)/2)≠1 := power_ne_one [true,true,true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (13 : ZMod 623279)^((623279-1)/179)≠1 := power_ne_one [false,true,false,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1741 : (13 : ZMod 623279)^((623279-1)/1741)≠1 := power_ne_one [false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_179,h179,prime_1741,h1741,True.intro⟩

theorem prime_138367939 : Nat.Prime 138367939 := by
  apply prime_of_checked 138367939 2 [2,3,37,623279] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 138367939)^((138367939-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 138367939)^((138367939-1)/3)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 138367939)^((138367939-1)/37)≠1 := power_ne_one [false,true,false,true,true,false,false,false,false,false,false,false,true,false,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h623279 : (2 : ZMod 138367939)^((138367939-1)/623279)≠1 := power_ne_one [false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_37,h37,prime_623279,h623279,True.intro⟩

theorem prime_3044094659 : Nat.Prime 3044094659 := by
  apply prime_of_checked 3044094659 2 [2,11,138367939] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 3044094659)^((3044094659-1)/2)≠1 := power_ne_one [true,false,false,false,false,true,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 3044094659)^((3044094659-1)/11)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h138367939 : (2 : ZMod 3044094659)^((3044094659-1)/138367939)≠1 := power_ne_one [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_11,h11,prime_138367939,h138367939,True.intro⟩

theorem prime_2946683629913 : Nat.Prime 2946683629913 := by
  apply prime_of_checked 2946683629913 3 [2,2,2,11,11,3044094659] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2946683629913)^((2946683629913-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,false,true,false,false,false,true,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 2946683629913)^((2946683629913-1)/11)≠1 := power_ne_one [false,false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3044094659 : (3 : ZMod 2946683629913)^((2946683629913-1)/3044094659)≠1 := power_ne_one [false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_11,h11,prime_11,h11,prime_3044094659,h3044094659,True.intro⟩

theorem prime_4489549 : Nat.Prime 4489549 := by
  apply prime_of_checked 4489549 2 [2,2,3,7,19,29,97] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4489549)^((4489549-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 4489549)^((4489549-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 4489549)^((4489549-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,false,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 4489549)^((4489549-1)/19)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 4489549)^((4489549-1)/29)≠1 := power_ne_one [false,false,true,true,true,true,false,true,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (2 : ZMod 4489549)^((4489549-1)/97)≠1 := power_ne_one [false,false,true,true,false,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_19,h19,prime_29,h29,prime_97,h97,True.intro⟩

theorem prime_44895491 : Nat.Prime 44895491 := by
  apply prime_of_checked 44895491 2 [2,5,4489549] (by decide +kernel)
  · exact power_one [false,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 44895491)^((44895491-1)/2)≠1 := power_ne_one [true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 44895491)^((44895491-1)/5)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,false,false,false,false,false,false,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h4489549 : (2 : ZMod 44895491)^((44895491-1)/4489549)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_4489549,h4489549,True.intro⟩

theorem prime_269372947 : Nat.Prime 269372947 := by
  apply prime_of_checked 269372947 2 [2,3,44895491] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 269372947)^((269372947-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 269372947)^((269372947-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h44895491 : (2 : ZMod 269372947)^((269372947-1)/44895491)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_44895491,h44895491,True.intro⟩

end A154258.FourthWindowPrimes
