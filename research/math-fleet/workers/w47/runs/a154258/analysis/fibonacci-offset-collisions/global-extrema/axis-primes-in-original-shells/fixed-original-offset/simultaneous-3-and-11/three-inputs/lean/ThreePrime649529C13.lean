import Mathlib
import ThreePrime649529C12
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime649529
open A154258.KernelPratt

theorem prime421886936753 : Nat.Prime 421886936753 := by
  apply prime_of_checked 421886936753 3 [2,2,2,2,26367933547] (by decide +kernel)
  · exact @power_one 421886936753 3 (421886936753-1) [false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421886936753)^((421886936753-1)/2) ≠ 1 :=
      @power_ne_one 421886936753 3 ((421886936753-1)/2) [false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,true,true,false,true,false,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26367933547 : (3 : ZMod 421886936753)^((421886936753-1)/26367933547) ≠ 1 :=
      @power_ne_one 421886936753 3 ((421886936753-1)/26367933547) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime26367933547,h26367933547,True.intro⟩

theorem prime421887428359 : Nat.Prime 421887428359 := by
  apply prime_of_checked 421887428359 3 [2,3,11,6392233763] (by decide +kernel)
  · exact @power_one 421887428359 3 (421887428359-1) [false,true,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887428359)^((421887428359-1)/2) ≠ 1 :=
      @power_ne_one 421887428359 3 ((421887428359-1)/2) [true,true,false,false,false,false,false,true,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421887428359)^((421887428359-1)/3) ≠ 1 :=
      @power_ne_one 421887428359 3 ((421887428359-1)/3) [false,true,false,false,false,false,false,false,true,false,true,true,false,true,true,false,false,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 421887428359)^((421887428359-1)/11) ≠ 1 :=
      @power_ne_one 421887428359 3 ((421887428359-1)/11) [false,true,false,false,true,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6392233763 : (3 : ZMod 421887428359)^((421887428359-1)/6392233763) ≠ 1 :=
      @power_ne_one 421887428359 3 ((421887428359-1)/6392233763) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime6392233763,h6392233763,True.intro⟩

theorem prime421887545587 : Nat.Prime 421887545587 := by
  apply prime_of_checked 421887545587 2 [2,3,3,13,1987,907367] (by decide +kernel)
  · exact @power_one 421887545587 2 (421887545587-1) [false,true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887545587)^((421887545587-1)/2) ≠ 1 :=
      @power_ne_one 421887545587 2 ((421887545587-1)/2) [true,false,false,true,true,true,true,false,false,false,false,true,false,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421887545587)^((421887545587-1)/3) ≠ 1 :=
      @power_ne_one 421887545587 2 ((421887545587-1)/3) [false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 421887545587)^((421887545587-1)/13) ≠ 1 :=
      @power_ne_one 421887545587 2 ((421887545587-1)/13) [false,true,false,true,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,false,true,false,true,false,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1987 : (2 : ZMod 421887545587)^((421887545587-1)/1987) ≠ 1 :=
      @power_ne_one 421887545587 2 ((421887545587-1)/1987) [false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,true,true,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h907367 : (2 : ZMod 421887545587)^((421887545587-1)/907367) ≠ 1 :=
      @power_ne_one 421887545587 2 ((421887545587-1)/907367) [false,true,true,true,true,true,false,false,false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime13,h13,prime1987,h1987,prime907367,h907367,True.intro⟩

theorem prime421887549697 : Nat.Prime 421887549697 := by
  apply prime_of_checked 421887549697 7 [2,2,2,2,2,2,2,2,3,17,37,873343] (by decide +kernel)
  · exact @power_one 421887549697 7 (421887549697-1) [false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 421887549697)^((421887549697-1)/2) ≠ 1 :=
      @power_ne_one 421887549697 7 ((421887549697-1)/2) [false,false,false,false,false,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 421887549697)^((421887549697-1)/3) ≠ 1 :=
      @power_ne_one 421887549697 7 ((421887549697-1)/3) [false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 421887549697)^((421887549697-1)/17) ≠ 1 :=
      @power_ne_one 421887549697 7 ((421887549697-1)/17) [false,false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (7 : ZMod 421887549697)^((421887549697-1)/37) ≠ 1 :=
      @power_ne_one 421887549697 7 ((421887549697-1)/37) [false,false,false,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h873343 : (7 : ZMod 421887549697)^((421887549697-1)/873343) ≠ 1 :=
      @power_ne_one 421887549697 7 ((421887549697-1)/873343) [false,false,false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime37,h37,prime873343,h873343,True.intro⟩

theorem prime421887583297 : Nat.Prime 421887583297 := by
  apply prime_of_checked 421887583297 5 [2,2,2,2,2,2,3,3,3,41,5954827] (by decide +kernel)
  · exact @power_one 421887583297 5 (421887583297-1) [false,false,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421887583297)^((421887583297-1)/2) ≠ 1 :=
      @power_ne_one 421887583297 5 ((421887583297-1)/2) [false,false,false,false,false,true,false,false,false,true,false,false,true,false,true,true,false,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421887583297)^((421887583297-1)/3) ≠ 1 :=
      @power_ne_one 421887583297 5 ((421887583297-1)/3) [false,false,false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (5 : ZMod 421887583297)^((421887583297-1)/41) ≠ 1 :=
      @power_ne_one 421887583297 5 ((421887583297-1)/41) [false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5954827 : (5 : ZMod 421887583297)^((421887583297-1)/5954827) ≠ 1 :=
      @power_ne_one 421887583297 5 ((421887583297-1)/5954827) [false,false,false,false,false,false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime41,h41,prime5954827,h5954827,True.intro⟩

theorem prime421887725009 : Nat.Prime 421887725009 := by
  apply prime_of_checked 421887725009 3 [2,2,2,2,26367982813] (by decide +kernel)
  · exact @power_one 421887725009 3 (421887725009-1) [false,false,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887725009)^((421887725009-1)/2) ≠ 1 :=
      @power_ne_one 421887725009 3 ((421887725009-1)/2) [false,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26367982813 : (3 : ZMod 421887725009)^((421887725009-1)/26367982813) ≠ 1 :=
      @power_ne_one 421887725009 3 ((421887725009-1)/26367982813) [false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime26367982813,h26367982813,True.intro⟩

theorem prime421887725449 : Nat.Prime 421887725449 := by
  apply prime_of_checked 421887725449 17 [2,2,2,3,7,47,2131,25073] (by decide +kernel)
  · exact @power_one 421887725449 17 (421887725449-1) [false,false,false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 421887725449)^((421887725449-1)/2) ≠ 1 :=
      @power_ne_one 421887725449 17 ((421887725449-1)/2) [false,false,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 421887725449)^((421887725449-1)/3) ≠ 1 :=
      @power_ne_one 421887725449 17 ((421887725449-1)/3) [false,false,false,true,true,false,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 421887725449)^((421887725449-1)/7) ≠ 1 :=
      @power_ne_one 421887725449 17 ((421887725449-1)/7) [false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (17 : ZMod 421887725449)^((421887725449-1)/47) ≠ 1 :=
      @power_ne_one 421887725449 17 ((421887725449-1)/47) [false,false,false,true,true,true,true,true,false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2131 : (17 : ZMod 421887725449)^((421887725449-1)/2131) ≠ 1 :=
      @power_ne_one 421887725449 17 ((421887725449-1)/2131) [false,false,false,true,true,false,true,false,true,false,false,false,false,true,true,true,false,false,true,true,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h25073 : (17 : ZMod 421887725449)^((421887725449-1)/25073) ≠ 1 :=
      @power_ne_one 421887725449 17 ((421887725449-1)/25073) [false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime47,h47,prime2131,h2131,prime25073,h25073,True.intro⟩

theorem prime421887779129 : Nat.Prime 421887779129 := by
  apply prime_of_checked 421887779129 3 [2,2,2,17,53,1877,31183] (by decide +kernel)
  · exact @power_one 421887779129 3 (421887779129-1) [false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887779129)^((421887779129-1)/2) ≠ 1 :=
      @power_ne_one 421887779129 3 ((421887779129-1)/2) [false,false,true,true,true,false,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 421887779129)^((421887779129-1)/17) ≠ 1 :=
      @power_ne_one 421887779129 3 ((421887779129-1)/17) [false,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 421887779129)^((421887779129-1)/53) ≠ 1 :=
      @power_ne_one 421887779129 3 ((421887779129-1)/53) [false,false,false,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1877 : (3 : ZMod 421887779129)^((421887779129-1)/1877) ≠ 1 :=
      @power_ne_one 421887779129 3 ((421887779129-1)/1877) [false,false,false,true,true,false,true,false,false,false,true,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31183 : (3 : ZMod 421887779129)^((421887779129-1)/31183) ≠ 1 :=
      @power_ne_one 421887779129 3 ((421887779129-1)/31183) [false,false,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime17,h17,prime53,h53,prime1877,h1877,prime31183,h31183,True.intro⟩

theorem prime421887800447 : Nat.Prime 421887800447 := by
  apply prime_of_checked 421887800447 5 [2,7,17,29863,59359] (by decide +kernel)
  · exact @power_one 421887800447 5 (421887800447-1) [false,true,true,true,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421887800447)^((421887800447-1)/2) ≠ 1 :=
      @power_ne_one 421887800447 5 ((421887800447-1)/2) [true,true,true,true,true,true,false,false,false,true,false,true,true,true,true,false,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 421887800447)^((421887800447-1)/7) ≠ 1 :=
      @power_ne_one 421887800447 5 ((421887800447-1)/7) [false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 421887800447)^((421887800447-1)/17) ≠ 1 :=
      @power_ne_one 421887800447 5 ((421887800447-1)/17) [false,true,true,true,true,false,false,true,false,true,false,true,false,false,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29863 : (5 : ZMod 421887800447)^((421887800447-1)/29863) ≠ 1 :=
      @power_ne_one 421887800447 5 ((421887800447-1)/29863) [false,true,false,false,true,false,true,false,true,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h59359 : (5 : ZMod 421887800447)^((421887800447-1)/59359) ≠ 1 :=
      @power_ne_one 421887800447 5 ((421887800447-1)/59359) [false,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime17,h17,prime29863,h29863,prime59359,h59359,True.intro⟩

theorem prime421887846763 : Nat.Prime 421887846763 := by
  apply prime_of_checked 421887846763 3 [2,3,3,3,41,190554583] (by decide +kernel)
  · exact @power_one 421887846763 3 (421887846763-1) [false,true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887846763)^((421887846763-1)/2) ≠ 1 :=
      @power_ne_one 421887846763 3 ((421887846763-1)/2) [true,false,true,false,true,true,false,true,false,false,true,false,true,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421887846763)^((421887846763-1)/3) ≠ 1 :=
      @power_ne_one 421887846763 3 ((421887846763-1)/3) [false,true,true,true,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 421887846763)^((421887846763-1)/41) ≠ 1 :=
      @power_ne_one 421887846763 3 ((421887846763-1)/41) [false,true,false,true,true,false,true,false,true,true,false,false,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h190554583 : (3 : ZMod 421887846763)^((421887846763-1)/190554583) ≠ 1 :=
      @power_ne_one 421887846763 3 ((421887846763-1)/190554583) [false,true,true,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime41,h41,prime190554583,h190554583,True.intro⟩

theorem prime421887856609 : Nat.Prime 421887856609 := by
  apply prime_of_checked 421887856609 11 [2,2,2,2,2,3,3,19,797,96737] (by decide +kernel)
  · exact @power_one 421887856609 11 (421887856609-1) [false,false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 421887856609)^((421887856609-1)/2) ≠ 1 :=
      @power_ne_one 421887856609 11 ((421887856609-1)/2) [false,false,false,false,true,true,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 421887856609)^((421887856609-1)/3) ≠ 1 :=
      @power_ne_one 421887856609 11 ((421887856609-1)/3) [false,false,false,false,false,true,false,true,false,true,false,true,true,false,false,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 421887856609)^((421887856609-1)/19) ≠ 1 :=
      @power_ne_one 421887856609 11 ((421887856609-1)/19) [false,false,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h797 : (11 : ZMod 421887856609)^((421887856609-1)/797) ≠ 1 :=
      @power_ne_one 421887856609 11 ((421887856609-1)/797) [false,false,false,false,false,true,true,false,true,false,false,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h96737 : (11 : ZMod 421887856609)^((421887856609-1)/96737) ≠ 1 :=
      @power_ne_one 421887856609 11 ((421887856609-1)/96737) [false,false,false,false,false,true,true,true,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime19,h19,prime797,h797,prime96737,h96737,True.intro⟩

theorem prime421887867521 : Nat.Prime 421887867521 := by
  apply prime_of_checked 421887867521 6 [2,2,2,2,2,2,2,5,7,7,1721,7817] (by decide +kernel)
  · exact @power_one 421887867521 6 (421887867521-1) [false,false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 421887867521)^((421887867521-1)/2) ≠ 1 :=
      @power_ne_one 421887867521 6 ((421887867521-1)/2) [false,false,false,false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 421887867521)^((421887867521-1)/5) ≠ 1 :=
      @power_ne_one 421887867521 6 ((421887867521-1)/5) [false,false,false,false,false,false,false,true,false,false,false,true,true,false,false,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (6 : ZMod 421887867521)^((421887867521-1)/7) ≠ 1 :=
      @power_ne_one 421887867521 6 ((421887867521-1)/7) [false,false,false,false,false,false,false,true,true,false,false,false,true,false,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1721 : (6 : ZMod 421887867521)^((421887867521-1)/1721) ≠ 1 :=
      @power_ne_one 421887867521 6 ((421887867521-1)/1721) [false,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,true,true,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7817 : (6 : ZMod 421887867521)^((421887867521-1)/7817) ≠ 1 :=
      @power_ne_one 421887867521 6 ((421887867521-1)/7817) [false,false,false,false,false,false,false,true,false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime7,h7,prime7,h7,prime1721,h1721,prime7817,h7817,True.intro⟩

theorem prime421887875483 : Nat.Prime 421887875483 := by
  apply prime_of_checked 421887875483 2 [2,53,409,9731233] (by decide +kernel)
  · exact @power_one 421887875483 2 (421887875483-1) [false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887875483)^((421887875483-1)/2) ≠ 1 :=
      @power_ne_one 421887875483 2 ((421887875483-1)/2) [true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (2 : ZMod 421887875483)^((421887875483-1)/53) ≠ 1 :=
      @power_ne_one 421887875483 2 ((421887875483-1)/53) [false,true,false,false,true,true,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h409 : (2 : ZMod 421887875483)^((421887875483-1)/409) ≠ 1 :=
      @power_ne_one 421887875483 2 ((421887875483-1)/409) [false,true,false,true,false,true,false,true,false,true,false,true,true,false,false,true,true,true,false,true,true,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9731233 : (2 : ZMod 421887875483)^((421887875483-1)/9731233) ≠ 1 :=
      @power_ne_one 421887875483 2 ((421887875483-1)/9731233) [false,true,false,true,true,false,true,false,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime53,h53,prime409,h409,prime9731233,h9731233,True.intro⟩

theorem prime421887892039 : Nat.Prime 421887892039 := by
  apply prime_of_checked 421887892039 3 [2,3,5711,12312143] (by decide +kernel)
  · exact @power_one 421887892039 3 (421887892039-1) [false,true,true,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887892039)^((421887892039-1)/2) ≠ 1 :=
      @power_ne_one 421887892039 3 ((421887892039-1)/2) [true,true,false,false,false,true,false,false,true,false,true,true,false,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421887892039)^((421887892039-1)/3) ≠ 1 :=
      @power_ne_one 421887892039 3 ((421887892039-1)/3) [false,true,false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5711 : (3 : ZMod 421887892039)^((421887892039-1)/5711) ≠ 1 :=
      @power_ne_one 421887892039 3 ((421887892039-1)/5711) [false,true,false,true,true,false,true,true,true,false,true,false,true,true,false,false,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h12312143 : (3 : ZMod 421887892039)^((421887892039-1)/12312143) ≠ 1 :=
      @power_ne_one 421887892039 3 ((421887892039-1)/12312143) [false,true,false,true,true,false,true,true,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5711,h5711,prime12312143,h12312143,True.intro⟩

theorem prime421887900883 : Nat.Prime 421887900883 := by
  apply prime_of_checked 421887900883 2 [2,3,7,17,41,14411693] (by decide +kernel)
  · exact @power_one 421887900883 2 (421887900883-1) [false,true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887900883)^((421887900883-1)/2) ≠ 1 :=
      @power_ne_one 421887900883 2 ((421887900883-1)/2) [true,false,false,true,false,true,true,false,false,true,true,true,true,true,false,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421887900883)^((421887900883-1)/3) ≠ 1 :=
      @power_ne_one 421887900883 2 ((421887900883-1)/3) [false,true,true,false,false,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 421887900883)^((421887900883-1)/7) ≠ 1 :=
      @power_ne_one 421887900883 2 ((421887900883-1)/7) [false,true,true,true,true,false,false,false,false,false,true,false,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 421887900883)^((421887900883-1)/17) ≠ 1 :=
      @power_ne_one 421887900883 2 ((421887900883-1)/17) [false,true,false,false,true,true,false,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 421887900883)^((421887900883-1)/41) ≠ 1 :=
      @power_ne_one 421887900883 2 ((421887900883-1)/41) [false,true,false,false,false,false,false,true,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14411693 : (2 : ZMod 421887900883)^((421887900883-1)/14411693) ≠ 1 :=
      @power_ne_one 421887900883 2 ((421887900883-1)/14411693) [false,true,false,true,true,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime17,h17,prime41,h41,prime14411693,h14411693,True.intro⟩

theorem prime421887902977 : Nat.Prime 421887902977 := by
  apply prime_of_checked 421887902977 5 [2,2,2,2,2,2,2,2,3,3,3,613,99571] (by decide +kernel)
  · exact @power_one 421887902977 5 (421887902977-1) [false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421887902977)^((421887902977-1)/2) ≠ 1 :=
      @power_ne_one 421887902977 5 ((421887902977-1)/2) [false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421887902977)^((421887902977-1)/3) ≠ 1 :=
      @power_ne_one 421887902977 5 ((421887902977-1)/3) [false,false,false,false,false,false,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h613 : (5 : ZMod 421887902977)^((421887902977-1)/613) ≠ 1 :=
      @power_ne_one 421887902977 5 ((421887902977-1)/613) [false,false,false,false,false,false,false,false,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h99571 : (5 : ZMod 421887902977)^((421887902977-1)/99571) ≠ 1 :=
      @power_ne_one 421887902977 5 ((421887902977-1)/99571) [false,false,false,false,false,false,false,false,true,true,true,false,false,true,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime613,h613,prime99571,h99571,True.intro⟩

theorem prime421887910481 : Nat.Prime 421887910481 := by
  apply prime_of_checked 421887910481 3 [2,2,2,2,5,5273598881] (by decide +kernel)
  · exact @power_one 421887910481 3 (421887910481-1) [false,false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887910481)^((421887910481-1)/2) ≠ 1 :=
      @power_ne_one 421887910481 3 ((421887910481-1)/2) [false,false,false,true,false,true,false,false,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 421887910481)^((421887910481-1)/5) ≠ 1 :=
      @power_ne_one 421887910481 3 ((421887910481-1)/5) [false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5273598881 : (3 : ZMod 421887910481)^((421887910481-1)/5273598881) ≠ 1 :=
      @power_ne_one 421887910481 3 ((421887910481-1)/5273598881) [false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5273598881,h5273598881,True.intro⟩

theorem prime421887910729 : Nat.Prime 421887910729 := by
  apply prime_of_checked 421887910729 11 [2,2,2,3,131011,134177] (by decide +kernel)
  · exact @power_one 421887910729 11 (421887910729-1) [false,false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 421887910729)^((421887910729-1)/2) ≠ 1 :=
      @power_ne_one 421887910729 11 ((421887910729-1)/2) [false,false,true,false,false,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 421887910729)^((421887910729-1)/3) ≠ 1 :=
      @power_ne_one 421887910729 11 ((421887910729-1)/3) [false,false,false,true,true,false,false,false,true,false,false,false,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131011 : (11 : ZMod 421887910729)^((421887910729-1)/131011) ≠ 1 :=
      @power_ne_one 421887910729 11 ((421887910729-1)/131011) [false,false,false,true,true,false,false,false,true,true,false,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h134177 : (11 : ZMod 421887910729)^((421887910729-1)/134177) ≠ 1 :=
      @power_ne_one 421887910729 11 ((421887910729-1)/134177) [false,false,false,true,false,false,true,false,false,true,false,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime131011,h131011,prime134177,h134177,True.intro⟩

theorem prime421887913787 : Nat.Prime 421887913787 := by
  apply prime_of_checked 421887913787 2 [2,210943956893] (by decide +kernel)
  · exact @power_one 421887913787 2 (421887913787-1) [false,true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887913787)^((421887913787-1)/2) ≠ 1 :=
      @power_ne_one 421887913787 2 ((421887913787-1)/2) [true,false,true,true,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h210943956893 : (2 : ZMod 421887913787)^((421887913787-1)/210943956893) ≠ 1 :=
      @power_ne_one 421887913787 2 ((421887913787-1)/210943956893) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime210943956893,h210943956893,True.intro⟩

theorem prime421887915083 : Nat.Prime 421887915083 := by
  apply prime_of_checked 421887915083 2 [2,4093,51537737] (by decide +kernel)
  · exact @power_one 421887915083 2 (421887915083-1) [false,true,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887915083)^((421887915083-1)/2) ≠ 1 :=
      @power_ne_one 421887915083 2 ((421887915083-1)/2) [true,false,true,false,false,true,false,false,false,true,false,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h4093 : (2 : ZMod 421887915083)^((421887915083-1)/4093) ≠ 1 :=
      @power_ne_one 421887915083 2 ((421887915083-1)/4093) [false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h51537737 : (2 : ZMod 421887915083)^((421887915083-1)/51537737) ≠ 1 :=
      @power_ne_one 421887915083 2 ((421887915083-1)/51537737) [false,true,false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime4093,h4093,prime51537737,h51537737,True.intro⟩

theorem prime421887916507 : Nat.Prime 421887916507 := by
  apply prime_of_checked 421887916507 2 [2,3,7,9749,1030357] (by decide +kernel)
  · exact @power_one 421887916507 2 (421887916507-1) [false,true,false,true,true,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887916507)^((421887916507-1)/2) ≠ 1 :=
      @power_ne_one 421887916507 2 ((421887916507-1)/2) [true,false,true,true,false,true,true,true,false,false,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421887916507)^((421887916507-1)/3) ≠ 1 :=
      @power_ne_one 421887916507 2 ((421887916507-1)/3) [false,true,true,true,true,false,false,true,false,false,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 421887916507)^((421887916507-1)/7) ≠ 1 :=
      @power_ne_one 421887916507 2 ((421887916507-1)/7) [false,true,true,false,true,false,true,true,false,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h9749 : (2 : ZMod 421887916507)^((421887916507-1)/9749) ≠ 1 :=
      @power_ne_one 421887916507 2 ((421887916507-1)/9749) [false,true,false,false,true,true,true,true,false,true,false,false,true,false,true,false,false,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1030357 : (2 : ZMod 421887916507)^((421887916507-1)/1030357) ≠ 1 :=
      @power_ne_one 421887916507 2 ((421887916507-1)/1030357) [false,true,false,false,true,true,true,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime9749,h9749,prime1030357,h1030357,True.intro⟩

theorem prime421887917683 : Nat.Prime 421887917683 := by
  apply prime_of_checked 421887917683 2 [2,3,3,7,11,7757,39241] (by decide +kernel)
  · exact @power_one 421887917683 2 (421887917683-1) [false,true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887917683)^((421887917683-1)/2) ≠ 1 :=
      @power_ne_one 421887917683 2 ((421887917683-1)/2) [true,false,false,true,true,true,false,false,true,true,true,true,true,false,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421887917683)^((421887917683-1)/3) ≠ 1 :=
      @power_ne_one 421887917683 2 ((421887917683-1)/3) [false,true,true,false,false,true,false,false,false,true,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 421887917683)^((421887917683-1)/7) ≠ 1 :=
      @power_ne_one 421887917683 2 ((421887917683-1)/7) [false,true,true,true,true,true,true,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 421887917683)^((421887917683-1)/11) ≠ 1 :=
      @power_ne_one 421887917683 2 ((421887917683-1)/11) [false,true,true,false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7757 : (2 : ZMod 421887917683)^((421887917683-1)/7757) ≠ 1 :=
      @power_ne_one 421887917683 2 ((421887917683-1)/7757) [false,true,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h39241 : (2 : ZMod 421887917683)^((421887917683-1)/39241) ≠ 1 :=
      @power_ne_one 421887917683 2 ((421887917683-1)/39241) [false,true,false,false,false,true,true,true,false,false,true,true,false,false,false,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime11,h11,prime7757,h7757,prime39241,h39241,True.intro⟩

theorem prime421887918217 : Nat.Prime 421887918217 := by
  apply prime_of_checked 421887918217 5 [2,2,2,3,37,475099007] (by decide +kernel)
  · exact @power_one 421887918217 5 (421887918217-1) [false,false,false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421887918217)^((421887918217-1)/2) ≠ 1 :=
      @power_ne_one 421887918217 5 ((421887918217-1)/2) [false,false,true,false,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 421887918217)^((421887918217-1)/3) ≠ 1 :=
      @power_ne_one 421887918217 5 ((421887918217-1)/3) [false,false,false,true,true,false,true,true,false,true,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 421887918217)^((421887918217-1)/37) ≠ 1 :=
      @power_ne_one 421887918217 5 ((421887918217-1)/37) [false,false,false,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h475099007 : (5 : ZMod 421887918217)^((421887918217-1)/475099007) ≠ 1 :=
      @power_ne_one 421887918217 5 ((421887918217-1)/475099007) [false,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime37,h37,prime475099007,h475099007,True.intro⟩

theorem prime421887918233 : Nat.Prime 421887918233 := by
  apply prime_of_checked 421887918233 5 [2,2,2,11,89,2971,18131] (by decide +kernel)
  · exact @power_one 421887918233 5 (421887918233-1) [false,false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421887918233)^((421887918233-1)/2) ≠ 1 :=
      @power_ne_one 421887918233 5 ((421887918233-1)/2) [false,false,true,true,false,false,true,false,false,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 421887918233)^((421887918233-1)/11) ≠ 1 :=
      @power_ne_one 421887918233 5 ((421887918233-1)/11) [false,false,false,true,false,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (5 : ZMod 421887918233)^((421887918233-1)/89) ≠ 1 :=
      @power_ne_one 421887918233 5 ((421887918233-1)/89) [false,false,false,true,true,false,true,false,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2971 : (5 : ZMod 421887918233)^((421887918233-1)/2971) ≠ 1 :=
      @power_ne_one 421887918233 5 ((421887918233-1)/2971) [false,false,false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h18131 : (5 : ZMod 421887918233)^((421887918233-1)/18131) ≠ 1 :=
      @power_ne_one 421887918233 5 ((421887918233-1)/18131) [false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime11,h11,prime89,h89,prime2971,h2971,prime18131,h18131,True.intro⟩

theorem prime421887918811 : Nat.Prime 421887918811 := by
  apply prime_of_checked 421887918811 12 [2,3,5,1889,7444643] (by decide +kernel)
  · exact @power_one 421887918811 12 (421887918811-1) [false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 421887918811)^((421887918811-1)/2) ≠ 1 :=
      @power_ne_one 421887918811 12 ((421887918811-1)/2) [true,false,true,true,false,true,true,false,true,false,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 421887918811)^((421887918811-1)/3) ≠ 1 :=
      @power_ne_one 421887918811 12 ((421887918811-1)/3) [false,true,true,true,true,false,false,true,true,true,false,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 421887918811)^((421887918811-1)/5) ≠ 1 :=
      @power_ne_one 421887918811 12 ((421887918811-1)/5) [false,true,false,false,true,false,false,true,false,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1889 : (12 : ZMod 421887918811)^((421887918811-1)/1889) ≠ 1 :=
      @power_ne_one 421887918811 12 ((421887918811-1)/1889) [false,true,false,true,true,false,false,false,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7444643 : (12 : ZMod 421887918811)^((421887918811-1)/7444643) ≠ 1 :=
      @power_ne_one 421887918811 12 ((421887918811-1)/7444643) [false,true,true,true,true,false,true,false,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime1889,h1889,prime7444643,h7444643,True.intro⟩

theorem prime421887919267 : Nat.Prime 421887919267 := by
  apply prime_of_checked 421887919267 11 [2,3,3,11,2130747067] (by decide +kernel)
  · exact @power_one 421887919267 11 (421887919267-1) [false,true,false,false,false,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 421887919267)^((421887919267-1)/2) ≠ 1 :=
      @power_ne_one 421887919267 11 ((421887919267-1)/2) [true,false,false,false,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 421887919267)^((421887919267-1)/3) ≠ 1 :=
      @power_ne_one 421887919267 11 ((421887919267-1)/3) [false,true,true,false,true,true,false,false,false,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 421887919267)^((421887919267-1)/11) ≠ 1 :=
      @power_ne_one 421887919267 11 ((421887919267-1)/11) [false,true,true,false,false,true,false,false,true,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2130747067 : (11 : ZMod 421887919267)^((421887919267-1)/2130747067) ≠ 1 :=
      @power_ne_one 421887919267 11 ((421887919267-1)/2130747067) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime2130747067,h2130747067,True.intro⟩

theorem prime421887919283 : Nat.Prime 421887919283 := by
  apply prime_of_checked 421887919283 2 [2,6793,31053137] (by decide +kernel)
  · exact @power_one 421887919283 2 (421887919283-1) [false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887919283)^((421887919283-1)/2) ≠ 1 :=
      @power_ne_one 421887919283 2 ((421887919283-1)/2) [true,false,false,true,true,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6793 : (2 : ZMod 421887919283)^((421887919283-1)/6793) ≠ 1 :=
      @power_ne_one 421887919283 2 ((421887919283-1)/6793) [false,true,false,false,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31053137 : (2 : ZMod 421887919283)^((421887919283-1)/31053137) ≠ 1 :=
      @power_ne_one 421887919283 2 ((421887919283-1)/31053137) [false,true,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime6793,h6793,prime31053137,h31053137,True.intro⟩

theorem prime421887920191 : Nat.Prime 421887920191 := by
  apply prime_of_checked 421887920191 17 [2,3,5,11,89,137,104851] (by decide +kernel)
  · exact @power_one 421887920191 17 (421887920191-1) [false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 421887920191)^((421887920191-1)/2) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/2) [true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 421887920191)^((421887920191-1)/3) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/3) [false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 421887920191)^((421887920191-1)/5) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/5) [false,true,true,false,false,true,false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (17 : ZMod 421887920191)^((421887920191-1)/11) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/11) [false,true,false,true,true,true,true,false,true,false,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (17 : ZMod 421887920191)^((421887920191-1)/89) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/89) [false,true,true,true,false,true,true,false,false,true,false,false,true,true,true,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (17 : ZMod 421887920191)^((421887920191-1)/137) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/137) [false,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h104851 : (17 : ZMod 421887920191)^((421887920191-1)/104851) ≠ 1 :=
      @power_ne_one 421887920191 17 ((421887920191-1)/104851) [false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime89,h89,prime137,h137,prime104851,h104851,True.intro⟩

theorem prime421887920243 : Nat.Prime 421887920243 := by
  apply prime_of_checked 421887920243 2 [2,23,23,398759849] (by decide +kernel)
  · exact @power_one 421887920243 2 (421887920243-1) [false,true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887920243)^((421887920243-1)/2) ≠ 1 :=
      @power_ne_one 421887920243 2 ((421887920243-1)/2) [true,false,false,true,true,true,false,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 421887920243)^((421887920243-1)/23) ≠ 1 :=
      @power_ne_one 421887920243 2 ((421887920243-1)/23) [false,true,true,true,true,false,true,false,false,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,false,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h398759849 : (2 : ZMod 421887920243)^((421887920243-1)/398759849) ≠ 1 :=
      @power_ne_one 421887920243 2 ((421887920243-1)/398759849) [false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime23,h23,prime398759849,h398759849,True.intro⟩

theorem prime421887920693 : Nat.Prime 421887920693 := by
  apply prime_of_checked 421887920693 2 [2,2,7,14149,1064911] (by decide +kernel)
  · exact @power_one 421887920693 2 (421887920693-1) [false,false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887920693)^((421887920693-1)/2) ≠ 1 :=
      @power_ne_one 421887920693 2 ((421887920693-1)/2) [false,true,false,true,true,false,false,false,true,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 421887920693)^((421887920693-1)/7) ≠ 1 :=
      @power_ne_one 421887920693 2 ((421887920693-1)/7) [false,false,true,true,false,true,false,false,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h14149 : (2 : ZMod 421887920693)^((421887920693-1)/14149) ≠ 1 :=
      @power_ne_one 421887920693 2 ((421887920693-1)/14149) [false,false,true,false,false,true,false,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1064911 : (2 : ZMod 421887920693)^((421887920693-1)/1064911) ≠ 1 :=
      @power_ne_one 421887920693 2 ((421887920693-1)/1064911) [false,false,true,true,false,false,false,true,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime14149,h14149,prime1064911,h1064911,True.intro⟩

theorem prime421887921419 : Nat.Prime 421887921419 := by
  apply prime_of_checked 421887921419 6 [2,17,12408468277] (by decide +kernel)
  · exact @power_one 421887921419 6 (421887921419-1) [false,true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 421887921419)^((421887921419-1)/2) ≠ 1 :=
      @power_ne_one 421887921419 6 ((421887921419-1)/2) [true,false,true,false,false,false,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (6 : ZMod 421887921419)^((421887921419-1)/17) ≠ 1 :=
      @power_ne_one 421887921419 6 ((421887921419-1)/17) [false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12408468277 : (6 : ZMod 421887921419)^((421887921419-1)/12408468277) ≠ 1 :=
      @power_ne_one 421887921419 6 ((421887921419-1)/12408468277) [false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime17,h17,prime12408468277,h12408468277,True.intro⟩

theorem prime421887921487 : Nat.Prime 421887921487 := by
  apply prime_of_checked 421887921487 3 [2,3,17,53,229,340789] (by decide +kernel)
  · exact @power_one 421887921487 3 (421887921487-1) [false,true,true,true,false,false,true,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887921487)^((421887921487-1)/2) ≠ 1 :=
      @power_ne_one 421887921487 3 ((421887921487-1)/2) [true,true,true,false,false,true,false,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421887921487)^((421887921487-1)/3) ≠ 1 :=
      @power_ne_one 421887921487 3 ((421887921487-1)/3) [false,true,false,true,true,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 421887921487)^((421887921487-1)/17) ≠ 1 :=
      @power_ne_one 421887921487 3 ((421887921487-1)/17) [false,true,true,true,false,true,true,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 421887921487)^((421887921487-1)/53) ≠ 1 :=
      @power_ne_one 421887921487 3 ((421887921487-1)/53) [false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h229 : (3 : ZMod 421887921487)^((421887921487-1)/229) ≠ 1 :=
      @power_ne_one 421887921487 3 ((421887921487-1)/229) [false,true,true,false,true,true,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h340789 : (3 : ZMod 421887921487)^((421887921487-1)/340789) ≠ 1 :=
      @power_ne_one 421887921487 3 ((421887921487-1)/340789) [false,true,true,false,true,false,true,true,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime53,h53,prime229,h229,prime340789,h340789,True.intro⟩

theorem prime421887921547 : Nat.Prime 421887921547 := by
  apply prime_of_checked 421887921547 3 [2,3,7,13,13,37,41,39181] (by decide +kernel)
  · exact @power_one 421887921547 3 (421887921547-1) [false,true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887921547)^((421887921547-1)/2) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/2) [true,false,true,false,false,false,true,true,false,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421887921547)^((421887921547-1)/3) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/3) [false,true,true,true,false,true,false,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 421887921547)^((421887921547-1)/7) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/7) [false,true,true,false,false,true,false,true,true,true,true,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (3 : ZMod 421887921547)^((421887921547-1)/13) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/13) [false,true,false,false,true,true,false,false,true,true,true,false,true,true,false,false,false,false,false,true,true,false,true,false,false,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 421887921547)^((421887921547-1)/37) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/37) [false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,false,false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 421887921547)^((421887921547-1)/41) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/41) [false,true,false,true,true,true,true,false,false,true,false,true,false,true,false,false,false,false,true,false,true,false,true,false,true,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h39181 : (3 : ZMod 421887921547)^((421887921547-1)/39181) ≠ 1 :=
      @power_ne_one 421887921547 3 ((421887921547-1)/39181) [false,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime13,h13,prime13,h13,prime37,h37,prime41,h41,prime39181,h39181,True.intro⟩

theorem prime421887921667 : Nat.Prime 421887921667 := by
  apply prime_of_checked 421887921667 2 [2,3,131,536753081] (by decide +kernel)
  · exact @power_one 421887921667 2 (421887921667-1) [false,true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 421887921667)^((421887921667-1)/2) ≠ 1 :=
      @power_ne_one 421887921667 2 ((421887921667-1)/2) [true,false,false,false,false,false,false,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 421887921667)^((421887921667-1)/3) ≠ 1 :=
      @power_ne_one 421887921667 2 ((421887921667-1)/3) [false,true,true,false,true,false,true,false,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h131 : (2 : ZMod 421887921667)^((421887921667-1)/131) ≠ 1 :=
      @power_ne_one 421887921667 2 ((421887921667-1)/131) [false,true,true,false,true,false,true,false,false,true,true,false,true,true,false,false,true,false,true,false,true,true,true,true,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h536753081 : (2 : ZMod 421887921667)^((421887921667-1)/536753081) ≠ 1 :=
      @power_ne_one 421887921667 2 ((421887921667-1)/536753081) [false,true,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime131,h131,prime536753081,h536753081,True.intro⟩

theorem prime421887921811 : Nat.Prime 421887921811 := by
  apply prime_of_checked 421887921811 3 [2,3,5,14062930727] (by decide +kernel)
  · exact @power_one 421887921811 3 (421887921811-1) [false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 421887921811)^((421887921811-1)/2) ≠ 1 :=
      @power_ne_one 421887921811 3 ((421887921811-1)/2) [true,false,false,true,false,false,true,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 421887921811)^((421887921811-1)/3) ≠ 1 :=
      @power_ne_one 421887921811 3 ((421887921811-1)/3) [false,true,true,false,false,false,false,true,true,true,true,true,false,true,true,true,false,false,false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 421887921811)^((421887921811-1)/5) ≠ 1 :=
      @power_ne_one 421887921811 3 ((421887921811-1)/5) [false,true,false,true,false,true,true,true,false,true,false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h14062930727 : (3 : ZMod 421887921811)^((421887921811-1)/14062930727) ≠ 1 :=
      @power_ne_one 421887921811 3 ((421887921811-1)/14062930727) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime14062930727,h14062930727,True.intro⟩

theorem prime421887921863 : Nat.Prime 421887921863 := by
  apply prime_of_checked 421887921863 5 [2,11,31,618603991] (by decide +kernel)
  · exact @power_one 421887921863 5 (421887921863-1) [false,true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 421887921863)^((421887921863-1)/2) ≠ 1 :=
      @power_ne_one 421887921863 5 ((421887921863-1)/2) [true,true,false,false,false,true,true,false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 421887921863)^((421887921863-1)/11) ≠ 1 :=
      @power_ne_one 421887921863 5 ((421887921863-1)/11) [false,true,false,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,false,true,false,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (5 : ZMod 421887921863)^((421887921863-1)/31) ≠ 1 :=
      @power_ne_one 421887921863 5 ((421887921863-1)/31) [false,true,false,true,true,true,true,false,false,false,false,false,false,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h618603991 : (5 : ZMod 421887921863)^((421887921863-1)/618603991) ≠ 1 :=
      @power_ne_one 421887921863 5 ((421887921863-1)/618603991) [false,true,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime31,h31,prime618603991,h618603991,True.intro⟩

end A154258.ThreePrime649529
