import Mathlib
import ThreePrime316853C9
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime85659563027 : Nat.Prime 85659563027 := by
  apply prime_of_checked 85659563027 2 [2,19,349,503,12841] (by decide +kernel)
  · exact @power_one 85659563027 2 (85659563027-1) [false,true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 85659563027)^((85659563027-1)/2) ≠ 1 :=
      @power_ne_one 85659563027 2 ((85659563027-1)/2) [true,false,false,true,false,false,false,false,false,true,false,true,true,false,false,true,false,true,false,true,true,false,true,true,false,false,false,true,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 85659563027)^((85659563027-1)/19) ≠ 1 :=
      @power_ne_one 85659563027 2 ((85659563027-1)/19) [false,true,true,false,false,true,true,true,true,false,false,false,true,true,false,true,false,false,false,true,true,true,false,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h349 : (2 : ZMod 85659563027)^((85659563027-1)/349) ≠ 1 :=
      @power_ne_one 85659563027 2 ((85659563027-1)/349) [false,true,false,true,true,true,false,false,true,false,false,true,false,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h503 : (2 : ZMod 85659563027)^((85659563027-1)/503) ≠ 1 :=
      @power_ne_one 85659563027 2 ((85659563027-1)/503) [false,true,true,true,true,true,true,true,true,true,true,false,false,false,false,true,false,true,true,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h12841 : (2 : ZMod 85659563027)^((85659563027-1)/12841) ≠ 1 :=
      @power_ne_one 85659563027 2 ((85659563027-1)/12841) [false,true,false,false,false,false,true,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime349,h349,prime503,h503,prime12841,h12841,True.intro⟩

theorem prime87809533859 : Nat.Prime 87809533859 := by
  apply prime_of_checked 87809533859 2 [2,71,157,3938707] (by decide +kernel)
  · exact @power_one 87809533859 2 (87809533859-1) [false,true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 87809533859)^((87809533859-1)/2) ≠ 1 :=
      @power_ne_one 87809533859 2 ((87809533859-1)/2) [true,false,false,false,true,false,true,true,true,true,false,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h71 : (2 : ZMod 87809533859)^((87809533859-1)/71) ≠ 1 :=
      @power_ne_one 87809533859 2 ((87809533859-1)/71) [false,true,true,true,false,false,true,false,false,true,true,true,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h157 : (2 : ZMod 87809533859)^((87809533859-1)/157) ≠ 1 :=
      @power_ne_one 87809533859 2 ((87809533859-1)/157) [false,true,false,true,false,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3938707 : (2 : ZMod 87809533859)^((87809533859-1)/3938707) ≠ 1 :=
      @power_ne_one 87809533859 2 ((87809533859-1)/3938707) [false,true,true,false,true,false,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime71,h71,prime157,h157,prime3938707,h3938707,True.intro⟩

theorem prime87809554523 : Nat.Prime 87809554523 := by
  apply prime_of_checked 87809554523 2 [2,67,15733,41651] (by decide +kernel)
  · exact @power_one 87809554523 2 (87809554523-1) [false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 87809554523)^((87809554523-1)/2) ≠ 1 :=
      @power_ne_one 87809554523 2 ((87809554523-1)/2) [true,false,true,true,false,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (2 : ZMod 87809554523)^((87809554523-1)/67) ≠ 1 :=
      @power_ne_one 87809554523 2 ((87809554523-1)/67) [false,true,true,true,true,false,false,true,true,false,true,false,false,false,false,false,false,true,true,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h15733 : (2 : ZMod 87809554523)^((87809554523-1)/15733) ≠ 1 :=
      @power_ne_one 87809554523 2 ((87809554523-1)/15733) [false,true,false,false,true,true,false,true,true,false,false,true,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41651 : (2 : ZMod 87809554523)^((87809554523-1)/41651) ≠ 1 :=
      @power_ne_one 87809554523 2 ((87809554523-1)/41651) [false,true,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime67,h67,prime15733,h15733,prime41651,h41651,True.intro⟩

theorem prime87809554531 : Nat.Prime 87809554531 := by
  apply prime_of_checked 87809554531 15 [2,3,3,5,73,101,132329] (by decide +kernel)
  · exact @power_one 87809554531 15 (87809554531-1) [false,true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (15 : ZMod 87809554531)^((87809554531-1)/2) ≠ 1 :=
      @power_ne_one 87809554531 15 ((87809554531-1)/2) [true,false,false,false,true,true,false,false,false,false,true,true,true,true,false,true,true,false,true,true,false,true,true,true,false,false,false,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (15 : ZMod 87809554531)^((87809554531-1)/3) ≠ 1 :=
      @power_ne_one 87809554531 15 ((87809554531-1)/3) [false,true,true,false,true,true,true,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,false,true,false,false,false,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (15 : ZMod 87809554531)^((87809554531-1)/5) ≠ 1 :=
      @power_ne_one 87809554531 15 ((87809554531-1)/5) [false,true,false,true,true,true,true,false,false,true,true,true,true,true,true,false,true,false,true,false,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h73 : (15 : ZMod 87809554531)^((87809554531-1)/73) ≠ 1 :=
      @power_ne_one 87809554531 15 ((87809554531-1)/73) [false,true,false,false,true,false,true,false,true,false,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h101 : (15 : ZMod 87809554531)^((87809554531-1)/101) ≠ 1 :=
      @power_ne_one 87809554531 15 ((87809554531-1)/101) [false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,false,false,true,false,false,true,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h132329 : (15 : ZMod 87809554531)^((87809554531-1)/132329) ≠ 1 :=
      @power_ne_one 87809554531 15 ((87809554531-1)/132329) [false,true,false,false,true,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime73,h73,prime101,h101,prime132329,h132329,True.intro⟩

theorem prime92610404531 : Nat.Prime 92610404531 := by
  apply prime_of_checked 92610404531 2 [2,5,7,1879,704101] (by decide +kernel)
  · exact @power_one 92610404531 2 (92610404531-1) [false,true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 92610404531)^((92610404531-1)/2) ≠ 1 :=
      @power_ne_one 92610404531 2 ((92610404531-1)/2) [true,false,false,true,true,false,true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 92610404531)^((92610404531-1)/5) ≠ 1 :=
      @power_ne_one 92610404531 2 ((92610404531-1)/5) [false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 92610404531)^((92610404531-1)/7) ≠ 1 :=
      @power_ne_one 92610404531 2 ((92610404531-1)/7) [false,true,true,true,true,true,false,false,true,false,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1879 : (2 : ZMod 92610404531)^((92610404531-1)/1879) ≠ 1 :=
      @power_ne_one 92610404531 2 ((92610404531-1)/1879) [false,true,true,true,true,false,false,true,true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h704101 : (2 : ZMod 92610404531)^((92610404531-1)/704101) ≠ 1 :=
      @power_ne_one 92610404531 2 ((92610404531-1)/704101) [false,true,false,true,false,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime1879,h1879,prime704101,h704101,True.intro⟩

theorem prime92616709463 : Nat.Prime 92616709463 := by
  apply prime_of_checked 92616709463 5 [2,103,1301,345577] (by decide +kernel)
  · exact @power_one 92616709463 5 (92616709463-1) [false,true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 92616709463)^((92616709463-1)/2) ≠ 1 :=
      @power_ne_one 92616709463 5 ((92616709463-1)/2) [true,true,false,true,false,true,false,true,false,true,false,true,false,true,true,false,true,false,false,false,true,true,false,false,false,false,false,true,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (5 : ZMod 92616709463)^((92616709463-1)/103) ≠ 1 :=
      @power_ne_one 92616709463 5 ((92616709463-1)/103) [false,true,false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1301 : (5 : ZMod 92616709463)^((92616709463-1)/1301) ≠ 1 :=
      @power_ne_one 92616709463 5 ((92616709463-1)/1301) [false,true,true,true,true,true,true,false,true,false,false,false,false,false,true,false,false,true,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h345577 : (5 : ZMod 92616709463)^((92616709463-1)/345577) ≠ 1 :=
      @power_ne_one 92616709463 5 ((92616709463-1)/345577) [false,true,true,false,false,true,true,true,false,true,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime103,h103,prime1301,h1301,prime345577,h345577,True.intro⟩

theorem prime94766876569 : Nat.Prime 94766876569 := by
  apply prime_of_checked 94766876569 11 [2,2,2,3,3,7,13,14463809] (by decide +kernel)
  · exact @power_one 94766876569 11 (94766876569-1) [false,false,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 94766876569)^((94766876569-1)/2) ≠ 1 :=
      @power_ne_one 94766876569 11 ((94766876569-1)/2) [false,false,true,true,false,false,true,true,true,true,false,false,false,true,true,true,true,false,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 94766876569)^((94766876569-1)/3) ≠ 1 :=
      @power_ne_one 94766876569 11 ((94766876569-1)/3) [false,false,false,true,false,false,false,true,false,true,false,false,false,false,true,false,true,false,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (11 : ZMod 94766876569)^((94766876569-1)/7) ≠ 1 :=
      @power_ne_one 94766876569 11 ((94766876569-1)/7) [false,false,false,true,false,true,false,true,true,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 94766876569)^((94766876569-1)/13) ≠ 1 :=
      @power_ne_one 94766876569 11 ((94766876569-1)/13) [false,false,false,true,true,true,true,true,true,true,true,false,false,true,true,true,false,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h14463809 : (11 : ZMod 94766876569)^((94766876569-1)/14463809) ≠ 1 :=
      @power_ne_one 94766876569 11 ((94766876569-1)/14463809) [false,false,false,true,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime13,h13,prime14463809,h14463809,True.intro⟩

theorem prime94767070427 : Nat.Prime 94767070427 := by
  apply prime_of_checked 94767070427 2 [2,7,101,67020559] (by decide +kernel)
  · exact @power_one 94767070427 2 (94767070427-1) [false,true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 94767070427)^((94767070427-1)/2) ≠ 1 :=
      @power_ne_one 94767070427 2 ((94767070427-1)/2) [true,false,true,true,false,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 94767070427)^((94767070427-1)/7) ≠ 1 :=
      @power_ne_one 94767070427 2 ((94767070427-1)/7) [false,true,true,false,true,false,true,true,true,false,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 94767070427)^((94767070427-1)/101) ≠ 1 :=
      @power_ne_one 94767070427 2 ((94767070427-1)/101) [false,true,false,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,true,true,false,true,true,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67020559 : (2 : ZMod 94767070427)^((94767070427-1)/67020559) ≠ 1 :=
      @power_ne_one 94767070427 2 ((94767070427-1)/67020559) [false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime101,h101,prime67020559,h67020559,True.intro⟩

theorem prime94767072377 : Nat.Prime 94767072377 := by
  apply prime_of_checked 94767072377 3 [2,2,2,7459,1588133] (by decide +kernel)
  · exact @power_one 94767072377 3 (94767072377-1) [false,false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 94767072377)^((94767072377-1)/2) ≠ 1 :=
      @power_ne_one 94767072377 3 ((94767072377-1)/2) [false,false,true,true,true,true,false,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7459 : (3 : ZMod 94767072377)^((94767072377-1)/7459) ≠ 1 :=
      @power_ne_one 94767072377 3 ((94767072377-1)/7459) [false,false,false,true,false,true,false,false,true,false,true,true,true,false,true,true,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1588133 : (3 : ZMod 94767072377)^((94767072377-1)/1588133) ≠ 1 :=
      @power_ne_one 94767072377 3 ((94767072377-1)/1588133) [false,false,false,true,true,false,false,false,true,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7459,h7459,prime1588133,h1588133,True.intro⟩

theorem prime94767072401 : Nat.Prime 94767072401 := by
  apply prime_of_checked 94767072401 12 [2,2,2,2,5,5,7,11,13,236681] (by decide +kernel)
  · exact @power_one 94767072401 12 (94767072401-1) [false,false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 94767072401)^((94767072401-1)/2) ≠ 1 :=
      @power_ne_one 94767072401 12 ((94767072401-1)/2) [false,false,false,true,false,false,true,false,false,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 94767072401)^((94767072401-1)/5) ≠ 1 :=
      @power_ne_one 94767072401 12 ((94767072401-1)/5) [false,false,false,false,true,false,true,false,true,true,true,false,false,true,false,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (12 : ZMod 94767072401)^((94767072401-1)/7) ≠ 1 :=
      @power_ne_one 94767072401 12 ((94767072401-1)/7) [false,false,false,false,true,true,true,true,false,true,false,false,true,false,true,true,true,true,true,true,false,true,true,true,false,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (12 : ZMod 94767072401)^((94767072401-1)/11) ≠ 1 :=
      @power_ne_one 94767072401 12 ((94767072401-1)/11) [false,false,false,false,true,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (12 : ZMod 94767072401)^((94767072401-1)/13) ≠ 1 :=
      @power_ne_one 94767072401 12 ((94767072401-1)/13) [false,false,false,false,true,false,true,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,false,true,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h236681 : (12 : ZMod 94767072401)^((94767072401-1)/236681) ≠ 1 :=
      @power_ne_one 94767072401 12 ((94767072401-1)/236681) [false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime7,h7,prime11,h11,prime13,h13,prime236681,h236681,True.intro⟩

theorem prime94767072979 : Nat.Prime 94767072979 := by
  apply prime_of_checked 94767072979 2 [2,3,15794512163] (by decide +kernel)
  · exact @power_one 94767072979 2 (94767072979-1) [false,true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 94767072979)^((94767072979-1)/2) ≠ 1 :=
      @power_ne_one 94767072979 2 ((94767072979-1)/2) [true,false,false,true,false,true,true,false,true,true,false,false,false,true,true,false,true,true,true,false,false,false,true,false,false,false,false,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 94767072979)^((94767072979-1)/3) ≠ 1 :=
      @power_ne_one 94767072979 2 ((94767072979-1)/3) [false,true,true,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h15794512163 : (2 : ZMod 94767072979)^((94767072979-1)/15794512163) ≠ 1 :=
      @power_ne_one 94767072979 2 ((94767072979-1)/15794512163) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime15794512163,h15794512163,True.intro⟩

theorem prime95542531411 : Nat.Prime 95542531411 := by
  apply prime_of_checked 95542531411 3 [2,3,5,3184751047] (by decide +kernel)
  · exact @power_one 95542531411 3 (95542531411-1) [false,true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 95542531411)^((95542531411-1)/2) ≠ 1 :=
      @power_ne_one 95542531411 3 ((95542531411-1)/2) [true,false,false,true,false,true,false,true,false,true,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,true,true,true,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 95542531411)^((95542531411-1)/3) ≠ 1 :=
      @power_ne_one 95542531411 3 ((95542531411-1)/3) [false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 95542531411)^((95542531411-1)/5) ≠ 1 :=
      @power_ne_one 95542531411 3 ((95542531411-1)/5) [false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3184751047 : (3 : ZMod 95542531411)^((95542531411-1)/3184751047) ≠ 1 :=
      @power_ne_one 95542531411 3 ((95542531411-1)/3184751047) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime3184751047,h3184751047,True.intro⟩

theorem prime97424607391 : Nat.Prime 97424607391 := by
  apply prime_of_checked 97424607391 6 [2,3,5,11,89,3317147] (by decide +kernel)
  · exact @power_one 97424607391 6 (97424607391-1) [false,true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 97424607391)^((97424607391-1)/2) ≠ 1 :=
      @power_ne_one 97424607391 6 ((97424607391-1)/2) [true,true,true,true,false,false,true,false,false,false,true,false,false,false,true,true,false,true,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 97424607391)^((97424607391-1)/3) ≠ 1 :=
      @power_ne_one 97424607391 6 ((97424607391-1)/3) [false,true,false,true,false,false,false,true,true,false,true,true,false,true,false,false,true,true,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (6 : ZMod 97424607391)^((97424607391-1)/5) ≠ 1 :=
      @power_ne_one 97424607391 6 ((97424607391-1)/5) [false,true,true,false,false,false,false,true,false,true,true,true,false,false,true,false,false,false,true,false,false,true,true,false,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 97424607391)^((97424607391-1)/11) ≠ 1 :=
      @power_ne_one 97424607391 6 ((97424607391-1)/11) [false,true,false,true,true,false,false,true,false,true,true,false,false,false,true,true,true,true,true,false,false,true,true,true,true,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (6 : ZMod 97424607391)^((97424607391-1)/89) ≠ 1 :=
      @power_ne_one 97424607391 6 ((97424607391-1)/89) [false,true,true,true,false,false,true,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3317147 : (6 : ZMod 97424607391)^((97424607391-1)/3317147) ≠ 1 :=
      @power_ne_one 97424607391 6 ((97424607391-1)/3317147) [false,true,false,true,true,true,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime89,h89,prime3317147,h3317147,True.intro⟩

theorem prime98245814501 : Nat.Prime 98245814501 := by
  apply prime_of_checked 98245814501 2 [2,2,5,5,5,196491629] (by decide +kernel)
  · exact @power_one 98245814501 2 (98245814501-1) [false,false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 98245814501)^((98245814501-1)/2) ≠ 1 :=
      @power_ne_one 98245814501 2 ((98245814501-1)/2) [false,true,false,false,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 98245814501)^((98245814501-1)/5) ≠ 1 :=
      @power_ne_one 98245814501 2 ((98245814501-1)/5) [false,false,true,false,true,false,false,true,false,true,true,true,false,true,true,false,false,true,true,true,false,true,false,false,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h196491629 : (2 : ZMod 98245814501)^((98245814501-1)/196491629) ≠ 1 :=
      @power_ne_one 98245814501 2 ((98245814501-1)/196491629) [false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime196491629,h196491629,True.intro⟩

theorem prime98245831963 : Nat.Prime 98245831963 := by
  apply prime_of_checked 98245831963 2 [2,3,17,963194431] (by decide +kernel)
  · exact @power_one 98245831963 2 (98245831963-1) [false,true,false,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 98245831963)^((98245831963-1)/2) ≠ 1 :=
      @power_ne_one 98245831963 2 ((98245831963-1)/2) [true,false,true,true,false,false,false,true,false,true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 98245831963)^((98245831963-1)/3) ≠ 1 :=
      @power_ne_one 98245831963 2 ((98245831963-1)/3) [false,true,true,true,true,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 98245831963)^((98245831963-1)/17) ≠ 1 :=
      @power_ne_one 98245831963 2 ((98245831963-1)/17) [false,true,false,true,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,false,true,true,true,false,false,false,false,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h963194431 : (2 : ZMod 98245831963)^((98245831963-1)/963194431) ≠ 1 :=
      @power_ne_one 98245831963 2 ((98245831963-1)/963194431) [false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime963194431,h963194431,True.intro⟩

theorem prime98245832107 : Nat.Prime 98245832107 := by
  apply prime_of_checked 98245832107 2 [2,3,29,89,6344171] (by decide +kernel)
  · exact @power_one 98245832107 2 (98245832107-1) [false,true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 98245832107)^((98245832107-1)/2) ≠ 1 :=
      @power_ne_one 98245832107 2 ((98245832107-1)/2) [true,false,true,false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,true,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 98245832107)^((98245832107-1)/3) ≠ 1 :=
      @power_ne_one 98245832107 2 ((98245832107-1)/3) [false,true,true,true,false,false,false,true,false,false,true,false,false,true,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h29 : (2 : ZMod 98245832107)^((98245832107-1)/29) ≠ 1 :=
      @power_ne_one 98245832107 2 ((98245832107-1)/29) [false,true,false,false,true,true,false,false,false,false,false,true,false,false,false,true,true,false,true,true,false,true,true,true,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 98245832107)^((98245832107-1)/89) ≠ 1 :=
      @power_ne_one 98245832107 2 ((98245832107-1)/89) [false,true,false,true,true,true,false,true,true,false,true,false,true,true,true,true,true,true,false,true,false,false,true,true,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h6344171 : (2 : ZMod 98245832107)^((98245832107-1)/6344171) ≠ 1 :=
      @power_ne_one 98245832107 2 ((98245832107-1)/6344171) [false,true,true,true,true,true,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime29,h29,prime89,h89,prime6344171,h6344171,True.intro⟩

theorem prime99215155241 : Nat.Prime 99215155241 := by
  apply prime_of_checked 99215155241 3 [2,2,2,5,32143,77167] (by decide +kernel)
  · exact @power_one 99215155241 3 (99215155241-1) [false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 99215155241)^((99215155241-1)/2) ≠ 1 :=
      @power_ne_one 99215155241 3 ((99215155241-1)/2) [false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 99215155241)^((99215155241-1)/5) ≠ 1 :=
      @power_ne_one 99215155241 3 ((99215155241-1)/5) [false,false,false,true,false,false,false,false,false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,true,false,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h32143 : (3 : ZMod 99215155241)^((99215155241-1)/32143) ≠ 1 :=
      @power_ne_one 99215155241 3 ((99215155241-1)/32143) [false,false,false,true,true,false,true,false,true,false,false,true,true,false,false,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h77167 : (3 : ZMod 99215155241)^((99215155241-1)/77167) ≠ 1 :=
      @power_ne_one 99215155241 3 ((99215155241-1)/77167) [false,false,false,true,true,false,true,false,false,true,true,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime32143,h32143,prime77167,h77167,True.intro⟩

theorem prime99260920001 : Nat.Prime 99260920001 := by
  apply prime_of_checked 99260920001 3 [2,2,2,2,2,2,5,5,5,5,11,433,521] (by decide +kernel)
  · exact @power_one 99260920001 3 (99260920001-1) [false,false,false,false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 99260920001)^((99260920001-1)/2) ≠ 1 :=
      @power_ne_one 99260920001 3 ((99260920001-1)/2) [false,false,false,false,false,true,true,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 99260920001)^((99260920001-1)/5) ≠ 1 :=
      @power_ne_one 99260920001 3 ((99260920001-1)/5) [false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 99260920001)^((99260920001-1)/11) ≠ 1 :=
      @power_ne_one 99260920001 3 ((99260920001-1)/11) [false,false,false,false,false,false,true,false,false,true,false,true,false,false,false,false,true,true,false,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h433 : (3 : ZMod 99260920001)^((99260920001-1)/433) ≠ 1 :=
      @power_ne_one 99260920001 3 ((99260920001-1)/433) [false,false,false,false,false,false,true,true,false,false,true,true,false,true,true,true,true,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h521 : (3 : ZMod 99260920001)^((99260920001-1)/521) ≠ 1 :=
      @power_ne_one 99260920001 3 ((99260920001-1)/521) [false,false,false,false,false,false,true,true,false,true,false,true,true,false,false,false,true,true,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime5,h5,prime11,h11,prime433,h433,prime521,h521,True.intro⟩

theorem prime99260920417 : Nat.Prime 99260920417 := by
  apply prime_of_checked 99260920417 5 [2,2,2,2,2,3,7,23,1033,6217] (by decide +kernel)
  · exact @power_one 99260920417 5 (99260920417-1) [false,false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 99260920417)^((99260920417-1)/2) ≠ 1 :=
      @power_ne_one 99260920417 5 ((99260920417-1)/2) [false,false,false,false,true,true,false,false,true,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 99260920417)^((99260920417-1)/3) ≠ 1 :=
      @power_ne_one 99260920417 5 ((99260920417-1)/3) [false,false,false,false,false,true,false,false,false,true,true,false,false,true,false,false,true,true,false,false,false,true,false,false,false,false,true,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 99260920417)^((99260920417-1)/7) ≠ 1 :=
      @power_ne_one 99260920417 5 ((99260920417-1)/7) [false,false,false,false,false,true,false,true,false,true,false,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h23 : (5 : ZMod 99260920417)^((99260920417-1)/23) ≠ 1 :=
      @power_ne_one 99260920417 5 ((99260920417-1)/23) [false,false,false,false,false,true,false,true,false,false,true,true,true,true,false,false,false,false,true,true,true,true,false,false,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1033 : (5 : ZMod 99260920417)^((99260920417-1)/1033) ≠ 1 :=
      @power_ne_one 99260920417 5 ((99260920417-1)/1033) [false,false,false,false,false,true,true,false,true,true,true,false,true,true,false,false,false,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h6217 : (5 : ZMod 99260920417)^((99260920417-1)/6217) ≠ 1 :=
      @power_ne_one 99260920417 5 ((99260920417-1)/6217) [false,false,false,false,false,true,true,false,true,true,true,true,true,false,false,true,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime23,h23,prime1033,h1033,prime6217,h6217,True.intro⟩

theorem prime99306685691 : Nat.Prime 99306685691 := by
  apply prime_of_checked 99306685691 2 [2,5,9930668569] (by decide +kernel)
  · exact @power_one 99306685691 2 (99306685691-1) [false,true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99306685691)^((99306685691-1)/2) ≠ 1 :=
      @power_ne_one 99306685691 2 ((99306685691-1)/2) [true,false,true,true,true,true,true,false,false,true,false,false,false,true,true,true,true,false,false,false,true,false,false,true,true,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 99306685691)^((99306685691-1)/5) ≠ 1 :=
      @power_ne_one 99306685691 2 ((99306685691-1)/5) [false,true,false,false,true,true,false,false,false,false,true,false,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h9930668569 : (2 : ZMod 99306685691)^((99306685691-1)/9930668569) ≠ 1 :=
      @power_ne_one 99306685691 2 ((99306685691-1)/9930668569) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime9930668569,h9930668569,True.intro⟩

theorem prime99574597387 : Nat.Prime 99574597387 := by
  apply prime_of_checked 99574597387 2 [2,3,3,11,17,29582471] (by decide +kernel)
  · exact @power_one 99574597387 2 (99574597387-1) [false,true,false,true,false,false,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99574597387)^((99574597387-1)/2) ≠ 1 :=
      @power_ne_one 99574597387 2 ((99574597387-1)/2) [true,false,true,false,false,false,false,true,true,true,false,false,false,true,true,true,true,false,true,true,false,false,false,true,true,true,true,false,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99574597387)^((99574597387-1)/3) ≠ 1 :=
      @power_ne_one 99574597387 2 ((99574597387-1)/3) [false,true,true,true,false,true,false,true,true,true,true,false,true,false,false,true,false,true,true,true,true,false,true,false,false,true,false,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 99574597387)^((99574597387-1)/11) ≠ 1 :=
      @power_ne_one 99574597387 2 ((99574597387-1)/11) [false,true,true,true,true,false,true,false,true,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,true,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 99574597387)^((99574597387-1)/17) ≠ 1 :=
      @power_ne_one 99574597387 2 ((99574597387-1)/17) [false,true,false,true,false,true,true,false,false,false,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29582471 : (2 : ZMod 99574597387)^((99574597387-1)/29582471) ≠ 1 :=
      @power_ne_one 99574597387 2 ((99574597387-1)/29582471) [false,true,true,false,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime17,h17,prime29582471,h29582471,True.intro⟩

theorem prime99814229803 : Nat.Prime 99814229803 := by
  apply prime_of_checked 99814229803 2 [2,3,3,3,3,7,7,479,26251] (by decide +kernel)
  · exact @power_one 99814229803 2 (99814229803-1) [false,true,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99814229803)^((99814229803-1)/2) ≠ 1 :=
      @power_ne_one 99814229803 2 ((99814229803-1)/2) [true,false,true,false,true,false,false,true,true,true,false,false,false,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99814229803)^((99814229803-1)/3) ≠ 1 :=
      @power_ne_one 99814229803 2 ((99814229803-1)/3) [false,true,true,true,false,false,false,false,true,false,true,true,false,true,true,false,true,false,false,false,false,true,false,false,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 99814229803)^((99814229803-1)/7) ≠ 1 :=
      @power_ne_one 99814229803 2 ((99814229803-1)/7) [false,true,true,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,false,true,false,true,true,true,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h479 : (2 : ZMod 99814229803)^((99814229803-1)/479) ≠ 1 :=
      @power_ne_one 99814229803 2 ((99814229803-1)/479) [false,true,true,false,true,false,false,false,false,true,false,false,false,true,false,true,true,true,false,true,false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h26251 : (2 : ZMod 99814229803)^((99814229803-1)/26251) ≠ 1 :=
      @power_ne_one 99814229803 2 ((99814229803-1)/26251) [false,true,true,true,true,true,false,true,false,false,true,false,false,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime7,h7,prime479,h479,prime26251,h26251,True.intro⟩

theorem prime99842514259 : Nat.Prime 99842514259 := by
  apply prime_of_checked 99842514259 2 [2,3,17,47,20826557] (by decide +kernel)
  · exact @power_one 99842514259 2 (99842514259-1) [false,true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99842514259)^((99842514259-1)/2) ≠ 1 :=
      @power_ne_one 99842514259 2 ((99842514259-1)/2) [true,false,false,true,false,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99842514259)^((99842514259-1)/3) ≠ 1 :=
      @power_ne_one 99842514259 2 ((99842514259-1)/3) [false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (2 : ZMod 99842514259)^((99842514259-1)/17) ≠ 1 :=
      @power_ne_one 99842514259 2 ((99842514259-1)/17) [false,true,false,false,true,true,false,false,false,true,false,true,true,true,false,false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 99842514259)^((99842514259-1)/47) ≠ 1 :=
      @power_ne_one 99842514259 2 ((99842514259-1)/47) [false,true,true,true,false,false,true,false,true,false,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h20826557 : (2 : ZMod 99842514259)^((99842514259-1)/20826557) ≠ 1 :=
      @power_ne_one 99842514259 2 ((99842514259-1)/20826557) [false,true,false,true,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime47,h47,prime20826557,h20826557,True.intro⟩

theorem prime99842514283 : Nat.Prime 99842514283 := by
  apply prime_of_checked 99842514283 3 [2,3,3,7,792400907] (by decide +kernel)
  · exact @power_one 99842514283 3 (99842514283-1) [false,true,false,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 99842514283)^((99842514283-1)/2) ≠ 1 :=
      @power_ne_one 99842514283 3 ((99842514283-1)/2) [true,false,true,false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,true,true,true,true,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 99842514283)^((99842514283-1)/3) ≠ 1 :=
      @power_ne_one 99842514283 3 ((99842514283-1)/3) [false,true,true,true,false,false,true,true,true,false,false,true,false,false,true,false,true,false,false,false,true,true,false,true,true,true,true,true,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 99842514283)^((99842514283-1)/7) ≠ 1 :=
      @power_ne_one 99842514283 3 ((99842514283-1)/7) [false,true,true,false,false,false,true,true,false,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h792400907 : (3 : ZMod 99842514283)^((99842514283-1)/792400907) ≠ 1 :=
      @power_ne_one 99842514283 3 ((99842514283-1)/792400907) [false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime7,h7,prime792400907,h792400907,True.intro⟩

theorem prime99962328019 : Nat.Prime 99962328019 := by
  apply prime_of_checked 99962328019 2 [2,3,7,661,3600689] (by decide +kernel)
  · exact @power_one 99962328019 2 (99962328019-1) [false,true,false,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 99962328019)^((99962328019-1)/2) ≠ 1 :=
      @power_ne_one 99962328019 2 ((99962328019-1)/2) [true,false,false,true,false,true,true,true,true,false,false,true,false,false,false,false,false,false,true,true,true,false,false,false,true,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 99962328019)^((99962328019-1)/3) ≠ 1 :=
      @power_ne_one 99962328019 2 ((99962328019-1)/3) [false,true,true,false,false,false,true,false,true,false,false,false,true,true,false,true,false,true,false,false,true,false,false,false,false,true,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 99962328019)^((99962328019-1)/7) ≠ 1 :=
      @power_ne_one 99962328019 2 ((99962328019-1)/7) [false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,false,true,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h661 : (2 : ZMod 99962328019)^((99962328019-1)/661) ≠ 1 :=
      @power_ne_one 99962328019 2 ((99962328019-1)/661) [false,true,false,true,false,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3600689 : (2 : ZMod 99962328019)^((99962328019-1)/3600689) ≠ 1 :=
      @power_ne_one 99962328019 2 ((99962328019-1)/3600689) [false,true,false,false,true,true,true,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime661,h661,prime3600689,h3600689,True.intro⟩

theorem prime100082133169 : Nat.Prime 100082133169 := by
  apply prime_of_checked 100082133169 11 [2,2,2,2,3,17,3583,34231] (by decide +kernel)
  · exact @power_one 100082133169 11 (100082133169-1) [false,false,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 100082133169)^((100082133169-1)/2) ≠ 1 :=
      @power_ne_one 100082133169 11 ((100082133169-1)/2) [false,false,false,true,true,false,true,false,false,false,true,false,true,false,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 100082133169)^((100082133169-1)/3) ≠ 1 :=
      @power_ne_one 100082133169 11 ((100082133169-1)/3) [false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,false,false,false,true,false,true,true,true,false,false,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (11 : ZMod 100082133169)^((100082133169-1)/17) ≠ 1 :=
      @power_ne_one 100082133169 11 ((100082133169-1)/17) [false,false,false,false,true,true,false,true,true,false,true,true,false,false,true,false,true,true,true,false,false,true,true,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3583 : (11 : ZMod 100082133169)^((100082133169-1)/3583) ≠ 1 :=
      @power_ne_one 100082133169 11 ((100082133169-1)/3583) [false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,false,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h34231 : (11 : ZMod 100082133169)^((100082133169-1)/34231) ≠ 1 :=
      @power_ne_one 100082133169 11 ((100082133169-1)/34231) [false,false,false,false,true,false,true,true,false,false,true,true,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime17,h17,prime3583,h3583,prime34231,h34231,True.intro⟩

theorem prime100082141507 : Nat.Prime 100082141507 := by
  apply prime_of_checked 100082141507 2 [2,263,2879,66089] (by decide +kernel)
  · exact @power_one 100082141507 2 (100082141507-1) [false,true,false,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100082141507)^((100082141507-1)/2) ≠ 1 :=
      @power_ne_one 100082141507 2 ((100082141507-1)/2) [true,false,false,false,false,true,false,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h263 : (2 : ZMod 100082141507)^((100082141507-1)/263) ≠ 1 :=
      @power_ne_one 100082141507 2 ((100082141507-1)/263) [false,true,true,true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,true,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2879 : (2 : ZMod 100082141507)^((100082141507-1)/2879) ≠ 1 :=
      @power_ne_one 100082141507 2 ((100082141507-1)/2879) [false,true,true,true,true,true,false,false,false,false,false,false,true,true,true,false,false,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h66089 : (2 : ZMod 100082141507)^((100082141507-1)/66089) ≠ 1 :=
      @power_ne_one 100082141507 2 ((100082141507-1)/66089) [false,true,false,false,true,true,true,false,true,true,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime263,h263,prime2879,h2879,prime66089,h66089,True.intro⟩

theorem prime100082143481 : Nat.Prime 100082143481 := by
  apply prime_of_checked 100082143481 3 [2,2,2,5,11,179,191,6653] (by decide +kernel)
  · exact @power_one 100082143481 3 (100082143481-1) [false,false,false,true,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100082143481)^((100082143481-1)/2) ≠ 1 :=
      @power_ne_one 100082143481 3 ((100082143481-1)/2) [false,false,true,true,true,true,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,true,false,true,true,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 100082143481)^((100082143481-1)/5) ≠ 1 :=
      @power_ne_one 100082143481 3 ((100082143481-1)/5) [false,false,false,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,false,true,false,false,false,true,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 100082143481)^((100082143481-1)/11) ≠ 1 :=
      @power_ne_one 100082143481 3 ((100082143481-1)/11) [false,false,false,true,false,true,true,true,true,false,true,false,true,true,false,false,false,true,true,true,false,false,true,false,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h179 : (3 : ZMod 100082143481)^((100082143481-1)/179) ≠ 1 :=
      @power_ne_one 100082143481 3 ((100082143481-1)/179) [false,false,false,true,false,true,false,false,true,true,true,false,true,true,true,false,true,true,false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h191 : (3 : ZMod 100082143481)^((100082143481-1)/191) ≠ 1 :=
      @power_ne_one 100082143481 3 ((100082143481-1)/191) [false,false,false,true,false,false,false,false,true,false,true,false,true,true,true,false,true,true,false,true,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h6653 : (3 : ZMod 100082143481)^((100082143481-1)/6653) ≠ 1 :=
      @power_ne_one 100082143481 3 ((100082143481-1)/6653) [false,false,false,true,true,false,true,false,false,true,false,true,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime11,h11,prime179,h179,prime191,h191,prime6653,h6653,True.intro⟩

theorem prime100127901403 : Nat.Prime 100127901403 := by
  apply prime_of_checked 100127901403 2 [2,3,3,263,21150803] (by decide +kernel)
  · exact @power_one 100127901403 2 (100127901403-1) [false,true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100127901403)^((100127901403-1)/2) ≠ 1 :=
      @power_ne_one 100127901403 2 ((100127901403-1)/2) [true,false,true,true,false,true,true,false,true,true,false,false,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 100127901403)^((100127901403-1)/3) ≠ 1 :=
      @power_ne_one 100127901403 2 ((100127901403-1)/3) [false,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,false,false,true,true,true,false,true,false,true,false,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h263 : (2 : ZMod 100127901403)^((100127901403-1)/263) ≠ 1 :=
      @power_ne_one 100127901403 2 ((100127901403-1)/263) [false,true,true,false,true,false,true,true,true,false,true,true,true,true,false,false,true,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h21150803 : (2 : ZMod 100127901403)^((100127901403-1)/21150803) ≠ 1 :=
      @power_ne_one 100127901403 2 ((100127901403-1)/21150803) [false,true,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime263,h263,prime21150803,h21150803,True.intro⟩

theorem prime100230242339 : Nat.Prime 100230242339 := by
  apply prime_of_checked 100230242339 2 [2,51973,964253] (by decide +kernel)
  · exact @power_one 100230242339 2 (100230242339-1) [false,true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100230242339)^((100230242339-1)/2) ≠ 1 :=
      @power_ne_one 100230242339 2 ((100230242339-1)/2) [true,false,false,false,true,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true,true,false,false,false,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h51973 : (2 : ZMod 100230242339)^((100230242339-1)/51973) ≠ 1 :=
      @power_ne_one 100230242339 2 ((100230242339-1)/51973) [false,true,false,true,true,true,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h964253 : (2 : ZMod 100230242339)^((100230242339-1)/964253) ≠ 1 :=
      @power_ne_one 100230242339 2 ((100230242339-1)/964253) [false,true,false,true,false,false,false,false,false,true,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime51973,h51973,prime964253,h964253,True.intro⟩

theorem prime100251850879 : Nat.Prime 100251850879 := by
  apply prime_of_checked 100251850879 3 [2,3,3,3,1856515757] (by decide +kernel)
  · exact @power_one 100251850879 3 (100251850879-1) [false,true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100251850879)^((100251850879-1)/2) ≠ 1 :=
      @power_ne_one 100251850879 3 ((100251850879-1)/2) [true,true,true,true,true,true,false,false,false,false,true,true,false,true,true,true,false,false,true,true,true,true,false,true,true,true,false,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100251850879)^((100251850879-1)/3) ≠ 1 :=
      @power_ne_one 100251850879 3 ((100251850879-1)/3) [false,true,false,true,false,true,false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,true,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1856515757 : (3 : ZMod 100251850879)^((100251850879-1)/1856515757) ≠ 1 :=
      @power_ne_one 100251850879 3 ((100251850879-1)/1856515757) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime1856515757,h1856515757,True.intro⟩

theorem prime100270305833 : Nat.Prime 100270305833 := by
  apply prime_of_checked 100270305833 3 [2,2,2,10337,1212517] (by decide +kernel)
  · exact @power_one 100270305833 3 (100270305833-1) [false,false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100270305833)^((100270305833-1)/2) ≠ 1 :=
      @power_ne_one 100270305833 3 ((100270305833-1)/2) [false,false,true,false,true,false,false,false,true,false,false,true,true,true,false,true,true,false,false,true,false,false,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h10337 : (3 : ZMod 100270305833)^((100270305833-1)/10337) ≠ 1 :=
      @power_ne_one 100270305833 3 ((100270305833-1)/10337) [false,false,false,true,false,true,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1212517 : (3 : ZMod 100270305833)^((100270305833-1)/1212517) ≠ 1 :=
      @power_ne_one 100270305833 3 ((100270305833-1)/1212517) [false,false,false,true,false,false,false,false,true,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime10337,h10337,prime1212517,h1212517,True.intro⟩

theorem prime100275494467 : Nat.Prime 100275494467 := by
  apply prime_of_checked 100275494467 7 [2,3,7,17,140441869] (by decide +kernel)
  · exact @power_one 100275494467 7 (100275494467-1) [false,true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 100275494467)^((100275494467-1)/2) ≠ 1 :=
      @power_ne_one 100275494467 7 ((100275494467-1)/2) [true,false,false,false,false,true,false,false,true,true,true,true,false,false,true,false,true,false,false,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 100275494467)^((100275494467-1)/3) ≠ 1 :=
      @power_ne_one 100275494467 7 ((100275494467-1)/3) [false,true,true,false,true,false,false,false,false,true,false,true,false,false,false,true,true,true,false,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 100275494467)^((100275494467-1)/7) ≠ 1 :=
      @power_ne_one 100275494467 7 ((100275494467-1)/7) [false,true,true,true,false,true,false,false,true,true,false,true,true,true,false,false,true,true,true,false,true,false,true,true,true,false,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 100275494467)^((100275494467-1)/17) ≠ 1 :=
      @power_ne_one 100275494467 7 ((100275494467-1)/17) [false,true,false,false,false,true,false,false,false,false,true,true,true,false,true,true,false,false,true,false,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h140441869 : (7 : ZMod 100275494467)^((100275494467-1)/140441869) ≠ 1 :=
      @power_ne_one 100275494467 7 ((100275494467-1)/140441869) [false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime17,h17,prime140441869,h140441869,True.intro⟩

theorem prime100275933679 : Nat.Prime 100275933679 := by
  apply prime_of_checked 100275933679 3 [2,3,17,31,31712819] (by decide +kernel)
  · exact @power_one 100275933679 3 (100275933679-1) [false,true,true,true,false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100275933679)^((100275933679-1)/2) ≠ 1 :=
      @power_ne_one 100275933679 3 ((100275933679-1)/2) [true,true,true,false,true,true,true,true,false,false,false,true,false,true,false,true,false,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100275933679)^((100275933679-1)/3) ≠ 1 :=
      @power_ne_one 100275933679 3 ((100275933679-1)/3) [false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,true,true,false,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 100275933679)^((100275933679-1)/17) ≠ 1 :=
      @power_ne_one 100275933679 3 ((100275933679-1)/17) [false,true,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,false,true,false,true,false,false,true,true,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 100275933679)^((100275933679-1)/31) ≠ 1 :=
      @power_ne_one 100275933679 3 ((100275933679-1)/31) [false,true,false,false,true,false,true,false,false,false,false,true,true,true,false,true,true,false,true,true,false,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31712819 : (3 : ZMod 100275933679)^((100275933679-1)/31712819) ≠ 1 :=
      @power_ne_one 100275933679 3 ((100275933679-1)/31712819) [false,true,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime17,h17,prime31,h31,prime31712819,h31712819,True.intro⟩

theorem prime100275980039 : Nat.Prime 100275980039 := by
  apply prime_of_checked 100275980039 7 [2,13,59,151,432907] (by decide +kernel)
  · exact @power_one 100275980039 7 (100275980039-1) [false,true,true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 100275980039)^((100275980039-1)/2) ≠ 1 :=
      @power_ne_one 100275980039 7 ((100275980039-1)/2) [true,true,false,false,false,false,false,true,true,true,false,false,false,false,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 100275980039)^((100275980039-1)/13) ≠ 1 :=
      @power_ne_one 100275980039 7 ((100275980039-1)/13) [false,true,true,true,true,false,false,true,true,true,false,true,true,true,false,false,true,true,false,false,false,false,true,true,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h59 : (7 : ZMod 100275980039)^((100275980039-1)/59) ≠ 1 :=
      @power_ne_one 100275980039 7 ((100275980039-1)/59) [false,true,false,false,true,true,false,true,false,true,false,true,true,true,false,true,true,false,true,true,false,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h151 : (7 : ZMod 100275980039)^((100275980039-1)/151) ≠ 1 :=
      @power_ne_one 100275980039 7 ((100275980039-1)/151) [false,true,false,true,false,true,true,true,true,true,false,true,false,false,false,false,true,false,true,false,true,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h432907 : (7 : ZMod 100275980039)^((100275980039-1)/432907) ≠ 1 :=
      @power_ne_one 100275980039 7 ((100275980039-1)/432907) [false,true,false,false,true,false,true,true,false,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime13,h13,prime59,h59,prime151,h151,prime432907,h432907,True.intro⟩

theorem prime100276007123 : Nat.Prime 100276007123 := by
  apply prime_of_checked 100276007123 2 [2,331,1949,77719] (by decide +kernel)
  · exact @power_one 100276007123 2 (100276007123-1) [false,true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 100276007123)^((100276007123-1)/2) ≠ 1 :=
      @power_ne_one 100276007123 2 ((100276007123-1)/2) [true,false,false,true,false,true,true,false,false,false,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h331 : (2 : ZMod 100276007123)^((100276007123-1)/331) ≠ 1 :=
      @power_ne_one 100276007123 2 ((100276007123-1)/331) [false,true,true,false,true,true,false,false,true,false,false,false,false,true,false,true,false,true,true,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1949 : (2 : ZMod 100276007123)^((100276007123-1)/1949) ≠ 1 :=
      @power_ne_one 100276007123 2 ((100276007123-1)/1949) [false,true,false,true,true,true,true,false,false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h77719 : (2 : ZMod 100276007123)^((100276007123-1)/77719) ≠ 1 :=
      @power_ne_one 100276007123 2 ((100276007123-1)/77719) [false,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime331,h331,prime1949,h1949,prime77719,h77719,True.intro⟩

theorem prime100276008607 : Nat.Prime 100276008607 := by
  apply prime_of_checked 100276008607 3 [2,3,3,47,83,439,3253] (by decide +kernel)
  · exact @power_one 100276008607 3 (100276008607-1) [false,true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 100276008607)^((100276008607-1)/2) ≠ 1 :=
      @power_ne_one 100276008607 3 ((100276008607-1)/2) [true,true,true,true,false,false,true,false,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 100276008607)^((100276008607-1)/3) ≠ 1 :=
      @power_ne_one 100276008607 3 ((100276008607-1)/3) [false,true,false,true,false,false,false,true,true,true,true,false,false,true,false,false,false,true,true,true,false,false,true,false,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (3 : ZMod 100276008607)^((100276008607-1)/47) ≠ 1 :=
      @power_ne_one 100276008607 3 ((100276008607-1)/47) [false,true,false,false,false,false,true,true,true,false,true,true,true,false,false,false,true,true,false,true,false,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h83 : (3 : ZMod 100276008607)^((100276008607-1)/83) ≠ 1 :=
      @power_ne_one 100276008607 3 ((100276008607-1)/83) [false,true,false,true,false,true,false,false,true,true,false,false,true,false,true,true,false,true,false,false,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h439 : (3 : ZMod 100276008607)^((100276008607-1)/439) ≠ 1 :=
      @power_ne_one 100276008607 3 ((100276008607-1)/439) [false,true,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3253 : (3 : ZMod 100276008607)^((100276008607-1)/3253) ≠ 1 :=
      @power_ne_one 100276008607 3 ((100276008607-1)/3253) [false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime47,h47,prime83,h83,prime439,h439,prime3253,h3253,True.intro⟩

theorem prime100276008719 : Nat.Prime 100276008719 := by
  apply prime_of_checked 100276008719 23 [2,23,2179913233] (by decide +kernel)
  · exact @power_one 100276008719 23 (100276008719-1) [false,true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (23 : ZMod 100276008719)^((100276008719-1)/2) ≠ 1 :=
      @power_ne_one 100276008719 23 ((100276008719-1)/2) [true,true,true,false,false,false,false,true,true,true,false,true,true,true,false,false,true,false,true,false,true,true,true,false,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (23 : ZMod 100276008719)^((100276008719-1)/23) ≠ 1 :=
      @power_ne_one 100276008719 23 ((100276008719-1)/23) [false,true,false,false,false,true,false,false,false,false,true,true,false,true,false,true,true,false,true,true,true,false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2179913233 : (23 : ZMod 100276008719)^((100276008719-1)/2179913233) ≠ 1 :=
      @power_ne_one 100276008719 23 ((100276008719-1)/2179913233) [false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime23,h23,prime2179913233,h2179913233,True.intro⟩

theorem prime100293468721 : Nat.Prime 100293468721 := by
  apply prime_of_checked 100293468721 21 [2,2,2,2,3,5,199,257,8171] (by decide +kernel)
  · exact @power_one 100293468721 21 (100293468721-1) [false,false,false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (21 : ZMod 100293468721)^((100293468721-1)/2) ≠ 1 :=
      @power_ne_one 100293468721 21 ((100293468721-1)/2) [false,false,false,true,true,false,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 100293468721)^((100293468721-1)/3) ≠ 1 :=
      @power_ne_one 100293468721 21 ((100293468721-1)/3) [false,false,false,false,true,false,false,false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,false,true,false,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (21 : ZMod 100293468721)^((100293468721-1)/5) ≠ 1 :=
      @power_ne_one 100293468721 21 ((100293468721-1)/5) [false,false,false,false,true,true,true,false,false,false,false,false,false,true,true,false,true,true,true,false,true,false,false,true,true,true,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h199 : (21 : ZMod 100293468721)^((100293468721-1)/199) ≠ 1 :=
      @power_ne_one 100293468721 21 ((100293468721-1)/199) [false,false,false,false,true,false,true,false,false,false,true,true,true,true,false,false,false,true,false,true,false,false,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h257 : (21 : ZMod 100293468721)^((100293468721-1)/257) ≠ 1 :=
      @power_ne_one 100293468721 21 ((100293468721-1)/257) [false,false,false,false,true,true,false,false,false,true,false,false,true,true,false,true,false,true,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h8171 : (21 : ZMod 100293468721)^((100293468721-1)/8171) ≠ 1 :=
      @power_ne_one 100293468721 21 ((100293468721-1)/8171) [false,false,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime5,h5,prime199,h199,prime257,h257,prime8171,h8171,True.intro⟩

theorem prime100332569713 : Nat.Prime 100332569713 := by
  apply prime_of_checked 100332569713 10 [2,2,2,2,3,79,26459011] (by decide +kernel)
  · exact @power_one 100332569713 10 (100332569713-1) [false,false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 100332569713)^((100332569713-1)/2) ≠ 1 :=
      @power_ne_one 100332569713 10 ((100332569713-1)/2) [false,false,false,true,true,true,false,false,false,true,false,false,false,false,true,true,false,false,true,false,false,true,false,false,false,true,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 100332569713)^((100332569713-1)/3) ≠ 1 :=
      @power_ne_one 100332569713 10 ((100332569713-1)/3) [false,false,false,false,true,false,true,true,false,true,true,false,true,false,true,true,true,false,true,true,false,true,true,false,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h79 : (10 : ZMod 100332569713)^((100332569713-1)/79) ≠ 1 :=
      @power_ne_one 100332569713 10 ((100332569713-1)/79) [false,false,false,false,true,false,false,true,false,false,false,true,false,true,false,false,true,true,false,false,true,true,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h26459011 : (10 : ZMod 100332569713)^((100332569713-1)/26459011) ≠ 1 :=
      @power_ne_one 100332569713 10 ((100332569713-1)/26459011) [false,false,false,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime79,h79,prime26459011,h26459011,True.intro⟩

end A154258.ThreePrime316853
