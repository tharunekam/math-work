import Mathlib
import ThreePrime621241C3
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime621241
open A154258.KernelPratt

theorem prime5011 : Nat.Prime 5011 := by
  apply prime_of_checked 5011 2 [2,3,5,167] (by decide +kernel)
  · exact @power_one 5011 2 (5011-1) [false,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5011)^((5011-1)/2) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/2) [true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 5011)^((5011-1)/3) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/3) [false,true,true,false,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5011)^((5011-1)/5) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/5) [false,true,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h167 : (2 : ZMod 5011)^((5011-1)/167) ≠ 1 :=
      @power_ne_one 5011 2 ((5011-1)/167) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime167,h167,True.intro⟩

theorem prime5051 : Nat.Prime 5051 := by
  apply prime_of_checked 5051 2 [2,5,5,101] (by decide +kernel)
  · exact @power_one 5051 2 (5051-1) [false,true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 5051)^((5051-1)/2) ≠ 1 :=
      @power_ne_one 5051 2 ((5051-1)/2) [true,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 5051)^((5051-1)/5) ≠ 1 :=
      @power_ne_one 5051 2 ((5051-1)/5) [false,true,false,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h101 : (2 : ZMod 5051)^((5051-1)/101) ≠ 1 :=
      @power_ne_one 5051 2 ((5051-1)/101) [false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime5,h5,prime101,h101,True.intro⟩

theorem prime5209 : Nat.Prime 5209 := by
  apply prime_of_checked 5209 17 [2,2,2,3,7,31] (by decide +kernel)
  · exact @power_one 5209 17 (5209-1) [false,false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (17 : ZMod 5209)^((5209-1)/2) ≠ 1 :=
      @power_ne_one 5209 17 ((5209-1)/2) [false,false,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (17 : ZMod 5209)^((5209-1)/3) ≠ 1 :=
      @power_ne_one 5209 17 ((5209-1)/3) [false,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (17 : ZMod 5209)^((5209-1)/7) ≠ 1 :=
      @power_ne_one 5209 17 ((5209-1)/7) [false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (17 : ZMod 5209)^((5209-1)/31) ≠ 1 :=
      @power_ne_one 5209 17 ((5209-1)/31) [false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime31,h31,True.intro⟩

theorem prime5323 : Nat.Prime 5323 := by
  apply prime_of_checked 5323 5 [2,3,887] (by decide +kernel)
  · exact @power_one 5323 5 (5323-1) [false,true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 5323)^((5323-1)/2) ≠ 1 :=
      @power_ne_one 5323 5 ((5323-1)/2) [true,false,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 5323)^((5323-1)/3) ≠ 1 :=
      @power_ne_one 5323 5 ((5323-1)/3) [false,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h887 : (5 : ZMod 5323)^((5323-1)/887) ≠ 1 :=
      @power_ne_one 5323 5 ((5323-1)/887) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime887,h887,True.intro⟩

theorem prime5449 : Nat.Prime 5449 := by
  apply prime_of_checked 5449 7 [2,2,2,3,227] (by decide +kernel)
  · exact @power_one 5449 7 (5449-1) [false,false,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5449)^((5449-1)/2) ≠ 1 :=
      @power_ne_one 5449 7 ((5449-1)/2) [false,false,true,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5449)^((5449-1)/3) ≠ 1 :=
      @power_ne_one 5449 7 ((5449-1)/3) [false,false,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h227 : (7 : ZMod 5449)^((5449-1)/227) ≠ 1 :=
      @power_ne_one 5449 7 ((5449-1)/227) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime227,h227,True.intro⟩

theorem prime5743 : Nat.Prime 5743 := by
  apply prime_of_checked 5743 10 [2,3,3,11,29] (by decide +kernel)
  · exact @power_one 5743 10 (5743-1) [false,true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 5743)^((5743-1)/2) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/2) [true,true,true,false,true,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 5743)^((5743-1)/3) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/3) [false,true,false,true,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (10 : ZMod 5743)^((5743-1)/11) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/11) [false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (10 : ZMod 5743)^((5743-1)/29) ≠ 1 :=
      @power_ne_one 5743 10 ((5743-1)/29) [false,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime11,h11,prime29,h29,True.intro⟩

theorem prime5953 : Nat.Prime 5953 := by
  apply prime_of_checked 5953 7 [2,2,2,2,2,2,3,31] (by decide +kernel)
  · exact @power_one 5953 7 (5953-1) [false,false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 5953)^((5953-1)/2) ≠ 1 :=
      @power_ne_one 5953 7 ((5953-1)/2) [false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 5953)^((5953-1)/3) ≠ 1 :=
      @power_ne_one 5953 7 ((5953-1)/3) [false,false,false,false,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 5953)^((5953-1)/31) ≠ 1 :=
      @power_ne_one 5953 7 ((5953-1)/31) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime31,h31,True.intro⟩

theorem prime6271 : Nat.Prime 6271 := by
  apply prime_of_checked 6271 11 [2,3,5,11,19] (by decide +kernel)
  · exact @power_one 6271 11 (6271-1) [false,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 6271)^((6271-1)/2) ≠ 1 :=
      @power_ne_one 6271 11 ((6271-1)/2) [true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 6271)^((6271-1)/3) ≠ 1 :=
      @power_ne_one 6271 11 ((6271-1)/3) [false,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 6271)^((6271-1)/5) ≠ 1 :=
      @power_ne_one 6271 11 ((6271-1)/5) [false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 6271)^((6271-1)/11) ≠ 1 :=
      @power_ne_one 6271 11 ((6271-1)/11) [false,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (11 : ZMod 6271)^((6271-1)/19) ≠ 1 :=
      @power_ne_one 6271 11 ((6271-1)/19) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime19,h19,True.intro⟩

theorem prime6311 : Nat.Prime 6311 := by
  apply prime_of_checked 6311 7 [2,5,631] (by decide +kernel)
  · exact @power_one 6311 7 (6311-1) [false,true,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 6311)^((6311-1)/2) ≠ 1 :=
      @power_ne_one 6311 7 ((6311-1)/2) [true,true,false,false,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 6311)^((6311-1)/5) ≠ 1 :=
      @power_ne_one 6311 7 ((6311-1)/5) [false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h631 : (7 : ZMod 6311)^((6311-1)/631) ≠ 1 :=
      @power_ne_one 6311 7 ((6311-1)/631) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime631,h631,True.intro⟩

theorem prime6397 : Nat.Prime 6397 := by
  apply prime_of_checked 6397 2 [2,2,3,13,41] (by decide +kernel)
  · exact @power_one 6397 2 (6397-1) [false,false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 6397)^((6397-1)/2) ≠ 1 :=
      @power_ne_one 6397 2 ((6397-1)/2) [false,true,true,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 6397)^((6397-1)/3) ≠ 1 :=
      @power_ne_one 6397 2 ((6397-1)/3) [false,false,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 6397)^((6397-1)/13) ≠ 1 :=
      @power_ne_one 6397 2 ((6397-1)/13) [false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (2 : ZMod 6397)^((6397-1)/41) ≠ 1 :=
      @power_ne_one 6397 2 ((6397-1)/41) [false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime13,h13,prime41,h41,True.intro⟩

theorem prime6703 : Nat.Prime 6703 := by
  apply prime_of_checked 6703 5 [2,3,1117] (by decide +kernel)
  · exact @power_one 6703 5 (6703-1) [false,true,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 6703)^((6703-1)/2) ≠ 1 :=
      @power_ne_one 6703 5 ((6703-1)/2) [true,true,true,false,true,false,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 6703)^((6703-1)/3) ≠ 1 :=
      @power_ne_one 6703 5 ((6703-1)/3) [false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1117 : (5 : ZMod 6703)^((6703-1)/1117) ≠ 1 :=
      @power_ne_one 6703 5 ((6703-1)/1117) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1117,h1117,True.intro⟩

theorem prime6793 : Nat.Prime 6793 := by
  apply prime_of_checked 6793 10 [2,2,2,3,283] (by decide +kernel)
  · exact @power_one 6793 10 (6793-1) [false,false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (10 : ZMod 6793)^((6793-1)/2) ≠ 1 :=
      @power_ne_one 6793 10 ((6793-1)/2) [false,false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 6793)^((6793-1)/3) ≠ 1 :=
      @power_ne_one 6793 10 ((6793-1)/3) [false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (10 : ZMod 6793)^((6793-1)/283) ≠ 1 :=
      @power_ne_one 6793 10 ((6793-1)/283) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime283,h283,True.intro⟩

theorem prime7103 : Nat.Prime 7103 := by
  apply prime_of_checked 7103 5 [2,53,67] (by decide +kernel)
  · exact @power_one 7103 5 (7103-1) [false,true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 7103)^((7103-1)/2) ≠ 1 :=
      @power_ne_one 7103 5 ((7103-1)/2) [true,true,true,true,true,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (5 : ZMod 7103)^((7103-1)/53) ≠ 1 :=
      @power_ne_one 7103 5 ((7103-1)/53) [false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h67 : (5 : ZMod 7103)^((7103-1)/67) ≠ 1 :=
      @power_ne_one 7103 5 ((7103-1)/67) [false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime53,h53,prime67,h67,True.intro⟩

theorem prime7517 : Nat.Prime 7517 := by
  apply prime_of_checked 7517 2 [2,2,1879] (by decide +kernel)
  · exact @power_one 7517 2 (7517-1) [false,false,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 7517)^((7517-1)/2) ≠ 1 :=
      @power_ne_one 7517 2 ((7517-1)/2) [false,true,true,true,false,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1879 : (2 : ZMod 7517)^((7517-1)/1879) ≠ 1 :=
      @power_ne_one 7517 2 ((7517-1)/1879) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime1879,h1879,True.intro⟩

theorem prime7529 : Nat.Prime 7529 := by
  apply prime_of_checked 7529 3 [2,2,2,941] (by decide +kernel)
  · exact @power_one 7529 3 (7529-1) [false,false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 7529)^((7529-1)/2) ≠ 1 :=
      @power_ne_one 7529 3 ((7529-1)/2) [false,false,true,false,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h941 : (3 : ZMod 7529)^((7529-1)/941) ≠ 1 :=
      @power_ne_one 7529 3 ((7529-1)/941) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime941,h941,True.intro⟩

theorem prime7639 : Nat.Prime 7639 := by
  apply prime_of_checked 7639 7 [2,3,19,67] (by decide +kernel)
  · exact @power_one 7639 7 (7639-1) [false,true,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 7639)^((7639-1)/2) ≠ 1 :=
      @power_ne_one 7639 7 ((7639-1)/2) [true,true,false,true,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 7639)^((7639-1)/3) ≠ 1 :=
      @power_ne_one 7639 7 ((7639-1)/3) [false,true,false,false,true,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (7 : ZMod 7639)^((7639-1)/19) ≠ 1 :=
      @power_ne_one 7639 7 ((7639-1)/19) [false,true,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h67 : (7 : ZMod 7639)^((7639-1)/67) ≠ 1 :=
      @power_ne_one 7639 7 ((7639-1)/67) [false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime19,h19,prime67,h67,True.intro⟩

theorem prime8011 : Nat.Prime 8011 := by
  apply prime_of_checked 8011 14 [2,3,3,5,89] (by decide +kernel)
  · exact @power_one 8011 14 (8011-1) [false,true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 8011)^((8011-1)/2) ≠ 1 :=
      @power_ne_one 8011 14 ((8011-1)/2) [true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 8011)^((8011-1)/3) ≠ 1 :=
      @power_ne_one 8011 14 ((8011-1)/3) [false,true,true,true,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (14 : ZMod 8011)^((8011-1)/5) ≠ 1 :=
      @power_ne_one 8011 14 ((8011-1)/5) [false,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h89 : (14 : ZMod 8011)^((8011-1)/89) ≠ 1 :=
      @power_ne_one 8011 14 ((8011-1)/89) [false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime89,h89,True.intro⟩

theorem prime8501 : Nat.Prime 8501 := by
  apply prime_of_checked 8501 7 [2,2,5,5,5,17] (by decide +kernel)
  · exact @power_one 8501 7 (8501-1) [false,false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 8501)^((8501-1)/2) ≠ 1 :=
      @power_ne_one 8501 7 ((8501-1)/2) [false,true,false,true,true,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 8501)^((8501-1)/5) ≠ 1 :=
      @power_ne_one 8501 7 ((8501-1)/5) [false,false,true,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (7 : ZMod 8501)^((8501-1)/17) ≠ 1 :=
      @power_ne_one 8501 7 ((8501-1)/17) [false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime5,h5,prime5,h5,prime5,h5,prime17,h17,True.intro⟩

theorem prime8803 : Nat.Prime 8803 := by
  apply prime_of_checked 8803 2 [2,3,3,3,163] (by decide +kernel)
  · exact @power_one 8803 2 (8803-1) [false,true,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 8803)^((8803-1)/2) ≠ 1 :=
      @power_ne_one 8803 2 ((8803-1)/2) [true,false,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 8803)^((8803-1)/3) ≠ 1 :=
      @power_ne_one 8803 2 ((8803-1)/3) [false,true,true,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h163 : (2 : ZMod 8803)^((8803-1)/163) ≠ 1 :=
      @power_ne_one 8803 2 ((8803-1)/163) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime163,h163,True.intro⟩

theorem prime10867 : Nat.Prime 10867 := by
  apply prime_of_checked 10867 2 [2,3,1811] (by decide +kernel)
  · exact @power_one 10867 2 (10867-1) [false,true,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 10867)^((10867-1)/2) ≠ 1 :=
      @power_ne_one 10867 2 ((10867-1)/2) [true,false,false,true,true,true,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10867)^((10867-1)/3) ≠ 1 :=
      @power_ne_one 10867 2 ((10867-1)/3) [false,true,true,false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1811 : (2 : ZMod 10867)^((10867-1)/1811) ≠ 1 :=
      @power_ne_one 10867 2 ((10867-1)/1811) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1811,h1811,True.intro⟩

theorem prime11161 : Nat.Prime 11161 := by
  apply prime_of_checked 11161 7 [2,2,2,3,3,5,31] (by decide +kernel)
  · exact @power_one 11161 7 (11161-1) [false,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 11161)^((11161-1)/2) ≠ 1 :=
      @power_ne_one 11161 7 ((11161-1)/2) [false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 11161)^((11161-1)/3) ≠ 1 :=
      @power_ne_one 11161 7 ((11161-1)/3) [false,false,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 11161)^((11161-1)/5) ≠ 1 :=
      @power_ne_one 11161 7 ((11161-1)/5) [false,false,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 11161)^((11161-1)/31) ≠ 1 :=
      @power_ne_one 11161 7 ((11161-1)/31) [false,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime31,h31,True.intro⟩

theorem prime11321 : Nat.Prime 11321 := by
  apply prime_of_checked 11321 3 [2,2,2,5,283] (by decide +kernel)
  · exact @power_one 11321 3 (11321-1) [false,false,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11321)^((11321-1)/2) ≠ 1 :=
      @power_ne_one 11321 3 ((11321-1)/2) [false,false,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 11321)^((11321-1)/5) ≠ 1 :=
      @power_ne_one 11321 3 ((11321-1)/5) [false,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (3 : ZMod 11321)^((11321-1)/283) ≠ 1 :=
      @power_ne_one 11321 3 ((11321-1)/283) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime283,h283,True.intro⟩

theorem prime11777 : Nat.Prime 11777 := by
  apply prime_of_checked 11777 3 [2,2,2,2,2,2,2,2,2,23] (by decide +kernel)
  · exact @power_one 11777 3 (11777-1) [false,false,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11777)^((11777-1)/2) ≠ 1 :=
      @power_ne_one 11777 3 ((11777-1)/2) [false,false,false,false,false,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 11777)^((11777-1)/23) ≠ 1 :=
      @power_ne_one 11777 3 ((11777-1)/23) [false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime23,h23,True.intro⟩

theorem prime11831 : Nat.Prime 11831 := by
  apply prime_of_checked 11831 7 [2,5,7,13,13] (by decide +kernel)
  · exact @power_one 11831 7 (11831-1) [false,true,true,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 11831)^((11831-1)/2) ≠ 1 :=
      @power_ne_one 11831 7 ((11831-1)/2) [true,true,false,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 11831)^((11831-1)/5) ≠ 1 :=
      @power_ne_one 11831 7 ((11831-1)/5) [false,true,true,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 11831)^((11831-1)/7) ≠ 1 :=
      @power_ne_one 11831 7 ((11831-1)/7) [false,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (7 : ZMod 11831)^((11831-1)/13) ≠ 1 :=
      @power_ne_one 11831 7 ((11831-1)/13) [false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime7,h7,prime13,h13,prime13,h13,True.intro⟩

theorem prime11959 : Nat.Prime 11959 := by
  apply prime_of_checked 11959 3 [2,3,1993] (by decide +kernel)
  · exact @power_one 11959 3 (11959-1) [false,true,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 11959)^((11959-1)/2) ≠ 1 :=
      @power_ne_one 11959 3 ((11959-1)/2) [true,true,false,true,true,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 11959)^((11959-1)/3) ≠ 1 :=
      @power_ne_one 11959 3 ((11959-1)/3) [false,true,false,false,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h1993 : (3 : ZMod 11959)^((11959-1)/1993) ≠ 1 :=
      @power_ne_one 11959 3 ((11959-1)/1993) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime1993,h1993,True.intro⟩

theorem prime12211 : Nat.Prime 12211 := by
  apply prime_of_checked 12211 2 [2,3,5,11,37] (by decide +kernel)
  · exact @power_one 12211 2 (12211-1) [false,true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 12211)^((12211-1)/2) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/2) [true,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 12211)^((12211-1)/3) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/3) [false,true,true,false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 12211)^((12211-1)/5) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/5) [false,true,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 12211)^((12211-1)/11) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/11) [false,true,true,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (2 : ZMod 12211)^((12211-1)/37) ≠ 1 :=
      @power_ne_one 12211 2 ((12211-1)/37) [false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime11,h11,prime37,h37,True.intro⟩

theorem prime12569 : Nat.Prime 12569 := by
  apply prime_of_checked 12569 3 [2,2,2,1571] (by decide +kernel)
  · exact @power_one 12569 3 (12569-1) [false,false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 12569)^((12569-1)/2) ≠ 1 :=
      @power_ne_one 12569 3 ((12569-1)/2) [false,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1571 : (3 : ZMod 12569)^((12569-1)/1571) ≠ 1 :=
      @power_ne_one 12569 3 ((12569-1)/1571) [false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime1571,h1571,True.intro⟩

theorem prime12973 : Nat.Prime 12973 := by
  apply prime_of_checked 12973 14 [2,2,3,23,47] (by decide +kernel)
  · exact @power_one 12973 14 (12973-1) [false,false,true,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (14 : ZMod 12973)^((12973-1)/2) ≠ 1 :=
      @power_ne_one 12973 14 ((12973-1)/2) [false,true,true,false,true,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (14 : ZMod 12973)^((12973-1)/3) ≠ 1 :=
      @power_ne_one 12973 14 ((12973-1)/3) [false,false,true,false,false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (14 : ZMod 12973)^((12973-1)/23) ≠ 1 :=
      @power_ne_one 12973 14 ((12973-1)/23) [false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h47 : (14 : ZMod 12973)^((12973-1)/47) ≠ 1 :=
      @power_ne_one 12973 14 ((12973-1)/47) [false,false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime23,h23,prime47,h47,True.intro⟩

theorem prime13513 : Nat.Prime 13513 := by
  apply prime_of_checked 13513 5 [2,2,2,3,563] (by decide +kernel)
  · exact @power_one 13513 5 (13513-1) [false,false,false,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 13513)^((13513-1)/2) ≠ 1 :=
      @power_ne_one 13513 5 ((13513-1)/2) [false,false,true,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 13513)^((13513-1)/3) ≠ 1 :=
      @power_ne_one 13513 5 ((13513-1)/3) [false,false,false,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h563 : (5 : ZMod 13513)^((13513-1)/563) ≠ 1 :=
      @power_ne_one 13513 5 ((13513-1)/563) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime563,h563,True.intro⟩

theorem prime14419 : Nat.Prime 14419 := by
  apply prime_of_checked 14419 2 [2,3,3,3,3,89] (by decide +kernel)
  · exact @power_one 14419 2 (14419-1) [false,true,false,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14419)^((14419-1)/2) ≠ 1 :=
      @power_ne_one 14419 2 ((14419-1)/2) [true,false,false,true,false,true,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 14419)^((14419-1)/3) ≠ 1 :=
      @power_ne_one 14419 2 ((14419-1)/3) [false,true,true,false,false,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h89 : (2 : ZMod 14419)^((14419-1)/89) ≠ 1 :=
      @power_ne_one 14419 2 ((14419-1)/89) [false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime3,h3,prime89,h89,True.intro⟩

theorem prime14551 : Nat.Prime 14551 := by
  apply prime_of_checked 14551 3 [2,3,5,5,97] (by decide +kernel)
  · exact @power_one 14551 3 (14551-1) [false,true,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 14551)^((14551-1)/2) ≠ 1 :=
      @power_ne_one 14551 3 ((14551-1)/2) [true,true,false,true,false,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 14551)^((14551-1)/3) ≠ 1 :=
      @power_ne_one 14551 3 ((14551-1)/3) [false,true,false,false,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 14551)^((14551-1)/5) ≠ 1 :=
      @power_ne_one 14551 3 ((14551-1)/5) [false,true,true,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 14551)^((14551-1)/97) ≠ 1 :=
      @power_ne_one 14551 3 ((14551-1)/97) [false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime5,h5,prime97,h97,True.intro⟩

theorem prime14891 : Nat.Prime 14891 := by
  apply prime_of_checked 14891 2 [2,5,1489] (by decide +kernel)
  · exact @power_one 14891 2 (14891-1) [false,true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 14891)^((14891-1)/2) ≠ 1 :=
      @power_ne_one 14891 2 ((14891-1)/2) [true,false,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 14891)^((14891-1)/5) ≠ 1 :=
      @power_ne_one 14891 2 ((14891-1)/5) [false,true,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1489 : (2 : ZMod 14891)^((14891-1)/1489) ≠ 1 :=
      @power_ne_one 14891 2 ((14891-1)/1489) [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime1489,h1489,True.intro⟩

theorem prime15493 : Nat.Prime 15493 := by
  apply prime_of_checked 15493 5 [2,2,3,1291] (by decide +kernel)
  · exact @power_one 15493 5 (15493-1) [false,false,true,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 15493)^((15493-1)/2) ≠ 1 :=
      @power_ne_one 15493 5 ((15493-1)/2) [false,true,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 15493)^((15493-1)/3) ≠ 1 :=
      @power_ne_one 15493 5 ((15493-1)/3) [false,false,true,true,false,true,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h1291 : (5 : ZMod 15493)^((15493-1)/1291) ≠ 1 :=
      @power_ne_one 15493 5 ((15493-1)/1291) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime1291,h1291,True.intro⟩

theorem prime15973 : Nat.Prime 15973 := by
  apply prime_of_checked 15973 7 [2,2,3,11,11,11] (by decide +kernel)
  · exact @power_one 15973 7 (15973-1) [false,false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 15973)^((15973-1)/2) ≠ 1 :=
      @power_ne_one 15973 7 ((15973-1)/2) [false,true,false,false,true,true,false,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 15973)^((15973-1)/3) ≠ 1 :=
      @power_ne_one 15973 7 ((15973-1)/3) [false,false,true,true,false,false,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (7 : ZMod 15973)^((15973-1)/11) ≠ 1 :=
      @power_ne_one 15973 7 ((15973-1)/11) [false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime11,h11,prime11,h11,prime11,h11,True.intro⟩

theorem prime16903 : Nat.Prime 16903 := by
  apply prime_of_checked 16903 3 [2,3,3,3,313] (by decide +kernel)
  · exact @power_one 16903 3 (16903-1) [false,true,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 16903)^((16903-1)/2) ≠ 1 :=
      @power_ne_one 16903 3 ((16903-1)/2) [true,true,false,false,false,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 16903)^((16903-1)/3) ≠ 1 :=
      @power_ne_one 16903 3 ((16903-1)/3) [false,true,false,false,false,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h313 : (3 : ZMod 16903)^((16903-1)/313) ≠ 1 :=
      @power_ne_one 16903 3 ((16903-1)/313) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime313,h313,True.intro⟩

theorem prime17183 : Nat.Prime 17183 := by
  apply prime_of_checked 17183 5 [2,11,11,71] (by decide +kernel)
  · exact @power_one 17183 5 (17183-1) [false,true,true,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 17183)^((17183-1)/2) ≠ 1 :=
      @power_ne_one 17183 5 ((17183-1)/2) [true,true,true,true,false,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 17183)^((17183-1)/11) ≠ 1 :=
      @power_ne_one 17183 5 ((17183-1)/11) [false,true,false,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h71 : (5 : ZMod 17183)^((17183-1)/71) ≠ 1 :=
      @power_ne_one 17183 5 ((17183-1)/71) [false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime11,h11,prime71,h71,True.intro⟩

theorem prime18211 : Nat.Prime 18211 := by
  apply prime_of_checked 18211 7 [2,3,5,607] (by decide +kernel)
  · exact @power_one 18211 7 (18211-1) [false,true,false,false,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 18211)^((18211-1)/2) ≠ 1 :=
      @power_ne_one 18211 7 ((18211-1)/2) [true,false,false,false,true,false,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 18211)^((18211-1)/3) ≠ 1 :=
      @power_ne_one 18211 7 ((18211-1)/3) [false,true,true,false,true,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (7 : ZMod 18211)^((18211-1)/5) ≠ 1 :=
      @power_ne_one 18211 7 ((18211-1)/5) [false,true,false,true,true,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h607 : (7 : ZMod 18211)^((18211-1)/607) ≠ 1 :=
      @power_ne_one 18211 7 ((18211-1)/607) [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime5,h5,prime607,h607,True.intro⟩

theorem prime18679 : Nat.Prime 18679 := by
  apply prime_of_checked 18679 6 [2,3,11,283] (by decide +kernel)
  · exact @power_one 18679 6 (18679-1) [false,true,true,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 18679)^((18679-1)/2) ≠ 1 :=
      @power_ne_one 18679 6 ((18679-1)/2) [true,true,false,true,true,true,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 18679)^((18679-1)/3) ≠ 1 :=
      @power_ne_one 18679 6 ((18679-1)/3) [false,true,false,false,true,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (6 : ZMod 18679)^((18679-1)/11) ≠ 1 :=
      @power_ne_one 18679 6 ((18679-1)/11) [false,true,false,false,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h283 : (6 : ZMod 18679)^((18679-1)/283) ≠ 1 :=
      @power_ne_one 18679 6 ((18679-1)/283) [false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime11,h11,prime283,h283,True.intro⟩

theorem prime18797 : Nat.Prime 18797 := by
  apply prime_of_checked 18797 3 [2,2,37,127] (by decide +kernel)
  · exact @power_one 18797 3 (18797-1) [false,false,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 18797)^((18797-1)/2) ≠ 1 :=
      @power_ne_one 18797 3 ((18797-1)/2) [false,true,true,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h37 : (3 : ZMod 18797)^((18797-1)/37) ≠ 1 :=
      @power_ne_one 18797 3 ((18797-1)/37) [false,false,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (3 : ZMod 18797)^((18797-1)/127) ≠ 1 :=
      @power_ne_one 18797 3 ((18797-1)/127) [false,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime37,h37,prime127,h127,True.intro⟩

theorem prime19559 : Nat.Prime 19559 := by
  apply prime_of_checked 19559 13 [2,7,11,127] (by decide +kernel)
  · exact @power_one 19559 13 (19559-1) [false,true,true,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 19559)^((19559-1)/2) ≠ 1 :=
      @power_ne_one 19559 13 ((19559-1)/2) [true,true,false,false,true,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (13 : ZMod 19559)^((19559-1)/7) ≠ 1 :=
      @power_ne_one 19559 13 ((19559-1)/7) [false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (13 : ZMod 19559)^((19559-1)/11) ≠ 1 :=
      @power_ne_one 19559 13 ((19559-1)/11) [false,true,false,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h127 : (13 : ZMod 19559)^((19559-1)/127) ≠ 1 :=
      @power_ne_one 19559 13 ((19559-1)/127) [false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime7,h7,prime11,h11,prime127,h127,True.intro⟩

end A154258.ThreePrime621241
