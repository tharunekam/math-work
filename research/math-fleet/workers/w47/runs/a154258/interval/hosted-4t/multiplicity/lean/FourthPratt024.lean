import KernelPratt
import FourthPratt001
import FourthPratt023
import FourthPratt003
import FourthPratt004
import FourthPratt013
import FourthPratt005
import FourthPratt017

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.FourthWindowPrimes
open A154258.KernelPratt

theorem prime_2999566633747 : Nat.Prime 2999566633747 := by
  apply prime_of_checked 2999566633747 2 [2,3,296519,1685989] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999566633747)^((2999566633747-1)/2)≠1 := power_ne_one [true,false,false,true,false,false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2999566633747)^((2999566633747-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,false,false,true,true,false,true,true,false,false,false,true,false,false,false,false,false,false,true,true,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h296519 : (2 : ZMod 2999566633747)^((2999566633747-1)/296519)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,true,true,false,true,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1685989 : (2 : ZMod 2999566633747)^((2999566633747-1)/1685989)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_296519,h296519,prime_1685989,h1685989,True.intro⟩

theorem prime_108439 : Nat.Prime 108439 := by
  apply prime_of_checked 108439 3 [2,3,11,31,53] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 108439)^((108439-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 108439)^((108439-1)/3)≠1 := power_ne_one [false,true,false,false,true,true,false,false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (3 : ZMod 108439)^((108439-1)/11)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h31 : (3 : ZMod 108439)^((108439-1)/31)≠1 := power_ne_one [false,true,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 108439)^((108439-1)/53)≠1 := power_ne_one [false,true,true,true,true,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_11,h11,prime_31,h31,prime_53,h53,True.intro⟩

theorem prime_5011 : Nat.Prime 5011 := by
  decide +kernel

theorem prime_50111 : Nat.Prime 50111 := by
  apply prime_of_checked 50111 17 [2,5,5011] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (17 : ZMod 50111)^((50111-1)/2)≠1 := power_ne_one [true,true,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (17 : ZMod 50111)^((50111-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5011 : (17 : ZMod 50111)^((50111-1)/5011)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_5011,h5011,True.intro⟩

theorem prime_601333 : Nat.Prime 601333 := by
  apply prime_of_checked 601333 2 [2,2,3,50111] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 601333)^((601333-1)/2)≠1 := power_ne_one [false,true,false,true,true,true,true,false,false,true,true,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 601333)^((601333-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,true,true,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h50111 : (2 : ZMod 601333)^((601333-1)/50111)≠1 := power_ne_one [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_50111,h50111,True.intro⟩

theorem prime_2999565662603 : Nat.Prime 2999565662603 := by
  apply prime_of_checked 2999565662603 2 [2,23,108439,601333] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999565662603)^((2999565662603-1)/2)≠1 := power_ne_one [true,false,true,false,false,false,true,true,false,false,true,true,true,false,true,true,true,false,true,false,false,false,false,false,false,true,false,false,true,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (2 : ZMod 2999565662603)^((2999565662603-1)/23)≠1 := power_ne_one [false,true,true,false,false,false,false,false,true,true,true,true,false,true,false,true,false,false,true,false,false,true,true,false,true,false,true,true,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h108439 : (2 : ZMod 2999565662603)^((2999565662603-1)/108439)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h601333 : (2 : ZMod 2999565662603)^((2999565662603-1)/601333)≠1 := power_ne_one [false,true,false,false,false,true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_23,h23,prime_108439,h108439,prime_601333,h601333,True.intro⟩

theorem prime_2222503 : Nat.Prime 2222503 := by
  apply prime_of_checked 2222503 3 [2,3,29,53,241] (by decide +kernel)
  · exact power_one [false,true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2222503)^((2222503-1)/2)≠1 := power_ne_one [true,true,false,false,true,false,true,true,false,false,true,false,true,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2222503)^((2222503-1)/3)≠1 := power_ne_one [false,true,false,false,false,true,true,true,true,false,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (3 : ZMod 2222503)^((2222503-1)/29)≠1 := power_ne_one [false,true,true,true,true,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 2222503)^((2222503-1)/53)≠1 := power_ne_one [false,true,true,true,false,false,true,true,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h241 : (3 : ZMod 2222503)^((2222503-1)/241)≠1 := power_ne_one [false,true,true,false,false,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_29,h29,prime_53,h53,prime_241,h241,True.intro⟩

theorem prime_600075811 : Nat.Prime 600075811 := by
  apply prime_of_checked 600075811 2 [2,3,3,3,5,2222503] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 600075811)^((600075811-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,false,false,true,true,true,false,true,true,false,false,false,true,false,false,false,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 600075811)^((600075811-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,true,false,false,true,false,false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 600075811)^((600075811-1)/5)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,false,false,true,false,false,true,false,true,true,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h2222503 : (2 : ZMod 600075811)^((600075811-1)/2222503)≠1 := power_ne_one [false,true,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_2222503,h2222503,True.intro⟩

theorem prime_2999178903379 : Nat.Prime 2999178903379 := by
  apply prime_of_checked 2999178903379 3 [2,3,7,7,17,600075811] (by decide +kernel)
  · exact power_one [false,true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2999178903379)^((2999178903379-1)/2)≠1 := power_ne_one [true,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,true,true,true,true,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 2999178903379)^((2999178903379-1)/3)≠1 := power_ne_one [false,true,true,false,false,false,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,true,false,false,false,true,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 2999178903379)^((2999178903379-1)/7)≠1 := power_ne_one [false,true,true,true,true,false,false,true,true,false,true,true,false,true,false,false,true,true,false,true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 2999178903379)^((2999178903379-1)/17)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,false,true,true,true,false,false,true,false,false,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h600075811 : (3 : ZMod 2999178903379)^((2999178903379-1)/600075811)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_7,h7,prime_7,h7,prime_17,h17,prime_600075811,h600075811,True.intro⟩

theorem prime_457 : Nat.Prime 457 := by
  decide +kernel

theorem prime_116993 : Nat.Prime 116993 := by
  apply prime_of_checked 116993 3 [2,2,2,2,2,2,2,2,457] (by decide +kernel)
  · exact power_one [false,false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 116993)^((116993-1)/2)≠1 := power_ne_one [false,false,false,false,false,false,false,true,false,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h457 : (3 : ZMod 116993)^((116993-1)/457)≠1 := power_ne_one [false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_457,h457,True.intro⟩

theorem prime_8011 : Nat.Prime 8011 := by
  decide +kernel

theorem prime_80111 : Nat.Prime 80111 := by
  apply prime_of_checked 80111 11 [2,5,8011] (by decide +kernel)
  · exact power_one [false,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 80111)^((80111-1)/2)≠1 := power_ne_one [true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 80111)^((80111-1)/5)≠1 := power_ne_one [false,true,true,false,true,false,false,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h8011 : (11 : ZMod 80111)^((80111-1)/8011)≠1 := power_ne_one [false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_8011,h8011,True.intro⟩

theorem prime_2563553 : Nat.Prime 2563553 := by
  apply prime_of_checked 2563553 3 [2,2,2,2,2,80111] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 2563553)^((2563553-1)/2)≠1 := power_ne_one [false,false,false,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h80111 : (3 : ZMod 2563553)^((2563553-1)/80111)≠1 := power_ne_one [false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_80111,h80111,True.intro⟩

theorem prime_2999177561291 : Nat.Prime 2999177561291 := by
  apply prime_of_checked 2999177561291 2 [2,5,116993,2563553] (by decide +kernel)
  · exact power_one [false,true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999177561291)^((2999177561291-1)/2)≠1 := power_ne_one [true,false,true,false,false,true,true,false,false,true,false,false,false,true,true,true,false,false,true,false,true,true,true,false,false,true,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (2 : ZMod 2999177561291)^((2999177561291-1)/5)≠1 := power_ne_one [false,true,false,false,false,false,true,true,true,false,true,true,false,false,false,true,true,true,false,true,true,true,true,true,false,false,false,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h116993 : (2 : ZMod 2999177561291)^((2999177561291-1)/116993)≠1 := power_ne_one [false,true,false,true,false,false,true,true,false,true,false,true,false,true,false,false,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h2563553 : (2 : ZMod 2999177561291)^((2999177561291-1)/2563553)≠1 := power_ne_one [false,true,false,true,false,false,false,false,false,true,false,true,true,false,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_5,h5,prime_116993,h116993,prime_2563553,h2563553,True.intro⟩

theorem prime_6961 : Nat.Prime 6961 := by
  decide +kernel

theorem prime_797 : Nat.Prime 797 := by
  decide +kernel

theorem prime_11159 : Nat.Prime 11159 := by
  apply prime_of_checked 11159 7 [2,7,797] (by decide +kernel)
  · exact power_one [false,true,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (7 : ZMod 11159)^((11159-1)/2)≠1 := power_ne_one [true,true,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (7 : ZMod 11159)^((11159-1)/7)≠1 := power_ne_one [false,true,false,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h797 : (7 : ZMod 11159)^((11159-1)/797)≠1 := power_ne_one [false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_7,h7,prime_797,h797,True.intro⟩

theorem prime_2999139819391 : Nat.Prime 2999139819391 := by
  apply prime_of_checked 2999139819391 11 [2,3,3,3,5,11,13,6961,11159] (by decide +kernel)
  · exact power_one [false,true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (11 : ZMod 2999139819391)^((2999139819391-1)/2)≠1 := power_ne_one [true,true,true,true,true,true,false,true,true,true,true,true,false,true,true,true,false,false,true,false,true,false,true,false,true,false,true,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 2999139819391)^((2999139819391-1)/3)≠1 := power_ne_one [false,true,false,true,false,true,false,false,true,false,true,false,true,true,true,true,true,false,true,true,false,false,false,true,true,true,false,false,false,false,true,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 2999139819391)^((2999139819391-1)/5)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,true,true,true,false,true,false,false,false,false,true,false,false,false,true,false,false,false,true,false,true,false,true,true,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (11 : ZMod 2999139819391)^((2999139819391-1)/11)≠1 := power_ne_one [false,true,false,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true,true,false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 2999139819391)^((2999139819391-1)/13)≠1 := power_ne_one [false,true,true,false,true,true,true,true,true,true,true,true,true,false,true,false,true,false,false,true,true,true,true,true,false,true,true,false,true,true,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6961 : (11 : ZMod 2999139819391)^((2999139819391-1)/6961)≠1 := power_ne_one [false,true,true,true,true,false,true,true,true,true,false,true,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11159 : (11 : ZMod 2999139819391)^((2999139819391-1)/11159)≠1 := power_ne_one [false,true,false,false,true,true,false,false,false,false,true,false,false,false,false,false,true,false,true,false,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_3,h3,prime_3,h3,prime_5,h5,prime_11,h11,prime_13,h13,prime_6961,h6961,prime_11159,h11159,True.intro⟩

theorem prime_2203 : Nat.Prime 2203 := by
  decide +kernel

theorem prime_13219 : Nat.Prime 13219 := by
  apply prime_of_checked 13219 3 [2,3,2203] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 13219)^((13219-1)/2)≠1 := power_ne_one [true,false,false,false,true,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 13219)^((13219-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2203 : (3 : ZMod 13219)^((13219-1)/2203)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_2203,h2203,True.intro⟩

theorem prime_1549 : Nat.Prime 1549 := by
  decide +kernel

theorem prime_46471 : Nat.Prime 46471 := by
  apply prime_of_checked 46471 3 [2,3,5,1549] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 46471)^((46471-1)/2)≠1 := power_ne_one [true,true,false,false,false,false,true,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 46471)^((46471-1)/3)≠1 := power_ne_one [false,true,false,false,false,false,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 46471)^((46471-1)/5)≠1 := power_ne_one [false,true,true,true,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1549 : (3 : ZMod 46471)^((46471-1)/1549)≠1 := power_ne_one [false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_5,h5,prime_1549,h1549,True.intro⟩

theorem prime_2999013327419 : Nat.Prime 2999013327419 := by
  apply prime_of_checked 2999013327419 2 [2,2441,13219,46471] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2999013327419)^((2999013327419-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,false,true,false,false,false,false,true,true,true,true,true,true,true,false,false,false,true,true,false,false,false,false,true,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2441 : (2 : ZMod 2999013327419)^((2999013327419-1)/2441)≠1 := power_ne_one [false,true,false,true,false,true,true,true,true,true,false,false,true,true,true,true,false,true,false,true,true,true,false,false,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h13219 : (2 : ZMod 2999013327419)^((2999013327419-1)/13219)≠1 := power_ne_one [false,true,true,true,true,true,true,false,false,false,false,true,false,false,true,true,true,false,true,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h46471 : (2 : ZMod 2999013327419)^((2999013327419-1)/46471)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,true,false,true,true,true,false,true,false,false,false,true,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2441,h2441,prime_13219,h13219,prime_46471,h46471,True.intro⟩

theorem prime_2909 : Nat.Prime 2909 := by
  decide +kernel

theorem prime_4093 : Nat.Prime 4093 := by
  decide +kernel

theorem prime_2998161268897 : Nat.Prime 2998161268897 := by
  apply prime_of_checked 2998161268897 10 [2,2,2,2,2,3,43,61,2909,4093] (by decide +kernel)
  · exact power_one [false,false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (10 : ZMod 2998161268897)^((2998161268897-1)/2)≠1 := power_ne_one [false,false,false,false,true,false,true,false,false,false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,false,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (10 : ZMod 2998161268897)^((2998161268897-1)/3)≠1 := power_ne_one [false,false,false,false,false,true,true,true,false,true,false,true,false,false,true,true,false,false,true,true,true,false,false,false,false,false,false,false,true,true,false,true,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h43 : (10 : ZMod 2998161268897)^((2998161268897-1)/43)≠1 := power_ne_one [false,false,false,false,false,true,true,true,true,false,false,false,true,true,false,false,false,true,false,true,false,true,true,true,true,true,false,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (10 : ZMod 2998161268897)^((2998161268897-1)/61)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,true,false,false,true,false,false,false,true,false,true,false,false,true,true,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h2909 : (10 : ZMod 2998161268897)^((2998161268897-1)/2909)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,false,true,true,true,true,false,false,true,true,true,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4093 : (10 : ZMod 2998161268897)^((2998161268897-1)/4093)≠1 := power_ne_one [false,false,false,false,false,true,false,false,true,false,true,false,true,true,false,false,true,false,false,true,false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_3,h3,prime_43,h43,prime_61,h61,prime_2909,h2909,prime_4093,h4093,True.intro⟩

theorem prime_397 : Nat.Prime 397 := by
  decide +kernel

theorem prime_633613 : Nat.Prime 633613 := by
  apply prime_of_checked 633613 5 [2,2,3,7,19,397] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 633613)^((633613-1)/2)≠1 := power_ne_one [false,true,true,false,false,false,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 633613)^((633613-1)/3)≠1 := power_ne_one [false,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 633613)^((633613-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (5 : ZMod 633613)^((633613-1)/19)≠1 := power_ne_one [false,false,true,false,false,false,true,false,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h397 : (5 : ZMod 633613)^((633613-1)/397)≠1 := power_ne_one [false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_7,h7,prime_19,h19,prime_397,h397,True.intro⟩

theorem prime_2997028774007 : Nat.Prime 2997028774007 := by
  apply prime_of_checked 2997028774007 5 [2,61,137,283,633613] (by decide +kernel)
  · exact power_one [false,true,true,false,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2997028774007)^((2997028774007-1)/2)≠1 := power_ne_one [true,true,false,true,true,true,false,false,false,false,false,false,true,true,true,true,false,true,false,true,false,true,true,false,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (5 : ZMod 2997028774007)^((2997028774007-1)/61)≠1 := power_ne_one [false,true,true,true,false,true,false,true,true,true,false,false,false,false,false,false,true,false,false,true,true,true,true,false,false,false,false,false,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h137 : (5 : ZMod 2997028774007)^((2997028774007-1)/137)≠1 := power_ne_one [false,true,true,false,false,false,true,false,true,true,false,false,false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,false,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h283 : (5 : ZMod 2997028774007)^((2997028774007-1)/283)≠1 := power_ne_one [false,true,false,false,false,false,true,true,false,true,true,true,true,true,false,true,true,false,false,true,true,true,false,false,true,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h633613 : (5 : ZMod 2997028774007)^((2997028774007-1)/633613)≠1 := power_ne_one [false,true,true,true,false,false,true,true,false,false,true,true,false,true,false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_61,h61,prime_137,h137,prime_283,h283,prime_633613,h633613,True.intro⟩

theorem prime_367 : Nat.Prime 367 := by
  decide +kernel

theorem prime_4021 : Nat.Prime 4021 := by
  decide +kernel

theorem prime_112589 : Nat.Prime 112589 := by
  apply prime_of_checked 112589 2 [2,2,7,4021] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 112589)^((112589-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 112589)^((112589-1)/7)≠1 := power_ne_one [false,false,true,false,true,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4021 : (2 : ZMod 112589)^((112589-1)/4021)≠1 := power_ne_one [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_7,h7,prime_4021,h4021,True.intro⟩

theorem prime_92773337 : Nat.Prime 92773337 := by
  apply prime_of_checked 92773337 3 [2,2,2,103,112589] (by decide +kernel)
  · exact power_one [false,false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 92773337)^((92773337-1)/2)≠1 := power_ne_one [false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (3 : ZMod 92773337)^((92773337-1)/103)≠1 := power_ne_one [false,false,false,true,false,true,true,false,false,true,true,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h112589 : (3 : ZMod 92773337)^((92773337-1)/112589)≠1 := power_ne_one [false,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_103,h103,prime_112589,h112589,True.intro⟩

theorem prime_4082026829 : Nat.Prime 4082026829 := by
  apply prime_of_checked 4082026829 2 [2,2,11,92773337] (by decide +kernel)
  · exact power_one [false,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 4082026829)^((4082026829-1)/2)≠1 := power_ne_one [false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (2 : ZMod 4082026829)^((4082026829-1)/11)≠1 := power_ne_one [false,false,true,false,false,true,true,false,true,true,true,true,false,true,true,false,false,true,true,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h92773337 : (2 : ZMod 4082026829)^((4082026829-1)/92773337)≠1 := power_ne_one [false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_11,h11,prime_92773337,h92773337,True.intro⟩

theorem prime_2996207692487 : Nat.Prime 2996207692487 := by
  apply prime_of_checked 2996207692487 5 [2,367,4082026829] (by decide +kernel)
  · exact power_one [false,true,true,false,false,false,true,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 2996207692487)^((2996207692487-1)/2)≠1 := power_ne_one [true,true,false,false,false,true,true,false,true,false,true,false,true,false,false,true,false,true,false,false,true,true,true,true,true,false,true,true,false,false,true,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h367 : (5 : ZMod 2996207692487)^((2996207692487-1)/367)≠1 := power_ne_one [false,true,false,true,true,false,false,true,false,true,false,false,true,false,false,true,true,false,true,true,true,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h4082026829 : (5 : ZMod 2996207692487)^((2996207692487-1)/4082026829)≠1 := power_ne_one [false,true,true,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_367,h367,prime_4082026829,h4082026829,True.intro⟩

theorem prime_3581 : Nat.Prime 3581 := by
  decide +kernel

theorem prime_349 : Nat.Prime 349 := by
  decide +kernel

theorem prime_41183 : Nat.Prime 41183 := by
  apply prime_of_checked 41183 5 [2,59,349] (by decide +kernel)
  · exact power_one [false,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (5 : ZMod 41183)^((41183-1)/2)≠1 := power_ne_one [true,true,true,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h59 : (5 : ZMod 41183)^((41183-1)/59)≠1 := power_ne_one [false,true,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h349 : (5 : ZMod 41183)^((41183-1)/349)≠1 := power_ne_one [false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_59,h59,prime_349,h349,True.intro⟩

theorem prime_247099 : Nat.Prime 247099 := by
  apply prime_of_checked 247099 2 [2,3,41183] (by decide +kernel)
  · exact power_one [false,true,false,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 247099)^((247099-1)/2)≠1 := power_ne_one [true,false,true,true,true,false,false,true,false,true,false,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 247099)^((247099-1)/3)≠1 := power_ne_one [false,true,true,true,true,true,false,true,true,false,false,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h41183 : (2 : ZMod 247099)^((247099-1)/41183)≠1 := power_ne_one [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_41183,h41183,True.intro⟩

theorem prime_10618338229 : Nat.Prime 10618338229 := by
  apply prime_of_checked 10618338229 2 [2,2,3,3581,247099] (by decide +kernel)
  · exact power_one [false,false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 10618338229)^((10618338229-1)/2)≠1 := power_ne_one [false,true,false,true,true,false,true,true,true,false,true,true,true,true,true,false,true,true,false,false,true,true,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 10618338229)^((10618338229-1)/3)≠1 := power_ne_one [false,false,true,true,true,true,false,false,true,false,false,true,false,true,false,true,true,true,true,false,true,true,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3581 : (2 : ZMod 10618338229)^((10618338229-1)/3581)≠1 := power_ne_one [false,false,true,false,false,false,true,true,false,true,true,true,true,true,false,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h247099 : (2 : ZMod 10618338229)^((10618338229-1)/247099)≠1 := power_ne_one [false,false,true,true,true,false,true,true,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_3,h3,prime_3581,h3581,prime_247099,h247099,True.intro⟩

theorem prime_2994371380579 : Nat.Prime 2994371380579 := by
  apply prime_of_checked 2994371380579 2 [2,3,47,10618338229] (by decide +kernel)
  · exact power_one [false,true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (2 : ZMod 2994371380579)^((2994371380579-1)/2)≠1 := power_ne_one [true,false,false,false,true,true,false,true,false,true,false,false,false,true,false,true,false,false,false,true,true,true,false,false,true,true,true,false,true,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 2994371380579)^((2994371380579-1)/3)≠1 := power_ne_one [false,true,true,false,true,true,true,false,false,false,true,true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,false,false,true,true,false,false,false,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h47 : (2 : ZMod 2994371380579)^((2994371380579-1)/47)≠1 := power_ne_one [false,true,true,true,true,true,false,false,false,true,true,false,false,true,true,true,true,false,false,true,false,true,true,false,true,false,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h10618338229 : (2 : ZMod 2994371380579)^((2994371380579-1)/10618338229)≠1 := power_ne_one [false,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_3,h3,prime_47,h47,prime_10618338229,h10618338229,True.intro⟩

theorem prime_160817 : Nat.Prime 160817 := by
  apply prime_of_checked 160817 3 [2,2,2,2,19,23,23] (by decide +kernel)
  · exact power_one [false,false,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  ·
    have h2 : (3 : ZMod 160817)^((160817-1)/2)≠1 := power_ne_one [false,false,false,true,true,false,false,false,false,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 160817)^((160817-1)/19)≠1 := power_ne_one [false,false,false,false,true,false,false,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 160817)^((160817-1)/23)≠1 := power_ne_one [false,false,false,false,true,false,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime_2,h2,prime_2,h2,prime_2,h2,prime_2,h2,prime_19,h19,prime_23,h23,prime_23,h23,True.intro⟩

end A154258.FourthWindowPrimes
