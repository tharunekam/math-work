import Mathlib
import ThreePrime316853C5
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace A154258.ThreePrime316853
open A154258.KernelPratt

theorem prime77167 : Nat.Prime 77167 := by
  apply prime_of_checked 77167 21 [2,3,3,3,1429] (by decide +kernel)
  · exact @power_one 77167 21 (77167-1) [false,true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (21 : ZMod 77167)^((77167-1)/2) ≠ 1 :=
      @power_ne_one 77167 21 ((77167-1)/2) [true,true,true,false,true,true,false,true,false,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (21 : ZMod 77167)^((77167-1)/3) ≠ 1 :=
      @power_ne_one 77167 21 ((77167-1)/3) [false,true,false,true,true,true,true,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1429 : (21 : ZMod 77167)^((77167-1)/1429) ≠ 1 :=
      @power_ne_one 77167 21 ((77167-1)/1429) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime1429,h1429,True.intro⟩

theorem prime77719 : Nat.Prime 77719 := by
  apply prime_of_checked 77719 6 [2,3,12953] (by decide +kernel)
  · exact @power_one 77719 6 (77719-1) [false,true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 77719)^((77719-1)/2) ≠ 1 :=
      @power_ne_one 77719 6 ((77719-1)/2) [true,true,false,true,false,false,true,true,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 77719)^((77719-1)/3) ≠ 1 :=
      @power_ne_one 77719 6 ((77719-1)/3) [false,true,false,false,true,true,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12953 : (6 : ZMod 77719)^((77719-1)/12953) ≠ 1 :=
      @power_ne_one 77719 6 ((77719-1)/12953) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime12953,h12953,True.intro⟩

theorem prime80929 : Nat.Prime 80929 := by
  apply prime_of_checked 80929 19 [2,2,2,2,2,3,3,281] (by decide +kernel)
  · exact @power_one 80929 19 (80929-1) [false,false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (19 : ZMod 80929)^((80929-1)/2) ≠ 1 :=
      @power_ne_one 80929 19 ((80929-1)/2) [false,false,false,false,true,false,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (19 : ZMod 80929)^((80929-1)/3) ≠ 1 :=
      @power_ne_one 80929 19 ((80929-1)/3) [false,false,false,false,false,true,true,false,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h281 : (19 : ZMod 80929)^((80929-1)/281) ≠ 1 :=
      @power_ne_one 80929 19 ((80929-1)/281) [false,false,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime281,h281,True.intro⟩

theorem prime90631 : Nat.Prime 90631 := by
  apply prime_of_checked 90631 3 [2,3,3,5,19,53] (by decide +kernel)
  · exact @power_one 90631 3 (90631-1) [false,true,true,false,false,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 90631)^((90631-1)/2) ≠ 1 :=
      @power_ne_one 90631 3 ((90631-1)/2) [true,true,false,false,false,false,false,false,true,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 90631)^((90631-1)/3) ≠ 1 :=
      @power_ne_one 90631 3 ((90631-1)/3) [false,true,false,false,false,false,false,false,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 90631)^((90631-1)/5) ≠ 1 :=
      @power_ne_one 90631 3 ((90631-1)/5) [false,true,true,true,false,false,true,true,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (3 : ZMod 90631)^((90631-1)/19) ≠ 1 :=
      @power_ne_one 90631 3 ((90631-1)/19) [false,true,false,false,false,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h53 : (3 : ZMod 90631)^((90631-1)/53) ≠ 1 :=
      @power_ne_one 90631 3 ((90631-1)/53) [false,true,true,true,false,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime19,h19,prime53,h53,True.intro⟩

theorem prime91283 : Nat.Prime 91283 := by
  apply prime_of_checked 91283 2 [2,45641] (by decide +kernel)
  · exact @power_one 91283 2 (91283-1) [false,true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 91283)^((91283-1)/2) ≠ 1 :=
      @power_ne_one 91283 2 ((91283-1)/2) [true,false,false,true,false,false,true,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h45641 : (2 : ZMod 91283)^((91283-1)/45641) ≠ 1 :=
      @power_ne_one 91283 2 ((91283-1)/45641) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime45641,h45641,True.intro⟩

theorem prime92717 : Nat.Prime 92717 := by
  apply prime_of_checked 92717 2 [2,2,13,1783] (by decide +kernel)
  · exact @power_one 92717 2 (92717-1) [false,false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 92717)^((92717-1)/2) ≠ 1 :=
      @power_ne_one 92717 2 ((92717-1)/2) [false,true,true,false,true,false,false,false,true,false,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h13 : (2 : ZMod 92717)^((92717-1)/13) ≠ 1 :=
      @power_ne_one 92717 2 ((92717-1)/13) [false,false,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1783 : (2 : ZMod 92717)^((92717-1)/1783) ≠ 1 :=
      @power_ne_one 92717 2 ((92717-1)/1783) [false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime13,h13,prime1783,h1783,True.intro⟩

theorem prime98911 : Nat.Prime 98911 := by
  apply prime_of_checked 98911 12 [2,3,3,5,7,157] (by decide +kernel)
  · exact @power_one 98911 12 (98911-1) [false,true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (12 : ZMod 98911)^((98911-1)/2) ≠ 1 :=
      @power_ne_one 98911 12 ((98911-1)/2) [true,true,true,true,false,true,false,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (12 : ZMod 98911)^((98911-1)/3) ≠ 1 :=
      @power_ne_one 98911 12 ((98911-1)/3) [false,true,false,true,false,false,true,true,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (12 : ZMod 98911)^((98911-1)/5) ≠ 1 :=
      @power_ne_one 98911 12 ((98911-1)/5) [false,true,true,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (12 : ZMod 98911)^((98911-1)/7) ≠ 1 :=
      @power_ne_one 98911 12 ((98911-1)/7) [false,true,false,false,true,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h157 : (12 : ZMod 98911)^((98911-1)/157) ≠ 1 :=
      @power_ne_one 98911 12 ((98911-1)/157) [false,true,true,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime5,h5,prime7,h7,prime157,h157,True.intro⟩

theorem prime105673 : Nat.Prime 105673 := by
  apply prime_of_checked 105673 5 [2,2,2,3,7,17,37] (by decide +kernel)
  · exact @power_one 105673 5 (105673-1) [false,false,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 105673)^((105673-1)/2) ≠ 1 :=
      @power_ne_one 105673 5 ((105673-1)/2) [false,false,true,false,false,true,true,false,false,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 105673)^((105673-1)/3) ≠ 1 :=
      @power_ne_one 105673 5 ((105673-1)/3) [false,false,false,true,true,false,false,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 105673)^((105673-1)/7) ≠ 1 :=
      @power_ne_one 105673 5 ((105673-1)/7) [false,false,false,true,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 105673)^((105673-1)/17) ≠ 1 :=
      @power_ne_one 105673 5 ((105673-1)/17) [false,false,false,true,false,false,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h37 : (5 : ZMod 105673)^((105673-1)/37) ≠ 1 :=
      @power_ne_one 105673 5 ((105673-1)/37) [false,false,false,true,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime17,h17,prime37,h37,True.intro⟩

theorem prime109589 : Nat.Prime 109589 := by
  apply prime_of_checked 109589 2 [2,2,27397] (by decide +kernel)
  · exact @power_one 109589 2 (109589-1) [false,false,true,false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 109589)^((109589-1)/2) ≠ 1 :=
      @power_ne_one 109589 2 ((109589-1)/2) [false,true,false,true,false,false,false,false,false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h27397 : (2 : ZMod 109589)^((109589-1)/27397) ≠ 1 :=
      @power_ne_one 109589 2 ((109589-1)/27397) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime27397,h27397,True.intro⟩

theorem prime111521 : Nat.Prime 111521 := by
  apply prime_of_checked 111521 3 [2,2,2,2,2,5,17,41] (by decide +kernel)
  · exact @power_one 111521 3 (111521-1) [false,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 111521)^((111521-1)/2) ≠ 1 :=
      @power_ne_one 111521 3 ((111521-1)/2) [false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 111521)^((111521-1)/5) ≠ 1 :=
      @power_ne_one 111521 3 ((111521-1)/5) [false,false,false,false,false,true,false,false,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 111521)^((111521-1)/17) ≠ 1 :=
      @power_ne_one 111521 3 ((111521-1)/17) [false,false,false,false,false,true,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h41 : (3 : ZMod 111521)^((111521-1)/41) ≠ 1 :=
      @power_ne_one 111521 3 ((111521-1)/41) [false,false,false,false,false,true,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime17,h17,prime41,h41,True.intro⟩

theorem prime114967 : Nat.Prime 114967 := by
  apply prime_of_checked 114967 3 [2,3,3,3,2129] (by decide +kernel)
  · exact @power_one 114967 3 (114967-1) [false,true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 114967)^((114967-1)/2) ≠ 1 :=
      @power_ne_one 114967 3 ((114967-1)/2) [true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 114967)^((114967-1)/3) ≠ 1 :=
      @power_ne_one 114967 3 ((114967-1)/3) [false,true,false,false,true,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h2129 : (3 : ZMod 114967)^((114967-1)/2129) ≠ 1 :=
      @power_ne_one 114967 3 ((114967-1)/2129) [false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime2129,h2129,True.intro⟩

theorem prime125711 : Nat.Prime 125711 := by
  apply prime_of_checked 125711 11 [2,5,13,967] (by decide +kernel)
  · exact @power_one 125711 11 (125711-1) [false,true,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 125711)^((125711-1)/2) ≠ 1 :=
      @power_ne_one 125711 11 ((125711-1)/2) [true,true,true,false,false,false,false,true,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (11 : ZMod 125711)^((125711-1)/5) ≠ 1 :=
      @power_ne_one 125711 11 ((125711-1)/5) [false,true,true,false,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h13 : (11 : ZMod 125711)^((125711-1)/13) ≠ 1 :=
      @power_ne_one 125711 11 ((125711-1)/13) [false,true,true,false,false,false,true,true,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h967 : (11 : ZMod 125711)^((125711-1)/967) ≠ 1 :=
      @power_ne_one 125711 11 ((125711-1)/967) [false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime5,h5,prime13,h13,prime967,h967,True.intro⟩

theorem prime132329 : Nat.Prime 132329 := by
  apply prime_of_checked 132329 3 [2,2,2,7,17,139] (by decide +kernel)
  · exact @power_one 132329 3 (132329-1) [false,false,false,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 132329)^((132329-1)/2) ≠ 1 :=
      @power_ne_one 132329 3 ((132329-1)/2) [false,false,true,false,true,true,true,false,false,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 132329)^((132329-1)/7) ≠ 1 :=
      @power_ne_one 132329 3 ((132329-1)/7) [false,false,false,true,true,false,true,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (3 : ZMod 132329)^((132329-1)/17) ≠ 1 :=
      @power_ne_one 132329 3 ((132329-1)/17) [false,false,false,true,false,true,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h139 : (3 : ZMod 132329)^((132329-1)/139) ≠ 1 :=
      @power_ne_one 132329 3 ((132329-1)/139) [false,false,false,true,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime17,h17,prime139,h139,True.intro⟩

theorem prime133877 : Nat.Prime 133877 := by
  apply prime_of_checked 133877 2 [2,2,33469] (by decide +kernel)
  · exact @power_one 133877 2 (133877-1) [false,false,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 133877)^((133877-1)/2) ≠ 1 :=
      @power_ne_one 133877 2 ((133877-1)/2) [false,true,false,true,true,true,true,false,true,false,true,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h33469 : (2 : ZMod 133877)^((133877-1)/33469) ≠ 1 :=
      @power_ne_one 133877 2 ((133877-1)/33469) [false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime33469,h33469,True.intro⟩

theorem prime136607 : Nat.Prime 136607 := by
  apply prime_of_checked 136607 5 [2,167,409] (by decide +kernel)
  · exact @power_one 136607 5 (136607-1) [false,true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 136607)^((136607-1)/2) ≠ 1 :=
      @power_ne_one 136607 5 ((136607-1)/2) [true,true,true,true,false,false,true,true,false,true,false,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h167 : (5 : ZMod 136607)^((136607-1)/167) ≠ 1 :=
      @power_ne_one 136607 5 ((136607-1)/167) [false,true,false,false,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h409 : (5 : ZMod 136607)^((136607-1)/409) ≠ 1 :=
      @power_ne_one 136607 5 ((136607-1)/409) [false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime167,h167,prime409,h409,True.intro⟩

theorem prime150907 : Nat.Prime 150907 := by
  apply prime_of_checked 150907 2 [2,3,7,3593] (by decide +kernel)
  · exact @power_one 150907 2 (150907-1) [false,true,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 150907)^((150907-1)/2) ≠ 1 :=
      @power_ne_one 150907 2 ((150907-1)/2) [true,false,true,true,true,true,false,true,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 150907)^((150907-1)/3) ≠ 1 :=
      @power_ne_one 150907 2 ((150907-1)/3) [false,true,true,true,true,true,true,false,false,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 150907)^((150907-1)/7) ≠ 1 :=
      @power_ne_one 150907 2 ((150907-1)/7) [false,true,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3593 : (2 : ZMod 150907)^((150907-1)/3593) ≠ 1 :=
      @power_ne_one 150907 2 ((150907-1)/3593) [false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime7,h7,prime3593,h3593,True.intro⟩

theorem prime169369 : Nat.Prime 169369 := by
  apply prime_of_checked 169369 11 [2,2,2,3,7057] (by decide +kernel)
  · exact @power_one 169369 11 (169369-1) [false,false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (11 : ZMod 169369)^((169369-1)/2) ≠ 1 :=
      @power_ne_one 169369 11 ((169369-1)/2) [false,false,true,true,false,false,true,true,false,true,false,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (11 : ZMod 169369)^((169369-1)/3) ≠ 1 :=
      @power_ne_one 169369 11 ((169369-1)/3) [false,false,false,true,false,false,false,true,false,false,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7057 : (11 : ZMod 169369)^((169369-1)/7057) ≠ 1 :=
      @power_ne_one 169369 11 ((169369-1)/7057) [false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7057,h7057,True.intro⟩

theorem prime181063 : Nat.Prime 181063 := by
  apply prime_of_checked 181063 5 [2,3,3,3,7,479] (by decide +kernel)
  · exact @power_one 181063 5 (181063-1) [false,true,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 181063)^((181063-1)/2) ≠ 1 :=
      @power_ne_one 181063 5 ((181063-1)/2) [true,true,false,false,false,true,false,true,true,false,false,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 181063)^((181063-1)/3) ≠ 1 :=
      @power_ne_one 181063 5 ((181063-1)/3) [false,true,false,false,false,false,true,true,true,true,false,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 181063)^((181063-1)/7) ≠ 1 :=
      @power_ne_one 181063 5 ((181063-1)/7) [false,true,false,true,false,false,false,false,true,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h479 : (5 : ZMod 181063)^((181063-1)/479) ≠ 1 :=
      @power_ne_one 181063 5 ((181063-1)/479) [false,true,false,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime7,h7,prime479,h479,True.intro⟩

theorem prime222347 : Nat.Prime 222347 := by
  apply prime_of_checked 222347 2 [2,107,1039] (by decide +kernel)
  · exact @power_one 222347 2 (222347-1) [false,true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 222347)^((222347-1)/2) ≠ 1 :=
      @power_ne_one 222347 2 ((222347-1)/2) [true,false,true,false,false,false,true,false,false,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h107 : (2 : ZMod 222347)^((222347-1)/107) ≠ 1 :=
      @power_ne_one 222347 2 ((222347-1)/107) [false,true,true,true,true,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h1039 : (2 : ZMod 222347)^((222347-1)/1039) ≠ 1 :=
      @power_ne_one 222347 2 ((222347-1)/1039) [false,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime107,h107,prime1039,h1039,True.intro⟩

theorem prime224897 : Nat.Prime 224897 := by
  apply prime_of_checked 224897 3 [2,2,2,2,2,2,2,7,251] (by decide +kernel)
  · exact @power_one 224897 3 (224897-1) [false,false,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 224897)^((224897-1)/2) ≠ 1 :=
      @power_ne_one 224897 3 ((224897-1)/2) [false,false,false,false,false,false,true,false,true,true,true,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (3 : ZMod 224897)^((224897-1)/7) ≠ 1 :=
      @power_ne_one 224897 3 ((224897-1)/7) [false,false,false,false,false,false,false,true,true,false,true,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h251 : (3 : ZMod 224897)^((224897-1)/251) ≠ 1 :=
      @power_ne_one 224897 3 ((224897-1)/251) [false,false,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime7,h7,prime251,h251,True.intro⟩

theorem prime230189 : Nat.Prime 230189 := by
  apply prime_of_checked 230189 2 [2,2,7,8221] (by decide +kernel)
  · exact @power_one 230189 2 (230189-1) [false,false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 230189)^((230189-1)/2) ≠ 1 :=
      @power_ne_one 230189 2 ((230189-1)/2) [false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (2 : ZMod 230189)^((230189-1)/7) ≠ 1 :=
      @power_ne_one 230189 2 ((230189-1)/7) [false,false,true,false,true,true,true,false,false,false,false,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h8221 : (2 : ZMod 230189)^((230189-1)/8221) ≠ 1 :=
      @power_ne_one 230189 2 ((230189-1)/8221) [false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime7,h7,prime8221,h8221,True.intro⟩

theorem prime235009 : Nat.Prime 235009 := by
  apply prime_of_checked 235009 13 [2,2,2,2,2,2,2,2,2,3,3,3,17] (by decide +kernel)
  · exact @power_one 235009 13 (235009-1) [false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 235009)^((235009-1)/2) ≠ 1 :=
      @power_ne_one 235009 13 ((235009-1)/2) [false,false,false,false,false,false,false,false,true,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (13 : ZMod 235009)^((235009-1)/3) ≠ 1 :=
      @power_ne_one 235009 13 ((235009-1)/3) [false,false,false,false,false,false,false,false,false,true,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h17 : (13 : ZMod 235009)^((235009-1)/17) ≠ 1 :=
      @power_ne_one 235009 13 ((235009-1)/17) [false,false,false,false,false,false,false,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime3,h3,prime3,h3,prime17,h17,True.intro⟩

theorem prime236681 : Nat.Prime 236681 := by
  apply prime_of_checked 236681 3 [2,2,2,5,61,97] (by decide +kernel)
  · exact @power_one 236681 3 (236681-1) [false,false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 236681)^((236681-1)/2) ≠ 1 :=
      @power_ne_one 236681 3 ((236681-1)/2) [false,false,true,false,false,false,true,false,false,true,true,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 236681)^((236681-1)/5) ≠ 1 :=
      @power_ne_one 236681 3 ((236681-1)/5) [false,false,false,true,false,true,true,true,false,false,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h61 : (3 : ZMod 236681)^((236681-1)/61) ≠ 1 :=
      @power_ne_one 236681 3 ((236681-1)/61) [false,false,false,true,false,true,false,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h97 : (3 : ZMod 236681)^((236681-1)/97) ≠ 1 :=
      @power_ne_one 236681 3 ((236681-1)/97) [false,false,false,true,false,false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime61,h61,prime97,h97,True.intro⟩

theorem prime275321 : Nat.Prime 275321 := by
  apply prime_of_checked 275321 3 [2,2,2,5,6883] (by decide +kernel)
  · exact @power_one 275321 3 (275321-1) [false,false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 275321)^((275321-1)/2) ≠ 1 :=
      @power_ne_one 275321 3 ((275321-1)/2) [false,false,true,true,true,true,false,true,true,false,false,true,true,false,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 275321)^((275321-1)/5) ≠ 1 :=
      @power_ne_one 275321 3 ((275321-1)/5) [false,false,false,true,true,false,false,false,true,true,true,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h6883 : (3 : ZMod 275321)^((275321-1)/6883) ≠ 1 :=
      @power_ne_one 275321 3 ((275321-1)/6883) [false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime6883,h6883,True.intro⟩

theorem prime280339 : Nat.Prime 280339 := by
  apply prime_of_checked 280339 3 [2,3,46723] (by decide +kernel)
  · exact @power_one 280339 3 (280339-1) [false,true,false,false,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 280339)^((280339-1)/2) ≠ 1 :=
      @power_ne_one 280339 3 ((280339-1)/2) [true,false,false,true,false,false,false,true,true,true,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 280339)^((280339-1)/3) ≠ 1 :=
      @power_ne_one 280339 3 ((280339-1)/3) [false,true,true,false,false,false,false,false,true,false,true,true,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h46723 : (3 : ZMod 280339)^((280339-1)/46723) ≠ 1 :=
      @power_ne_one 280339 3 ((280339-1)/46723) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime46723,h46723,True.intro⟩

theorem prime282239 : Nat.Prime 282239 := by
  apply prime_of_checked 282239 22 [2,11,12829] (by decide +kernel)
  · exact @power_one 282239 22 (282239-1) [false,true,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (22 : ZMod 282239)^((282239-1)/2) ≠ 1 :=
      @power_ne_one 282239 22 ((282239-1)/2) [true,true,true,true,true,true,false,false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h11 : (22 : ZMod 282239)^((282239-1)/11) ≠ 1 :=
      @power_ne_one 282239 22 ((282239-1)/11) [false,true,false,true,true,true,false,false,false,false,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12829 : (22 : ZMod 282239)^((282239-1)/12829) ≠ 1 :=
      @power_ne_one 282239 22 ((282239-1)/12829) [false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime11,h11,prime12829,h12829,True.intro⟩

theorem prime293989 : Nat.Prime 293989 := by
  apply prime_of_checked 293989 2 [2,2,3,24499] (by decide +kernel)
  · exact @power_one 293989 2 (293989-1) [false,false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 293989)^((293989-1)/2) ≠ 1 :=
      @power_ne_one 293989 2 ((293989-1)/2) [false,true,false,false,true,true,false,false,false,true,true,true,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 293989)^((293989-1)/3) ≠ 1 :=
      @power_ne_one 293989 2 ((293989-1)/3) [false,false,true,true,false,false,true,true,false,true,true,true,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h24499 : (2 : ZMod 293989)^((293989-1)/24499) ≠ 1 :=
      @power_ne_one 293989 2 ((293989-1)/24499) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime24499,h24499,True.intro⟩

theorem prime306529 : Nat.Prime 306529 := by
  apply prime_of_checked 306529 7 [2,2,2,2,2,3,31,103] (by decide +kernel)
  · exact @power_one 306529 7 (306529-1) [false,false,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (7 : ZMod 306529)^((306529-1)/2) ≠ 1 :=
      @power_ne_one 306529 7 ((306529-1)/2) [false,false,false,false,true,true,false,true,false,true,true,false,true,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (7 : ZMod 306529)^((306529-1)/3) ≠ 1 :=
      @power_ne_one 306529 7 ((306529-1)/3) [false,false,false,false,false,true,false,false,true,true,true,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h31 : (7 : ZMod 306529)^((306529-1)/31) ≠ 1 :=
      @power_ne_one 306529 7 ((306529-1)/31) [false,false,false,false,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h103 : (7 : ZMod 306529)^((306529-1)/103) ≠ 1 :=
      @power_ne_one 306529 7 ((306529-1)/103) [false,false,false,false,false,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime31,h31,prime103,h103,True.intro⟩

theorem prime316853 : Nat.Prime 316853 := by
  apply prime_of_checked 316853 2 [2,2,113,701] (by decide +kernel)
  · exact @power_one 316853 2 (316853-1) [false,false,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 316853)^((316853-1)/2) ≠ 1 :=
      @power_ne_one 316853 2 ((316853-1)/2) [false,true,false,true,true,false,true,true,false,true,false,true,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h113 : (2 : ZMod 316853)^((316853-1)/113) ≠ 1 :=
      @power_ne_one 316853 2 ((316853-1)/113) [false,false,true,false,true,true,true,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h701 : (2 : ZMod 316853)^((316853-1)/701) ≠ 1 :=
      @power_ne_one 316853 2 ((316853-1)/701) [false,false,true,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime113,h113,prime701,h701,True.intro⟩

theorem prime342337 : Nat.Prime 342337 := by
  apply prime_of_checked 342337 5 [2,2,2,2,2,2,3,1783] (by decide +kernel)
  · exact @power_one 342337 5 (342337-1) [false,false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 342337)^((342337-1)/2) ≠ 1 :=
      @power_ne_one 342337 5 ((342337-1)/2) [false,false,false,false,false,true,false,true,false,false,true,true,true,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 342337)^((342337-1)/3) ≠ 1 :=
      @power_ne_one 342337 5 ((342337-1)/3) [false,false,false,false,false,false,true,true,true,false,true,true,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h1783 : (5 : ZMod 342337)^((342337-1)/1783) ≠ 1 :=
      @power_ne_one 342337 5 ((342337-1)/1783) [false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime1783,h1783,True.intro⟩

theorem prime345577 : Nat.Prime 345577 := by
  apply prime_of_checked 345577 5 [2,2,2,3,7,11,11,17] (by decide +kernel)
  · exact @power_one 345577 5 (345577-1) [false,false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 345577)^((345577-1)/2) ≠ 1 :=
      @power_ne_one 345577 5 ((345577-1)/2) [false,false,true,false,true,true,true,true,false,true,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 345577)^((345577-1)/3) ≠ 1 :=
      @power_ne_one 345577 5 ((345577-1)/3) [false,false,false,true,true,true,true,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7 : (5 : ZMod 345577)^((345577-1)/7) ≠ 1 :=
      @power_ne_one 345577 5 ((345577-1)/7) [false,false,false,true,true,false,true,true,false,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h11 : (5 : ZMod 345577)^((345577-1)/11) ≠ 1 :=
      @power_ne_one 345577 5 ((345577-1)/11) [false,false,false,true,true,true,false,true,false,true,false,true,true,true,true] (by decide +kernel) (by decide +kernel)
    have h17 : (5 : ZMod 345577)^((345577-1)/17) ≠ 1 :=
      @power_ne_one 345577 5 ((345577-1)/17) [false,false,false,true,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime7,h7,prime11,h11,prime11,h11,prime17,h17,True.intro⟩

theorem prime364669 : Nat.Prime 364669 := by
  apply prime_of_checked 364669 2 [2,2,3,30389] (by decide +kernel)
  · exact @power_one 364669 2 (364669-1) [false,false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 364669)^((364669-1)/2) ≠ 1 :=
      @power_ne_one 364669 2 ((364669-1)/2) [false,true,true,true,true,true,false,false,false,false,false,true,false,false,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (2 : ZMod 364669)^((364669-1)/3) ≠ 1 :=
      @power_ne_one 364669 2 ((364669-1)/3) [false,false,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h30389 : (2 : ZMod 364669)^((364669-1)/30389) ≠ 1 :=
      @power_ne_one 364669 2 ((364669-1)/30389) [false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime3,h3,prime30389,h30389,True.intro⟩

theorem prime384599 : Nat.Prime 384599 := by
  apply prime_of_checked 384599 13 [2,19,29,349] (by decide +kernel)
  · exact @power_one 384599 13 (384599-1) [false,true,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (13 : ZMod 384599)^((384599-1)/2) ≠ 1 :=
      @power_ne_one 384599 13 ((384599-1)/2) [true,true,false,true,false,true,false,false,true,true,true,true,false,true,true,true,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (13 : ZMod 384599)^((384599-1)/19) ≠ 1 :=
      @power_ne_one 384599 13 ((384599-1)/19) [false,true,false,false,true,false,false,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h29 : (13 : ZMod 384599)^((384599-1)/29) ≠ 1 :=
      @power_ne_one 384599 13 ((384599-1)/29) [false,true,true,true,false,false,true,true,true,true,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h349 : (13 : ZMod 384599)^((384599-1)/349) ≠ 1 :=
      @power_ne_one 384599 13 ((384599-1)/349) [false,true,true,true,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime19,h19,prime29,h29,prime349,h349,True.intro⟩

theorem prime401321 : Nat.Prime 401321 := by
  apply prime_of_checked 401321 3 [2,2,2,5,79,127] (by decide +kernel)
  · exact @power_one 401321 3 (401321-1) [false,false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 401321)^((401321-1)/2) ≠ 1 :=
      @power_ne_one 401321 3 ((401321-1)/2) [false,false,true,false,true,false,true,true,true,true,true,true,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h5 : (3 : ZMod 401321)^((401321-1)/5) ≠ 1 :=
      @power_ne_one 401321 3 ((401321-1)/5) [false,false,false,true,false,false,false,true,true,false,false,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h79 : (3 : ZMod 401321)^((401321-1)/79) ≠ 1 :=
      @power_ne_one 401321 3 ((401321-1)/79) [false,false,false,true,true,false,true,true,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h127 : (3 : ZMod 401321)^((401321-1)/127) ≠ 1 :=
      @power_ne_one 401321 3 ((401321-1)/127) [false,false,false,true,true,false,true,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime5,h5,prime79,h79,prime127,h127,True.intro⟩

theorem prime432907 : Nat.Prime 432907 := by
  apply prime_of_checked 432907 3 [2,3,23,3137] (by decide +kernel)
  · exact @power_one 432907 3 (432907-1) [false,true,false,true,false,false,false,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (3 : ZMod 432907)^((432907-1)/2) ≠ 1 :=
      @power_ne_one 432907 3 ((432907-1)/2) [true,false,true,false,false,false,false,true,true,false,true,true,false,false,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h3 : (3 : ZMod 432907)^((432907-1)/3) ≠ 1 :=
      @power_ne_one 432907 3 ((432907-1)/3) [false,true,true,true,false,true,false,true,true,true,false,false,true,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h23 : (3 : ZMod 432907)^((432907-1)/23) ≠ 1 :=
      @power_ne_one 432907 3 ((432907-1)/23) [false,true,true,false,false,false,false,true,true,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3137 : (3 : ZMod 432907)^((432907-1)/3137) ≠ 1 :=
      @power_ne_one 432907 3 ((432907-1)/3137) [false,true,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime23,h23,prime3137,h3137,True.intro⟩

theorem prime460379 : Nat.Prime 460379 := by
  apply prime_of_checked 460379 2 [2,230189] (by decide +kernel)
  · exact @power_one 460379 2 (460379-1) [false,true,false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 460379)^((460379-1)/2) ≠ 1 :=
      @power_ne_one 460379 2 ((460379-1)/2) [true,false,true,true,false,true,false,false,true,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h230189 : (2 : ZMod 460379)^((460379-1)/230189) ≠ 1 :=
      @power_ne_one 460379 2 ((460379-1)/230189) [false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime230189,h230189,True.intro⟩

theorem prime557309 : Nat.Prime 557309 := by
  apply prime_of_checked 557309 2 [2,2,19,7333] (by decide +kernel)
  · exact @power_one 557309 2 (557309-1) [false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (2 : ZMod 557309)^((557309-1)/2) ≠ 1 :=
      @power_ne_one 557309 2 ((557309-1)/2) [false,true,true,true,true,true,true,false,false,false,false,false,false,false,true,false,false,false,true] (by decide +kernel) (by decide +kernel)
    have h19 : (2 : ZMod 557309)^((557309-1)/19) ≠ 1 :=
      @power_ne_one 557309 2 ((557309-1)/19) [false,false,true,false,true,false,false,true,false,true,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h7333 : (2 : ZMod 557309)^((557309-1)/7333) ≠ 1 :=
      @power_ne_one 557309 2 ((557309-1)/7333) [false,false,true,true,false,false,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime19,h19,prime7333,h7333,True.intro⟩

theorem prime594193 : Nat.Prime 594193 := by
  apply prime_of_checked 594193 5 [2,2,2,2,3,12379] (by decide +kernel)
  · exact @power_one 594193 5 (594193-1) [false,false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 594193)^((594193-1)/2) ≠ 1 :=
      @power_ne_one 594193 5 ((594193-1)/2) [false,false,false,true,false,false,false,true,false,false,false,true,false,false,false,true,false,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 594193)^((594193-1)/3) ≠ 1 :=
      @power_ne_one 594193 5 ((594193-1)/3) [false,false,false,false,true,true,false,true,true,false,true,false,false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    have h12379 : (5 : ZMod 594193)^((594193-1)/12379) ≠ 1 :=
      @power_ne_one 594193 5 ((594193-1)/12379) [false,false,false,false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime2,h2,prime2,h2,prime2,h2,prime3,h3,prime12379,h12379,True.intro⟩

theorem prime669127 : Nat.Prime 669127 := by
  apply prime_of_checked 669127 6 [2,3,111521] (by decide +kernel)
  · exact @power_one 669127 6 (669127-1) [false,true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (6 : ZMod 669127)^((669127-1)/2) ≠ 1 :=
      @power_ne_one 669127 6 ((669127-1)/2) [true,true,false,false,false,true,true,true,false,true,false,true,true,false,false,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (6 : ZMod 669127)^((669127-1)/3) ≠ 1 :=
      @power_ne_one 669127 6 ((669127-1)/3) [false,true,false,false,false,false,true,false,true,true,true,false,false,true,true,false,true,true] (by decide +kernel) (by decide +kernel)
    have h111521 : (6 : ZMod 669127)^((669127-1)/111521) ≠ 1 :=
      @power_ne_one 669127 6 ((669127-1)/111521) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime111521,h111521,True.intro⟩

theorem prime689803 : Nat.Prime 689803 := by
  apply prime_of_checked 689803 5 [2,3,114967] (by decide +kernel)
  · exact @power_one 689803 5 (689803-1) [false,true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
  · have h2 : (5 : ZMod 689803)^((689803-1)/2) ≠ 1 :=
      @power_ne_one 689803 5 ((689803-1)/2) [true,false,true,false,false,false,true,false,true,true,false,false,false,false,true,false,true,false,true] (by decide +kernel) (by decide +kernel)
    have h3 : (5 : ZMod 689803)^((689803-1)/3) ≠ 1 :=
      @power_ne_one 689803 5 ((689803-1)/3) [false,true,true,true,false,true,false,false,false,true,false,false,false,false,false,true,true,true] (by decide +kernel) (by decide +kernel)
    have h114967 : (5 : ZMod 689803)^((689803-1)/114967) ≠ 1 :=
      @power_ne_one 689803 5 ((689803-1)/114967) [false,true,true] (by decide +kernel) (by decide +kernel)
    exact ⟨prime2,h2,prime3,h3,prime114967,h114967,True.intro⟩

end A154258.ThreePrime316853
