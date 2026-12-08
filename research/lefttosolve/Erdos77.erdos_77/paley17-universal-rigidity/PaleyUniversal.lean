import Init

namespace Erdos77Universal

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def determinantOne : Nat := 770277620156428588143636214999890822593358744781217105108117744192714406660918558277822295099719850175666278929490060406888215087926055269622756234245264635264516895006015202821696200773177812413446131565073218502553940987632311896548890363104344540100226023944092284459487347052528360958398207789221843738945921316856580172511247471421859185407388422852409168635423346527056275724141754466346841246137845996921099267791164884637022532293873831824656529734516896141095166277582848
def determinantTwo : Nat := 13519047800763306013371843076463158852309149630600333826497081330716447395063754494550503472190785679295328700516818422762111335263536765684896791398454025413657289499980873364327517041664090232548438893593790690002548520884719110376192950527642704553345981572447262084376205523930058933124883071329814211769328432415569283633025485037187724343500450754661268489771709422709882857019433194905777473898409706014463379789316096

theorem determinant_gcd :
    Nat.gcd determinantOne determinantTwo = 2^466 * 17^129 * 53 := by decide +kernel

theorem common_divisor {n : Nat} (ha : n ∣ determinantOne) (hb : n ∣ determinantTwo) :
    n ∣ 2^466 * 17^129 * 53 := by
  rw [← determinant_gcd]
  exact Nat.dvd_gcd ha hb

def window (alternate : Bool) : List Nat :=
  if alternate then [0,1,2,3,4,5,7] else [0,1,2,3,4,5,6]

def inWindow (alternate : Bool) (start vertex : Nat) : Bool :=
  (window alternate).contains ((vertex+17-start)%17)

theorem seven_windows_through_every_vertex (alternate : Bool) (v : Fin 17) :
    (List.range 17).countP (fun s => inWindow alternate s v.val) = 7 := by
  exact (by decide +kernel : ∀ a : Bool, ∀ i : Fin 17,
    (List.range 17).countP (fun s => inWindow a s i.val) = 7) alternate v

theorem size_and_one_shift_overlap (alternate : Bool) (s : Fin 17) :
    (List.range 17).countP (fun v => inWindow alternate s.val v) = 7 ∧
    (List.range 17).countP (fun v => inWindow alternate s.val v &&
      inWindow alternate ((s.val+1)%17) v) = (if alternate then 5 else 6) := by
  exact (by decide +kernel : ∀ a : Bool, ∀ j : Fin 17,
    (List.range 17).countP (fun v => inWindow a j.val v) = 7 ∧
    (List.range 17).countP (fun v => inWindow a j.val v &&
      inWindow a ((j.val+1)%17) v) = (if a then 5 else 6)) alternate s

end Erdos77Universal

#print axioms Erdos77Universal.determinant_gcd
#print axioms Erdos77Universal.common_divisor
#print axioms Erdos77Universal.seven_windows_through_every_vertex
#print axioms Erdos77Universal.size_and_one_shift_overlap
