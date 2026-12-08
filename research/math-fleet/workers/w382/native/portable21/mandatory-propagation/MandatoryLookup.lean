import MandatoryScorePlanes

namespace Erdos142Interval90.MandatoryLookup
open FourTermInterval Erdos142Interval90.PhysicalScore
open Erdos142Interval90.MandatoryScorePlanes

private def coordinate (j : Nat) : Nat :=
  if j < 23 then derivative 23 j (build 23 14) else 0

private def group (q : Nat) : Digits :=
  ⟨coordinate (4*q),coordinate (4*q+1),coordinate (4*q+2),coordinate (4*q+3)⟩

private def banks (q : Nat) := pages 13 (group q)
def nibble (q w : Nat) := read (slot (banks q) (w/1024)) (w%1024)

private theorem nibble_eq (q w : Nat) (within : w<2^23) : nibble q w = read (group q) w := by
  have hi : w/1024 < 2^13 := by
    change w/1024 < 8192
    change w<8388608 at within
    omega
  have low := Nat.mod_lt w (by decide : 0<1024)
  have row := pages_at 13 (group q) (w/1024) (w%1024) hi low
  have total : 1024*(w/1024)+w%1024=w := Nat.div_add_mod _ _
  simpa only [nibble,banks,total] using row

private theorem read_small (p : Digits) (w : Nat) : read p w < 16 := by
  cases a : p.one.testBit w <;> cases b : p.two.testBit w <;>
    cases c : p.four.testBit w <;> cases d : p.eight.testBit w <;> simp [read,a,b,c,d] <;> decide

private def digit (p : Digits) : Nat → Nat
  | 0 => p.one
  | 1 => p.two
  | 2 => p.four
  | _ => p.eight

private theorem read_bit (p : Digits) (w j : Nat) (small : j<4) :
    (read p w).testBit j=(digit p j).testBit w := by
  have opts : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases opts with rfl|rfl|rfl|rfl <;>
    cases a : p.one.testBit w <;> cases b : p.two.testBit w <;>
    cases c : p.four.testBit w <;> cases d : p.eight.testBit w <;>
    simp [read,digit,a,b,c,d] <;> decide

/-- Six constant-time page selections return all 23 mandatory sites. -/
private def pack (f : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,start => f start ||| (pack f n (start+1) <<< 4)

private theorem pack_at (f : Nat → Nat) (digits : ∀ n,f n<16)
    (n start i : Nat) (room : i<4*n) :
    (pack f n start).testBit i = (f (start+i/4)).testBit (i%4) := by
  induction n generalizing start i with
  | zero => omega
  | succ n ih =>
    simp only [pack,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases low : i<4
    · have zeroIndex : i/4=0 := by omega
      simp [show ¬ i≥4 by omega,zeroIndex,Nat.mod_eq_of_lt low]
    · have high : 4≤i := by omega
      have clear : (f start).testBit i=false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (digits start) (Nat.pow_le_pow_right Nat.zero_lt_two high))
      simp only [clear,Bool.false_or,decide_eq_true high,Bool.true_and]
      rw [ih (start+1) (i-4) (by omega)]
      have index : start+1+(i-4)/4=start+i/4 := by omega
      have bit : (i-4)%4=i%4 := by omega
      rw [index,bit]

def word (w : Nat) := pack (fun q=>nibble q w) 6 0

theorem word_at (w i : Nat) (within : w<2^23) (site : i<23) :
    (word w).testBit i=(derivative 23 i (build 23 14)).testBit w := by
  rw [word,pack_at _ (fun q=>by rw [nibble_eq q w within]; exact read_small _ _) _ _ _ (by omega),
    Nat.zero_add,nibble_eq _ _ within,read_bit _ _ _ (Nat.mod_lt _ (by decide))]
  have choices : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega
  rcases choices with h|h|h|h
  · have same : 4*(i/4)=i := by omega
    simp [h,digit,group,same,coordinate,site]
  · have same : 4*(i/4)+1=i := by omega
    simp [h,digit,group,same,coordinate,site]
  · have same : 4*(i/4)+2=i := by omega
    simp [h,digit,group,same,coordinate,site]
  · have same : 4*(i/4)+3=i := by omega
    simp [h,digit,group,same,coordinate,site]

theorem word_mandatory (s : Nat → Bool) (w i : Nat) (site : i<23) (within : w<2^23)
    (free : Free s 23) (support : ∀ j<23,s j=true → w.testBit j=true)
    (saturated : count s 0 23=cap23 w) (hit : (word w).testBit i=true) : s i=true :=
  certified_site s w i site within free support saturated ((word_at _ _ within site).symm.trans hit)

#print axioms word_mandatory
end Erdos142Interval90.MandatoryLookup
