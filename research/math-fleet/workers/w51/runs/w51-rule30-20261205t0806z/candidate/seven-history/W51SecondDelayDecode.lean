import W51ResetPathWitness

/-! Exactly fifteen eastern bits determine the second physical reset wait.
The seven-bit delay table reduces the remaining finite checks to the
25 patterns whose first wait exceeds six ticks. -/
namespace W51.SecondDelayDecode
open W51.BlackPairDelay W51.MovingPair W51.ResetPathExact

def nextDelay (word : Nat) : Nat := delay (orbit word 1)

private theorem local_read (word k : Nat) (wide : 9+delay word≤k) :
    nextDelay (word%2^k)=nextDelay word := by
  have room : footprint (orbit word) 1≤k := by
    change 7+delay word+2≤k
    omega
  have same : Agree (footprint (orbit word) 1) (word%2^k) (orbit word 0) := by
    intro i hi
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_of_lt_of_le hi room),Bool.true_and,orbit]
  exact adaptive_realizes 1 k (word%2^k) (orbit word) room same
    (fun i _ => orbit_edge k word i) 1 (by decide)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem seed7 : ∀ h : Fin 2048,
    nextDelay (7+128*h.val)=nextDelay ((7+128*h.val)%32768) := by decide +kernel
private theorem seed11 : ∀ h : Fin 2048,
    nextDelay (11+128*h.val)=nextDelay ((11+128*h.val)%32768) := by decide +kernel
private theorem seed19 : ∀ h : Fin 2048,
    nextDelay (19+128*h.val)=nextDelay ((19+128*h.val)%32768) := by decide +kernel
private theorem seed27 : ∀ h : Fin 2048,
    nextDelay (27+128*h.val)=nextDelay ((27+128*h.val)%32768) := by decide +kernel
private theorem seed28 : ∀ h : Fin 2048,
    nextDelay (28+128*h.val)=nextDelay ((28+128*h.val)%32768) := by decide +kernel
private theorem seed37 : ∀ h : Fin 2048,
    nextDelay (37+128*h.val)=nextDelay ((37+128*h.val)%32768) := by decide +kernel
private theorem seed39 : ∀ h : Fin 2048,
    nextDelay (39+128*h.val)=nextDelay ((39+128*h.val)%32768) := by decide +kernel
private theorem seed43 : ∀ h : Fin 2048,
    nextDelay (43+128*h.val)=nextDelay ((43+128*h.val)%32768) := by decide +kernel
private theorem seed44 : ∀ h : Fin 2048,
    nextDelay (44+128*h.val)=nextDelay ((44+128*h.val)%32768) := by decide +kernel
private theorem seed51 : ∀ h : Fin 2048,
    nextDelay (51+128*h.val)=nextDelay ((51+128*h.val)%32768) := by decide +kernel
private theorem seed59 : ∀ h : Fin 2048,
    nextDelay (59+128*h.val)=nextDelay ((59+128*h.val)%32768) := by decide +kernel
private theorem seed60 : ∀ h : Fin 2048,
    nextDelay (60+128*h.val)=nextDelay ((60+128*h.val)%32768) := by decide +kernel
private theorem seed69 : ∀ h : Fin 2048,
    nextDelay (69+128*h.val)=nextDelay ((69+128*h.val)%32768) := by decide +kernel
private theorem seed71 : ∀ h : Fin 2048,
    nextDelay (71+128*h.val)=nextDelay ((71+128*h.val)%32768) := by decide +kernel
private theorem seed75 : ∀ h : Fin 2048,
    nextDelay (75+128*h.val)=nextDelay ((75+128*h.val)%32768) := by decide +kernel
private theorem seed83 : ∀ h : Fin 2048,
    nextDelay (83+128*h.val)=nextDelay ((83+128*h.val)%32768) := by decide +kernel
private theorem seed91 : ∀ h : Fin 2048,
    nextDelay (91+128*h.val)=nextDelay ((91+128*h.val)%32768) := by decide +kernel
private theorem seed92 : ∀ h : Fin 2048,
    nextDelay (92+128*h.val)=nextDelay ((92+128*h.val)%32768) := by decide +kernel
private theorem seed101 : ∀ h : Fin 2048,
    nextDelay (101+128*h.val)=nextDelay ((101+128*h.val)%32768) := by decide +kernel
private theorem seed103 : ∀ h : Fin 2048,
    nextDelay (103+128*h.val)=nextDelay ((103+128*h.val)%32768) := by decide +kernel
private theorem seed107 : ∀ h : Fin 2048,
    nextDelay (107+128*h.val)=nextDelay ((107+128*h.val)%32768) := by decide +kernel
private theorem seed108 : ∀ h : Fin 2048,
    nextDelay (108+128*h.val)=nextDelay ((108+128*h.val)%32768) := by decide +kernel
private theorem seed115 : ∀ h : Fin 2048,
    nextDelay (115+128*h.val)=nextDelay ((115+128*h.val)%32768) := by decide +kernel
private theorem seed123 : ∀ h : Fin 2048,
    nextDelay (123+128*h.val)=nextDelay ((123+128*h.val)%32768) := by decide +kernel
private theorem seed124 : ∀ h : Fin 2048,
    nextDelay (124+128*h.val)=nextDelay ((124+128*h.val)%32768) := by decide +kernel

private theorem high : ∀ p : Fin 128, 6<delay p.val →
    p.val=7 ∨ p.val=11 ∨ p.val=19 ∨ p.val=27 ∨ p.val=28 ∨ p.val=37 ∨ p.val=39 ∨ p.val=43 ∨ p.val=44 ∨ p.val=51 ∨ p.val=59 ∨ p.val=60 ∨ p.val=69 ∨ p.val=71 ∨ p.val=75 ∨ p.val=83 ∨ p.val=91 ∨ p.val=92 ∨ p.val=101 ∨ p.val=103 ∨ p.val=107 ∨ p.val=108 ∨ p.val=115 ∨ p.val=123 ∨ p.val=124 := by decide +kernel

private theorem by_pattern (p : Fin 128) (heavy : 6<delay p.val) (h : Fin 2048) :
    nextDelay (p.val+128*h.val)=nextDelay ((p.val+128*h.val)%32768) := by
  have choose := high p heavy
  rcases choose with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  · simpa only [eq] using seed7 h
  · simpa only [eq] using seed11 h
  · simpa only [eq] using seed19 h
  · simpa only [eq] using seed27 h
  · simpa only [eq] using seed28 h
  · simpa only [eq] using seed37 h
  · simpa only [eq] using seed39 h
  · simpa only [eq] using seed43 h
  · simpa only [eq] using seed44 h
  · simpa only [eq] using seed51 h
  · simpa only [eq] using seed59 h
  · simpa only [eq] using seed60 h
  · simpa only [eq] using seed69 h
  · simpa only [eq] using seed71 h
  · simpa only [eq] using seed75 h
  · simpa only [eq] using seed83 h
  · simpa only [eq] using seed91 h
  · simpa only [eq] using seed92 h
  · simpa only [eq] using seed101 h
  · simpa only [eq] using seed103 h
  · simpa only [eq] using seed107 h
  · simpa only [eq] using seed108 h
  · simpa only [eq] using seed115 h
  · simpa only [eq] using seed123 h
  · simpa only [eq] using seed124 h

theorem sufficient (word : Nat) : nextDelay (word%2^15)=nextDelay word := by
  by_cases low : delay word≤6
  · exact local_read word 15 (by omega)
  · let n := word%262144
    have small : n<262144 := Nat.mod_lt _ (by decide)
    have coarse : n%128=word%128 := by
      exact Nat.mod_mod_of_dvd word (by decide : 128 ∣ 262144)
    have same : delay n=delay word :=
      (delay_mod n).trans ((congrArg delay coarse).trans (delay_mod word).symm)
    let p : Fin 128 := ⟨n%128,Nat.mod_lt _ (by decide)⟩
    let h : Fin 2048 := ⟨n/128,by omega⟩
    have heavy : 6<delay p.val := by
      change 6<delay (n%128)
      rw [←delay_mod n,same]
      omega
    have checked := by_pattern p heavy h
    have join : p.val+128*h.val=n := by dsimp [p,h]; omega
    rw [join,show n%32768=word%32768 from Nat.mod_mod_of_dvd word (by decide : 32768 ∣ 262144)] at checked
    have wide := local_read word 18 (by have := delay_le word; omega)
    exact checked.symm.trans wide

theorem exact_width :
    (∃ f : Nat → Nat, ∀ word, f (word%2^15)=delay (orbit word 1)) ∧
    ¬∃ f : Nat → Nat, ∀ word, f (word%2^14)=delay (orbit word 1) :=
  ⟨⟨nextDelay,sufficient⟩,W51.ResetPathWitness.no_fourteen_bit_second_decoder⟩

#print axioms nextDelay
#print axioms sufficient
#print axioms exact_width
end W51.SecondDelayDecode
