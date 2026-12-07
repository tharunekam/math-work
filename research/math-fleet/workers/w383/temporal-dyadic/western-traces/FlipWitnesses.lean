prelude
import FlipTransfer

namespace Rule30FlipWitnesses
open Rule30SharpFlipTransfer (Orbit Law tick flips)

private theorem split (x : Orbit) (a : Nat) (z : Int) (n m : Nat) :
    flips x a z (n+m)=flips x a z n+flips x (a+n) z m := by
  induction m with
  | zero => simp [flips]
  | succ m ih =>
    simp only [Nat.add_succ,flips,ih,Nat.add_assoc]

/-- Summing a full period m times multiplies its exact flip count by m. -/
theorem repeat_period (x : Orbit) (z : Int) (d : Nat)
    (hp : ∀ t, x (t+d) z=x t z) (m : Nat) :
    flips x 0 z (d*m)=m*flips x 0 z d := by
  have phase (j t : Nat) : x (d*j+t) z=x t z := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,show d*j+d+t=d*j+t+d by omega,hp,ih]
  have start (j n : Nat) : flips x (d*j) z n=flips x 0 z n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [flips,ih,Nat.zero_add]
      rw [phase j n,show d*j+n+1=d*j+(n+1) by omega,phase j (n+1)]
  induction m with
  | zero => simp [flips]
  | succ m ih =>
    rw [Nat.mul_succ,split,Nat.zero_add,start,ih,Nat.succ_mul]

def evolve (seed : Int → Bool) : Orbit
  | 0 => seed
  | n+1 => fun z=>tick (evolve seed n (z-1)) (evolve seed n z) (evolve seed n (z+1))

theorem evolve_law (seed : Int → Bool) : Law (evolve seed) := by intro t z; rfl

/-- Column j is j cells west of the reference center. -/
private def columns3 : Array Nat := #[
  6, 52, 44, 42, 59, 6, 60, 32, 44, 58, 35, 10,
  46, 57, 3, 26, 22, 21, 61, 3, 30, 16, 22, 29,
  49, 5, 23, 60, 33, 13, 11, 42, 62, 33, 15, 8,
  11, 46, 56, 34, 43, 30, 48, 38, 37, 21, 31, 48,
  39, 4, 37, 23, 28, 17, 53, 15, 24, 19, 50, 42,
  47, 24, 51, 2, 50, 43, 14, 40, 58, 39, 12, 41,
  25, 21, 55, 12, 57, 1, 25, 53, 7, 20, 29, 51]

private def at3 (t j : Nat) := (columns3[j%84]!).testBit (t%6)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem finite3 : ∀ j : Fin 84, ∀ t : Fin 6,
    at3 (t.val+1) j.val=tick (at3 t.val (j.val+1))
      (at3 t.val j.val) (at3 t.val (j.val+83)) := by decide

def wave3 (t : Nat) (z : Int) := at3 t (((-z)%84).toNat)

theorem wave3_law : Law wave3 := by
  intro t z
  let j:=((-z)%84).toNat
  have bj : j<84 := by dsimp [j]; omega
  have bt : t%6<6 := by omega
  have f:=finite3 ⟨j,bj⟩ ⟨t%6,bt⟩
  change at3 ((t%6)+1) j=tick (at3 (t%6) (j+1)) (at3 (t%6) j) (at3 (t%6) (j+83)) at f
  have l : ((-(z-1))%84).toNat%84=(j+1)%84 := by dsimp [j]; omega
  have r : ((-(z+1))%84).toNat%84=(j+83)%84 := by dsimp [j]; omega
  have t1 : (t+1)%6=(t%6+1)%6 := by omega
  unfold wave3 at3
  unfold at3 at f
  rw [l,r,t1]
  simpa only [Nat.mod_mod] using f

theorem wave3_counts (m : Nat) :
    flips wave3 0 (-3) (6*m)=6*m ∧ flips wave3 0 0 (6*m)=2*m := by
  have period (t : Nat) (z : Int) : wave3 (t+6) z=wave3 t z := by
    unfold wave3 at3
    rw [show (t+6)%6=t%6 by omega]
  have w : flips wave3 0 (-3) 6=6 := by decide
  have b : flips wave3 0 0 6=2 := by decide
  rw [repeat_period wave3 (-3) 6 (fun t=>period t (-3)) m,
      repeat_period wave3 0 6 (fun t=>period t 0) m,w,b]
  constructor <;> apply Nat.mul_comm

private def seed3 (z : Int) : Bool := decide (z = -4 ∨ z = 4)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem finite_endpoint3 :
    flips (evolve seed3) 0 (-3) 4=4 ∧ flips (evolve seed3) 0 0 4=0 := by decide

/-- Column j is j cells west of the reference center. -/
private def columns6 : Array Nat := #[
  543, 208, 695, 428, 873, 89, 341, 1015, 12, 1017, 1, 505,
  773, 127, 320, 479, 816, 615, 68, 581, 359, 468, 285, 851,
  246, 908, 568, 672, 1000, 540, 754, 903, 52, 941, 107, 474,
  278, 341, 1021, 3, 510, 256, 382, 449, 799, 80, 887, 204,
  921, 17, 401, 857, 117, 327, 980, 573, 227, 142, 168, 250,
  135, 700, 993, 13, 491, 794, 630, 581, 341, 511, 768, 639,
  64, 607, 368, 967, 20, 989, 51, 486, 260, 356, 470, 285,
  849, 245, 399, 824, 547, 42, 574, 801, 175, 504, 259, 890,
  710, 669, 401, 341, 895, 192, 927, 16, 919, 92, 1009, 5,
  503, 780, 633, 65, 89, 629, 327, 468, 317, 867, 206, 904,
  522, 655, 456, 811, 126, 832, 734, 689, 423, 356, 341, 991,
  48, 999, 4, 997, 23, 508, 257, 893, 195, 414, 272, 278,
  413, 849, 117, 335, 984, 563, 226, 642, 931, 114, 970]

private def at6 (t j : Nat) := (columns6[j%155]!).testBit (t%10)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
private theorem finite6 : ∀ j : Fin 155, ∀ t : Fin 10,
    at6 (t.val+1) j.val=tick (at6 t.val (j.val+1))
      (at6 t.val j.val) (at6 t.val (j.val+154)) := by decide

def wave6 (t : Nat) (z : Int) := at6 t (((-z)%155).toNat)

theorem wave6_law : Law wave6 := by
  intro t z
  let j:=((-z)%155).toNat
  have bj : j<155 := by dsimp [j]; omega
  have bt : t%10<10 := by omega
  have f:=finite6 ⟨j,bj⟩ ⟨t%10,bt⟩
  change at6 ((t%10)+1) j=tick (at6 (t%10) (j+1)) (at6 (t%10) j) (at6 (t%10) (j+154)) at f
  have l : ((-(z-1))%155).toNat%155=(j+1)%155 := by dsimp [j]; omega
  have r : ((-(z+1))%155).toNat%155=(j+154)%155 := by dsimp [j]; omega
  have t1 : (t+1)%10=(t%10+1)%10 := by omega
  unfold wave6 at6
  unfold at6 at f
  rw [l,r,t1]
  simpa only [Nat.mod_mod] using f

theorem wave6_counts (m : Nat) :
    flips wave6 0 (-6) (10*m)=10*m ∧ flips wave6 0 0 (10*m)=2*m := by
  have period (t : Nat) (z : Int) : wave6 (t+10) z=wave6 t z := by
    unfold wave6 at6
    rw [show (t+10)%10=t%10 by omega]
  have w : flips wave6 0 (-6) 10=10 := by decide
  have b : flips wave6 0 0 10=2 := by decide
  rw [repeat_period wave6 (-6) 10 (fun t=>period t (-6)) m,
      repeat_period wave6 0 10 (fun t=>period t 0) m,w,b]
  constructor <;> apply Nat.mul_comm

private def seed6 (z : Int) : Bool := decide (z = -13 ∨ z = -7 ∨ z = 7)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 12000000 in
theorem finite_endpoint6 :
    flips (evolve seed6) 0 (-6) 8=8 ∧ flips (evolve seed6) 0 0 8=0 := by decide


end Rule30FlipWitnesses
#print axioms Rule30FlipWitnesses.repeat_period
#print axioms Rule30FlipWitnesses.evolve_law
#print axioms Rule30FlipWitnesses.wave3_law
#print axioms Rule30FlipWitnesses.wave3_counts
#print axioms Rule30FlipWitnesses.finite_endpoint3
#print axioms Rule30FlipWitnesses.wave6_law
#print axioms Rule30FlipWitnesses.wave6_counts
#print axioms Rule30FlipWitnesses.finite_endpoint6
