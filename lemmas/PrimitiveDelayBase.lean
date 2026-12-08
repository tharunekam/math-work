import lemmas.PrimitiveBaseRows
import lemmas.PrimitiveNormSurjectivity

namespace PrimitiveSelector

private theorem five_prime : PrimeByDivisors 5 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have le := Nat.le_of_dvd (by decide : 0 < 5) hd
  have test : ∀ a : Fin 6, a.val ∣ 5 → a.val=1 ∨ a.val=5 := by decide
  exact test ⟨d,by omega⟩ hd

private theorem delay_five_coordinates {D k : Nat} (hk : D<k) :
    ∃ ab : Int × Int, (5:Int)^(2*k+1) ∣ ((25^k-25^D:Nat):Int) - (ab.1^2+ab.2^2) := by
  obtain ⟨j,hj⟩ : ∃ j, k=D+(j+1) := ⟨k-D-1,by omega⟩
  have unit : ¬(5:Int) ∣ (25:Int)^(j+1)-1 := by
    rintro ⟨t,ht⟩
    rw [Int.pow_succ] at ht
    omega
  obtain ⟨u,v,w,hw⟩ := binaryNormPrimePower five_prime (by decide) _ unit (2*k)
  refine ⟨⟨(5:Int)^D*u,(5:Int)^D*v⟩,(25:Int)^D*w,?_⟩
  have le := Nat.pow_le_pow_right (n:=25) (by decide) (Nat.le_of_lt hk)
  have scale : ((5:Int)^D)^2=(25:Int)^D := by
    rw [← Int.pow_mul, Nat.mul_comm D 2, Int.pow_mul]
    rfl
  simp only [Int.natCast_sub le, Int.natCast_pow, Int.mul_pow, scale]
  have p : (25:Int)^k = (25:Int)^D*(25:Int)^(j+1) := by rw [hj,Int.pow_add]
  change (25:Int)^k - (25:Int)^D - ((25:Int)^D*u^2+(25:Int)^D*v^2) =
    (5:Int)^(2*k+1)*((25:Int)^D*w)
  rw [p]
  grind

private noncomputable def delayPair (D k : Nat) : Int × Int :=
  if hk : D<k then (delay_five_coordinates hk).choose else (0,0)

noncomputable def delayFive (D k : Nat) : WeightedNormRow :=
  ⟨5^(2*k+1),1,9+(25^k-25^D),(delayPair D k).1,(delayPair D k).2⟩

theorem delayFive_valid {D k : Nat} (hk : D<k) : (delayFive D k).Valid := by
  obtain ⟨t,ht⟩ := (delay_five_coordinates hk).choose_spec
  refine ⟨t,?_⟩
  simp only [delayFive,delayPair,dif_pos hk,Int.natCast_add,Int.natCast_one,Int.one_mul,Int.natCast_pow]
  change 9+((25^k-25^D:Nat):Int)-
    (9+(delay_five_coordinates hk).choose.1^2+(delay_five_coordinates hk).choose.2^2)=
    (5:Int)^(2*k+1)*t
  omega

private theorem success_eight (D : Nat) : 25^D%8=1 := by
  induction D with
  | zero => decide
  | succ D ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem delay_success_mod_eight {D x y : Nat} (h8 : (9+x^2+y^2)%8=6) :
    (25^D+x^2+y^2)%8=6 := by
  have reduce := success_eight D
  omega

theorem delay_success_mod_five {D k x y : Nat} (hk : D<k)
    (hr : (9+x^2+y^2)%5^(2*k+1)=(9+(25^k-25^D))%5^(2*k+1)) :
    (25^D+x^2+y^2)%5^(2*k+1)=25^k := by
  have le := Nat.pow_le_pow_right (n:=25) (by decide) (Nat.le_of_lt hk)
  obtain ⟨i,j,e⟩ := Nat.mod_eq_mod_iff.mp hr
  have eq : (25^D+x^2+y^2)%5^(2*k+1)=25^k%5^(2*k+1) :=
    Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  have id : 5^(2*k)=25^k := by rw [Nat.pow_mul]
  have pos : 0 < 5^(2*k) := Nat.pow_pos (by decide)
  have small : 25^k < 5^(2*k+1) := by rw [← id,Nat.pow_succ]; omega
  exact eq.trans (Nat.mod_eq_of_lt small)

#print axioms delayFive_valid
#print axioms delay_success_mod_eight
#print axioms delay_success_mod_five

end PrimitiveSelector
