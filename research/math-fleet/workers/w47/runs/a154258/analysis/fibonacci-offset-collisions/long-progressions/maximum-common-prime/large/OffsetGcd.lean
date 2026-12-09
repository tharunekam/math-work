import CompositeRankClasses

namespace A154258.MaximumCommonPrime

/-- Every ordinary offset in this quadratic Fibonacci family is even. -/
theorem quadratic_offset_even (k : ℕ) :
    2 ∣ Nat.fib (2*k+3)+Nat.fib k^2 := by
  refine ⟨Nat.fib k^2+Nat.fib k*Nat.fib (k+1)+Nat.fib (k+1)^2,?_⟩
  rw [offset_square_start]
  ring

/-- Cassini and an integer polynomial identity bound the common divisor by fourteen. -/
theorem quadratic_offset_gcd_dvd_fourteen (k : ℕ) :
    (Nat.fib (2*k+3)+Nat.fib k^2).gcd (Nat.fib (2*k+4)) ∣ 14 := by
  let g := (Nat.fib (2*k+3)+Nat.fib k^2).gcd (Nat.fib (2*k+4))
  let u : ZMod g := Nat.fib k
  let v : ZMod g := Nat.fib (k+1)
  have first : 2*(u^2+u*v+v^2)=0 := by
    have zero : ((Nat.fib (2*k+3)+Nat.fib k^2:ℕ):ZMod g)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_left _ _)
    rw [offset_square_start] at zero
    push_cast at zero
    change (u+v)^2+v^2+u^2=0 at zero
    calc
      _ = (u+v)^2+v^2+u^2 := by ring
      _ = 0 := zero
  have second : (u+v)*(u+3*v)=0 := by
    have zero : (Nat.fib (2*k+4):ZMod g)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.gcd_dvd_right _ _)
    rw [offset_product_step] at zero
    push_cast at zero
    exact zero
  have determinant : v^2-u*v-u^2=(-1:ZMod g)^k := by
    have identity := congrArg (fun z : ℤ => (z:ZMod g)) (offset_cassini k)
    push_cast at identity
    exact identity
  have square : (v^2-u*v-u^2)^2=1 := by
    rw [determinant,←pow_mul,Nat.mul_comm k 2,pow_mul]
    norm_num
  have identity : (14:ZMod g)*(v^2-u*v-u^2)^2 =
      (3*u^2+3*u*v+7*v^2)*(2*(u^2+u*v+v^2)) +
        8*u*(u-2*v)*((u+v)*(u+3*v)) := by ring
  rw [square,first,second] at identity
  have zero : (14:ZMod g)=0 := by simpa using identity
  exact (ZMod.natCast_eq_zero_iff 14 g).mp zero

theorem six_family_gcd_dvd_fourteen (j : ℕ) :
    (start 1 j).gcd (step 1 j) ∣ 14 := by
  have bound := quadratic_offset_gcd_dvd_fourteen (3*j+4)
  rw [show 2*(3*j+4)+3=6*j+11 by omega,
    show 2*(3*j+4)+4=6*j+12 by omega] at bound
  exact bound

/-- The unshifted six-term family has common divisor two or fourteen. -/
theorem six_family_gcd_options (j : ℕ) :
    (start 1 j).gcd (step 1 j)=2 ∨ (start 1 j).gcd (step 1 j)=14 := by
  have start_even : 2 ∣ start 1 j := by
    have even := quadratic_offset_even (3*j+4)
    rw [show 2*(3*j+4)+3=6*j+11 by omega] at even
    exact even
  have step_even : 2 ∣ step 1 j := by
    change 2 ∣ Nat.fib (6*j+12)
    have divides := Nat.fib_dvd 3 (6*j+12) ⟨2*j+4,by ring⟩
    simpa only [show Nat.fib 3=2 by decide] using divides
  have two := Nat.dvd_gcd start_even step_even
  have fourteen := six_family_gcd_dvd_fourteen j
  have bound := Nat.le_of_dvd (by decide : 0<14) fourteen
  have finite : ∀ d : Fin 15, 2 ∣ d.val → d.val ∣ 14 →
      d.val=2 ∨ d.val=14 := by decide +kernel
  exact finite ⟨_,by omega⟩ two fourteen

private theorem seven_fibonacci_rank (n : ℕ) : 7 ∣ Nat.fib n ↔ 8 ∣ n := by
  obtain ⟨r,positive,rank⟩ := fibonacci_rank 7 (by decide)
  have divides : r ∣ 8 := (rank 8).mp (by decide)
  have bound := Nat.le_of_dvd (by decide : 0<8) divides
  have zero : 7 ∣ Nat.fib r := (rank r).mpr (dvd_refl r)
  have early : ∀ s : Fin 8, 0<s.val → ¬7 ∣ Nat.fib s.val := by decide +kernel
  have exact_rank : r=8 := by
    by_contra different
    have smaller : r<8 := by omega
    exact early ⟨r,smaller⟩ positive zero
  simpa only [exact_rank] using rank n

private theorem seven_step_rank (t : ℕ) :
    7 ∣ Nat.fib (6*t) ↔ 4 ∣ t := by
  simpa only [show 8/Nat.gcd 8 6=4 by decide] using
    six_step_rank_formula 7 8 seven_fibonacci_rank t

private theorem seven_divides_step (j : ℕ) :
    7 ∣ step 1 j ↔ 4 ∣ j+2 := by
  change 7 ∣ Nat.fib (6*j+12) ↔ 4 ∣ j+2
  rw [show 6*j+12=6*(j+2) by ring]
  exact seven_step_rank (j+2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem secondary_modulo_seven :
    (start 1 (3*4-2):ZMod 7)=0 := by decide +kernel

/-- The common odd factor seven occurs in exactly one parameter class modulo eight. -/
theorem seven_common_factor_iff (j : ℕ) :
    (7 ∣ start 1 j ∧ 7 ∣ step 1 j) ↔ j%8=2 := by
  constructor
  · rintro ⟨initial,spacing⟩
    obtain ⟨h,index⟩ := (seven_divides_step j).mp spacing
    have phase := composite_offset_phase 7 4 j h (by decide) seven_step_rank index
    have zero : (start 1 j:ZMod 7)=0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr initial
    have odd : h%2≠0 := by
      intro even
      have impossible : (2:ZMod 7)=0 := by
        simpa only [if_pos even] using phase.symm.trans zero
      exact (by decide : (2:ZMod 7)≠0) impossible
    omega
  · intro residue
    have index : j+2=4*(2*(j/8)+1) := by omega
    have phase := composite_offset_phase 7 4 j (2*(j/8)+1) (by decide)
      seven_step_rank index
    have odd : (2*(j/8)+1)%2≠0 := by omega
    have zero : (start 1 j:ZMod 7)=0 := by
      simpa only [if_neg odd,secondary_modulo_seven] using phase
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp zero,?_⟩
    exact (seven_divides_step j).mpr ⟨2*(j/8)+1,index⟩

/-- The exact common divisor of the initial offset and spacing of the six-term family. -/
theorem exact_six_family_gcd (j : ℕ) :
    (start 1 j).gcd (step 1 j) = if j%8=2 then 14 else 2 := by
  rcases six_family_gcd_options j with small | large
  · have other : j%8≠2 := by
      intro residue
      have common := (seven_common_factor_iff j).mpr residue
      have divides := Nat.dvd_gcd common.1 common.2
      rw [small] at divides
      norm_num at divides
    rw [small,if_neg other]
  · have divides : 7 ∣ (start 1 j).gcd (step 1 j) := by
      rw [large]
      decide
    have residue := (seven_common_factor_iff j).mp
      ⟨dvd_trans divides (Nat.gcd_dvd_left _ _),
        dvd_trans divides (Nat.gcd_dvd_right _ _)⟩
    rw [large,if_pos residue]

#print axioms quadratic_offset_even
#print axioms quadratic_offset_gcd_dvd_fourteen
#print axioms six_family_gcd_dvd_fourteen
#print axioms six_family_gcd_options
#print axioms seven_common_factor_iff
#print axioms exact_six_family_gcd

end A154258.MaximumCommonPrime
