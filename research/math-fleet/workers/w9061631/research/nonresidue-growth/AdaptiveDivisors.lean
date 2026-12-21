import MovingOffsets

/-! Exact factorization consequences of the registered adaptive hypothesis
on the Sierpiński progression. The quadratic cofactor gains a second
congruence by quadratic reciprocity at 5. -/
namespace Sierpinski.AdaptiveDivisors

open Sierpinski.MovingOffsets (divisor_split)

def AvoidsFour (n : ℕ) : Prop := ∀ d : ℕ, d∣n → d%5 ≠ 4
def DivisorsOne (m n : ℕ) : Prop := ∀ d : ℕ, d∣n → d%m = 1
def Adaptive (p : ℕ) : Prop :=
  ∀ r : ℕ, r%5=4 → ¬(r∣p+1 ∨ r∣p+5 ∨ r∣p^2+5)

private theorem double {n : ℕ} (hn : n%5=1) :
    AvoidsFour (2*n) ↔ DivisorsOne 5 n := by
  constructor
  · intro avoid d hd
    obtain ⟨e,he⟩ := hd
    have dd : d∣2*n := ⟨2*e,by rw [he]; ring⟩
    have d2 : 2*d∣2*n := ⟨e,by rw [he]; ring⟩
    have e2 : 2*e∣2*n := ⟨d,by rw [he]; ring⟩
    have bad := avoid d dd
    have bad2 := avoid (2*d) d2
    have bad3 := avoid (2*e) e2
    have product : ((d%5)*(e%5))%5=1 := by rw [←Nat.mul_mod,←he]; exact hn
    by_cases r0 : d%5=0
    · rw [r0] at product
      norm_num at product
    by_cases r3 : d%5=3
    · rw [r3] at product
      omega
    omega
  · intro all d hd
    rcases divisor_split (by decide : Nat.Prime 2)
      (show d∣n*2 by simpa only [Nat.mul_comm] using hd) with small | ⟨b,hb,rfl⟩
    · have := all d small
      omega
    · have := all b hb
      omega

private theorem sextuple {n : ℕ} (hn : n%5=1) :
    AvoidsFour (6*n) ↔ DivisorsOne 5 n := by
  constructor
  · intro avoid
    apply (double hn).mp
    intro d hd
    apply avoid d
    exact dvd_trans hd ⟨3,by ring⟩
  · intro all d hd
    have two_three : d∣(n*2)*3 := by rw [show (n*2)*3 = 6*n by ring]; exact hd
    rcases divisor_split (by decide : Nat.Prime 3) two_three with h | ⟨b,hb,rfl⟩
    · exact (double hn).mpr all d (by simpa only [Nat.mul_comm] using h)
    · rcases divisor_split (by decide : Nat.Prime 2) hb with small | ⟨e,he,rfl⟩
      · have := all b small
        omega
      · have := all e he
        omega

/-- The actual quantified divisor test, on every integer in its progression. -/
theorem adaptive_iff (k : ℕ) :
    Adaptive (60*k+1) ↔
      DivisorsOne 5 (30*k+1) ∧ DivisorsOne 5 (10*k+1) ∧
        DivisorsOne 5 (600*k^2+20*k+1) := by
  let n := 600*k^2+20*k+1
  have e1 : 60*k+1+1=2*(30*k+1) := by ring
  have e2 : 60*k+1+5=6*(10*k+1) := by ring
  have e3 : (60*k+1)^2+5=6*n := by dsimp [n]; ring
  have n1 : (30*k+1)%5=1 := by omega
  have n2 : (10*k+1)%5=1 := by omega
  have n3 : n%5=1 := by dsimp [n]; omega
  change Adaptive (60*k+1) ↔ DivisorsOne 5 (30*k+1) ∧ DivisorsOne 5 (10*k+1) ∧ DivisorsOne 5 n
  rw [←double n1,←sextuple n2,←sextuple n3,←e1,←e2,←e3]
  unfold Adaptive AvoidsFour
  constructor
  · intro h
    exact ⟨fun d hd r => h d r (.inl hd),fun d hd r => h d r (.inr (.inl hd)),
      fun d hd r => h d r (.inr (.inr hd))⟩
  · rintro ⟨a,b,c⟩ d r (h | h | h)
    · exact a d h r
    · exact b d h r
    · exact c d h r

private theorem prime_lift {p q : ℕ} (prime : q.Prime) (one : q%5=1) (div : q∣p^2+5) :
    q%20=1 := by
  let : Fact q.Prime := ⟨prime⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have qbig : 5<q := by have := prime.two_le; omega
  have qne : q≠2 := by omega
  have qcast : (q : ZMod 5)=1 := by
    simpa only [one,Nat.cast_one] using (ZMod.natCast_mod q 5).symm
  have square : IsSquare (q : ZMod 5) := by rw [qcast]; exact ⟨1,by simp⟩
  obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
    (p:=5) (q:=q) (by decide) qne).mp square
  change (5 : ZMod q)=y*y at hy
  have yne : y≠0 := by
    intro zero
    rw [zero,mul_zero] at hy
    have divides : q∣5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by exact_mod_cast hy)
    have := Nat.le_of_dvd (by decide : 0<5) divides
    omega
  have zero := (ZMod.natCast_eq_zero_iff (p^2+5) q).mpr div
  push_cast at zero
  have opp : (p : ZMod q)^2= -y^2 := by
    rw [pow_two y,←hy]
    linear_combination zero
  have ne3 := ZMod.mod_four_ne_three_of_sq_eq_neg_sq' yne opp
  have odd := prime.mod_two_eq_one_iff_ne_two.mpr qne
  omega

private theorem prod_one {m : ℕ} (hm : 1 < m) (L : List ℕ)
    (classes : ∀ q∈L, q%m=1) : L.prod%m=1 := by
  induction L with
  | nil => simpa only [List.prod_nil] using Nat.mod_eq_of_lt hm
  | cons q tail ih =>
    rw [List.prod_cons,Nat.mul_mod,classes q (by simp),ih (fun z h => classes z (List.mem_cons_of_mem q h))]
    simpa only [Nat.one_mul] using Nat.mod_eq_of_lt hm

/-- Every divisor of the quadratic cofactor is 1 modulo 20. -/
theorem quadratic_divisor_twenty (k : ℕ) (h : Adaptive (60*k+1)) :
    DivisorsOne 20 (600*k^2+20*k+1) := by
  let n := 600*k^2+20*k+1
  have npos : 0<n := by dsimp [n]; omega
  have six : (60*k+1)^2+5=6*n := by dsimp [n]; ring
  have cls := ((adaptive_iff k).mp h).2.2
  intro d hd
  have nonzero := (Nat.pos_of_dvd_of_pos hd npos).ne'
  have pr (q : ℕ) (mem : q∈d.primeFactorsList) : q%20=1 := by
    have qd := Nat.dvd_of_mem_primeFactorsList mem
    have qn := dvd_trans qd hd
    apply prime_lift (p:=60*k+1) (Nat.prime_of_mem_primeFactorsList mem) (cls q qn)
    rw [six]
    exact dvd_mul_of_dvd_right qn 6
  simpa only [Nat.prod_primeFactorsList nonzero] using prod_one (m:=20) (by decide) d.primeFactorsList pr

/-- Exact public adaptive hypothesis yields the three normalized cofactors. -/
theorem registered_cofactors {p : ℕ} (base : p%278460=1) (h : Adaptive p) :
    DivisorsOne 5 ((p+1)/2) ∧ DivisorsOne 5 ((p+5)/6) ∧ DivisorsOne 20 ((p^2+5)/6) := by
  let k := p/60
  have rem : p%60=1 := by rw [←Nat.mod_mod_of_dvd p (by decide : 60∣278460),base]
  have key : p=60*k+1 := by dsimp [k]; omega
  have adh : Adaptive (60*k+1) := key ▸ h
  obtain ⟨a,b,_⟩ := (adaptive_iff k).mp adh
  have c := quadratic_divisor_twenty k adh
  have den : (60*k+1)^2+5=6*(600*k^2+20*k+1) := by ring
  rw [key,den]
  have d1 : (60*k+1+1)/2=30*k+1 := by omega
  have d2 : (60*k+1+5)/6=10*k+1 := by omega
  have d3 : 6*(600*k^2+20*k+1)/6=600*k^2+20*k+1 := by omega
  exact ⟨d1.symm ▸ a,d2.symm ▸ b,d3.symm ▸ c⟩

end Sierpinski.AdaptiveDivisors
