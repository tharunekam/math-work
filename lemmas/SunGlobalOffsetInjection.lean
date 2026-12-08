import lemmas.PrimitiveOrderStep

namespace SunOffsetInjection

private theorem cubing (z : Nat) : (1+3*z)^3 = 1+9*z*(1+3*z+3*z*z) := by
  grind

private theorem lifted (k : Nat) :
    ∃ u : Nat, 25^(3^k)=1+3^(k+1)*u ∧ u%3=2 := by
  induction k with
  | zero => exact ⟨8,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨u,hu,hu3⟩ := ih
    let z := 3^k*u
    let f := 1+3*z+3*z*z
    refine ⟨u*f,?_,?_⟩
    · have mult : 3^(k+1)*u=3*z := by dsimp [z]; rw [Nat.pow_succ]; ac_rfl
      rw [Nat.pow_succ 3 k,Nat.pow_mul,hu,mult,cubing]
      dsimp [f,z]
      rw [Nat.pow_succ 3 (k+1), Nat.pow_succ 3 k]
      have nine : 9=3*3 := rfl
      rw [nine]
      ac_rfl
    · have hf : f%3=1 := by
        dsimp [f]
        rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
      rw [Nat.mul_mod,hu3,hf]

/-- The exact order obstruction supplied by powers of 25 modulo 3^(k+1). -/
theorem order_divides {k h : Nat} (H : 3^(k+1) ∣ 25^h-1) : 3^k∣h := by
  induction k with
  | zero => simp
  | succ k ih =>
    have powDv : 3^(k+1)∣3^(k+1+1) := Nat.pow_dvd_pow 3 (by omega)
    obtain ⟨t,ht⟩ := ih (Nat.dvd_trans powDv H)
    have dv : 3∣t := by
      apply Decidable.byContradiction
      intro nt
      obtain ⟨u,base,hu⟩ := lifted k
      have unit : Nat.gcd 3 u=1 := by rw [Nat.gcd_rec,hu]; decide
      have step := (PrimitiveSelector.exactPowerStep (s:=k+1) (by decide : 1 < 3) (by omega) unit nt).2
      rw [ht,Nat.pow_mul,base] at H
      exact step H
    obtain ⟨v,hv⟩ := dv
    exact ⟨v,by rw [ht,hv,Nat.pow_succ,Nat.mul_assoc]⟩

private theorem cancelResidue {a z m : Nat} (h : (a+z)%m=a%m) : m ∣ z := by
  obtain ⟨i,j,he⟩ := Nat.mod_eq_mod_iff.mp h
  have hz : z%m=0%m := Nat.mod_eq_mod_iff.mpr ⟨i,j,by omega⟩
  exact Nat.dvd_of_mod_eq_zero (by simpa using hz)

/-- Powers of 25 are injective in the first complete residue window
of length 3^k modulo 3^(k+1). -/
theorem exponent_injective {k d e : Nat} (hd : d<3^k) (he : e<3^k)
    (H : 25^d%3^(k+1)=25^e%3^(k+1)) : d=e := by
  have step {x w : Nat} (h : 25^(x+w)%3^(k+1)=25^x%3^(k+1)) : 3^k∣w := by
    have pos : 0<25^w := Nat.pow_pos (by decide)
    have front : 1+(25^w-1)=25^w := by omega
    have eqn : 25^(x+w)=25^x+25^x*(25^w-1) := by
      calc
        25^(x+w)=25^x*25^w := Nat.pow_add ..
        _=25^x*(1+(25^w-1)) := congrArg _ front.symm
        _=_ := by rw [Nat.mul_add,Nat.mul_one]
    rw [eqn] at h
    have units : (3^(k+1)).Coprime (25^x) :=
      ((show Nat.Coprime 3 25 by decide).pow_left _).pow_right _
    exact order_divides (units.dvd_of_dvd_mul_left (cancelResidue h))
  rcases Nat.le_total d e with dle | edl
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le dle
    have dv := step H.symm
    by_cases hz : w=0
    · simp [hz]
    · have := Nat.le_of_dvd (by omega : 0<w) dv
      omega
  · obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le edl
    have dv := step H
    by_cases hz : w=0
    · simp [hz]
    · have := Nat.le_of_dvd (by omega : 0<w) dv
      omega

/-- Across the whole d-range below 3^k, the odd-odd offset uniquely
determines both exponents as soon as both 9-powers vanish modulo 3^(k+1). -/
theorem offset_injective {k b b' d d' : Nat}
    (hb : k+1≤2*b) (hb' : k+1≤2*b') (hd : d<3^k) (hd' : d'<3^k)
    (H : 9^b+25^d=9^b'+25^d') : b=b' ∧ d=d' := by
  have zero {z : Nat} (hz : k+1≤2*z) : 9^z%3^(k+1)=0 := by
    change (3^2)^z%3^(k+1)=0
    rw [←Nat.pow_mul]
    exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow _ hz)
  have red := congrArg (fun a : Nat => a%3^(k+1)) H
  rw [Nat.add_mod,zero hb,Nat.zero_add,Nat.mod_mod,Nat.add_mod,zero hb',Nat.zero_add,Nat.mod_mod] at red
  have same := exponent_injective hd hd' red
  subst d'
  have bp := Nat.add_right_cancel H
  exact ⟨(Nat.pow_right_inj (by decide : 1<9)).mp bp,rfl⟩

#print axioms order_divides
#print axioms exponent_injective
#print axioms offset_injective
end SunOffsetInjection
