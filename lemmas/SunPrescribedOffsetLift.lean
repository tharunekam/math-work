module
prelude
public import lemmas.SunFiniteOffsetCertificates
public import lemmas.SunSynchronizedLift
import Init.Data.Nat.Dvd
import Init.Omega
import Init.RCases

public section
namespace SunPrescribedOffsetLift

/-- Given roots modulo first powers in a common finite CRT box, lift one
coordinate at most m steps. Every listed smaller offset then has an inert
prime of exact valuation one, and T is attained inside the displayed box. -/
theorem bounded_least {allowed : Nat → Prop} (T m x y H : Nat)
    (p S l A : Nat → Nat)
    (covered : ∀ s, s<T → allowed s → ∃ i, i<m ∧ S i=s)
    (eight : 8 ∣ H) (hseven : (T+x^2+y^2)%8=7)
    (hx : x<H) (hy : y<H)
    (large : ∀ i, i<m → m<p i) (step : ∀ i, i<m → H=p i*l i)
    (base : ∀ i, i<m → T-S i+y^2+x^2=p i*A i)
    (unit : ∀ i, i<m → (p i).Coprime (2*x*l i))
    (inert : ∀ i, i<m → ∀ a b : Nat, p i ∣ a^2+b^2 → p i ∣ a ∧ p i ∣ b) :
    ∃ t n, t≤m ∧ n=T+(x+H*t)^2+y^2 ∧ n%8=7 ∧
      n≤T+(H*(m+1)-1)^2+(H-1)^2 ∧
      ∀ s, s<T → allowed s → ∀ a b : Nat, n-s≠a^2+b^2 := by
  obtain ⟨t,ht,all⟩ := SunSynchronizedLift.simultaneous_square_lift m x H p
    (fun i => T-S i+y^2) l A large step base unit
  let u := x+H*t
  have modu : u%8=x%8 := by
    have zero : H*t%8=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans eight (Nat.dvd_mul_right H t))
    simp only [u,Nat.add_mod x (H*t),zero,Nat.add_zero,Nat.mod_mod]
  have sameSq : u^2%8=x^2%8 := by rw [Nat.pow_mod u,Nat.pow_mod x,modu]
  have sameFirst : (T+u^2)%8=(T+x^2)%8 := by
    rw [Nat.add_mod T (u^2),Nat.add_mod T (x^2),sameSq]
  have same : (T+u^2+y^2)%8=7 := by
    rw [Nat.add_mod (T+u^2) _,sameFirst,←Nat.add_mod,hseven]
  have mul_le := Nat.mul_le_mul_left H ht
  have ulimit : u ≤ H*(m+1)-1 := by dsimp [u]; rw [Nat.mul_succ]; omega
  have su := Nat.pow_le_pow_left ulimit 2
  have sy := Nat.pow_le_pow_left (show y≤H-1 by omega) 2
  refine ⟨t,T+u^2+y^2,ht,rfl,same,by omega,?_⟩
  intro s hs hm a b eq
  obtain ⟨i,hi,he⟩ := covered s hs hm
  obtain ⟨first,second⟩ := all i hi
  have ident : T-S i+y^2+(x+H*t)^2 = a^2+b^2 := by dsimp [u] at eq; omega
  rw [ident] at first second
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := inert i hi a b first
  apply second
  rw [hv,hw,Nat.mul_pow,Nat.mul_pow,←Nat.mul_add]
  exact Nat.dvd_mul_right _ _

end SunPrescribedOffsetLift
