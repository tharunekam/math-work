module
prelude
public import Init.Data.Nat.Coprime
public import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Data.List.Nat.Range
import Init.Data.List.Range
import Init.Data.List.Perm
import Init.Omega
import Init.RCases
import Init.ByCases
import Init.Classical
import Init.Grind
import Init.GrindInstances.Ring.Nat
import Init.GrindInstances.Ring.Int
import Init.Data.Int.OfNat
import Init.Data.List.Pairwise
import Init.Data.Nat.Div.Lemmas

public section
namespace SunPrimeLift

private theorem affine_cancel {p B D i j : Nat} (unit : p.Coprime B)
    (hi : i<p) (le : j≤i) (eq : (D+B*i)%p=(D+B*j)%p) : i=j := by
  have hd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
  rw [Nat.add_sub_add_left,←Nat.mul_sub] at hd
  have div := unit.dvd_of_dvd_mul_left hd
  by_cases e : i=j
  · exact e
  · have := Nat.le_of_dvd (by omega : 0<i-j) div
    omega

private theorem hit_affine {p B : Nat} (pos : 0<p) (unit : p.Coprime B) (D t : Nat) :
    ∃ k, k<p ∧ (D+B*k)%p=t%p := by
  classical
  let f := fun k => (D+B*k)%p
  let xs := (List.range p).map f
  have inj : xs.Nodup := by
    apply List.pairwise_map.mpr
    apply List.nodup_range.imp_of_mem
    intro i j hi hj ne eq
    have i_lt := List.mem_range.mp hi
    have j_lt := List.mem_range.mp hj
    by_cases le : j≤i
    · exact ne (affine_cancel unit i_lt le eq)
    · exact ne (affine_cancel unit j_lt (by omega : i≤j) eq.symm).symm
  have mem : t%p ∈ xs := by
    apply Classical.byContradiction
    intro no
    have big : (t%p::xs).Nodup := List.nodup_cons.mpr ⟨no,inj⟩
    have sub : t%p::xs ⊆ List.range p := by
      intro v hv
      rcases List.mem_cons.mp hv with e|h
      · rw [e]; exact List.mem_range.mpr (Nat.mod_lt _ pos)
      · obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
        exact List.mem_range.mpr (Nat.mod_lt _ pos)
    have := big.length_le_of_subset sub
    simp only [xs,List.length_cons,List.length_map,List.length_range] at this
    omega
  obtain ⟨k,hk,e⟩ := List.mem_map.mp mem
  exact ⟨k,List.mem_range.mp hk,e⟩

private theorem linear_expansion (q A k : Nat) :
    ∃ w : Nat, (1+q*A)^k=1+q*(A*k)+q*q*w := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨w,e⟩ := ih
    refine ⟨w + A*k*A + q*w*A,?_⟩
    rw [Nat.pow_succ,e,Nat.mul_succ]
    grind

/-- A unit root of the form 1+q*A can set the next base-p digit arbitrarily
provided p divides q. No primality assumption is needed. -/
theorem lift_digit {p q x A t : Nat} (pos : 0<p)
    (div : p ∣ q) (unit : p.Coprime (x*A)) (same : x%q=t%q) :
    ∃ k, k<p ∧ (x*(1+q*A)^k)%(q*p)=t%(q*p) := by
  obtain ⟨k,hk,eq⟩ := hit_affine pos unit (x/q) (t/q)
  obtain ⟨w,exp⟩ := linear_expansion q A k
  obtain ⟨s,qs⟩ := div
  obtain ⟨a,b,ab⟩ := Nat.mod_eq_mod_iff.mp eq
  refine ⟨k,hk,Nat.mod_eq_mod_iff.mpr ?_⟩
  have xe := Nat.mod_add_div x q
  have te := Nat.mod_add_div t q
  refine ⟨a,b+x*s*w,?_⟩
  have mx := congrArg (fun z : Nat => q*z) ab
  simp only [Nat.mul_add] at mx
  have sum : x+q*(x*A*k)+q*(a*p)=t+q*(b*p) := by omega
  rw [exp]
  calc
    _ = (x+q*(x*A*k)+q*(a*p)) + x*(q*q*w) := by grind only
    _ = (t+q*(b*p)) + x*(q*q*w) := by rw [sum]
    _ = _ := by rw [qs]; grind only

private def tri : Nat → Nat
  | 0 => 0
  | k+1 => tri k + k

private theorem odd_tri (r : Nat) : tri (2*r+1)=(2*r+1)*r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show 2*(r+1)+1=(2*r+1)+1+1 by omega]
    rw [tri,tri,ih]
    grind

private theorem cubic_expansion (p A k : Nat) :
    ∃ w : Nat, (1+p*A)^k = 1+p*(A*k)+p*p*(A*A*tri k)+p*p*p*w := by
  induction k with
  | zero => exact ⟨0,by simp [tri]⟩
  | succ k ih =>
    obtain ⟨w,e⟩ := ih
    refine ⟨w+A*A*tri k*A+p*w*A,?_⟩
    rw [Nat.pow_succ,e,tri,Nat.mul_succ]
    grind

/-- Raising a first-order unit to p preserves its nonzero slope, one
digit higher, for any positive odd p. -/
theorem odd_power (p A : Nat) (odd : p%2=1) :
    ∃ w, (1+p*A)^p=1+(p*p)*(A+p*w) := by
  obtain ⟨w,e⟩ := cubic_expansion p A p
  have hp : 2*(p/2)+1=p := by omega
  have ht := odd_tri (p/2)
  rw [hp] at ht
  refine ⟨A*A*(p/2)+w,?_⟩
  rw [e,ht]
  grind

private theorem unit_congr {p a b : Nat} (ha : p.Coprime a) (eq : b%p=a%p) :
    p.Coprime b := by
  change p.gcd b=1
  rw [Nat.gcd_rec p b,eq,←Nat.gcd_rec]
  exact ha

/-- The p² powers indexed below p² hit every residue modulo p³ that
reduces to x modulo p, provided x and the slope A are units. -/
theorem orbit_mod_cube {p x A t : Nat} (odd : p%2=1)
    (unit : p.Coprime (x*A)) (same : x%p=t%p) :
    ∃ k, k<p*p ∧ (x*(1+p*A)^k)%(p*p*p)=t%(p*p*p) := by
  have pos : 0<p := by omega
  obtain ⟨a,ha,first⟩ := lift_digit pos (Nat.dvd_refl p) unit same
  obtain ⟨w,ep⟩ := odd_power p A odd
  have d : p ∣ p*p := Nat.dvd_mul_right _ _
  have redu := congrArg (fun z : Nat => z%p) first
  simp only [Nat.mod_mod_of_dvd _ d] at redu
  have slope : (A+p*w)%p=A%p := by
    rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right _ _),Nat.add_zero,Nat.mod_mod]
  have combined : ((x*(1+p*A)^a)*(A+p*w))%p=(x*A)%p := by
    rw [Nat.mul_mod (x*_) _,Nat.mul_mod x A,redu,←same,slope]
  obtain ⟨b,hb,second⟩ := lift_digit pos d
    (unit_congr unit combined) first
  refine ⟨a+p*b,?_,?_⟩
  · have h := Nat.mul_le_mul_left p (show b+1≤p by omega)
    rw [Nat.mul_succ] at h
    omega
  · rw [Nat.pow_add,Nat.pow_mul,ep,←Nat.mul_assoc]
    exact second

/-- Fix n and keep the base term C unchanged. Among p² consecutive
multipliers one leaves remainder p² modulo p³. The size hypothesis ensures
each trial lies below the input, so natural subtraction is exact. -/
theorem exact_two_fixed {n C x A p : Nat} (gt : 1<p) (odd : p%2=1)
    (unit : p.Coprime (x*A)) (same : x%p=(n-C)%p) (room : p*p≤n-C)
    (size : x*(1+p*A)^(p*p-1) ≤ n-C) :
    ∃ k, k<p*p ∧
      let r := n-C-x*(1+p*A)^k
      r%(p*p*p)=p*p ∧ p*p ∣ r ∧ ¬p*p*p ∣ r := by
  let v := n-C-p*p
  have ev : v+p*p=n-C := by dsimp [v]; omega
  have target : x%p=v%p := by
    rw [same,←ev,Nat.add_mod,Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right p p),Nat.add_zero,Nat.mod_mod]
  obtain ⟨k,hk,hit⟩ := orbit_mod_cube odd unit target
  have pmono : (1+p*A)^k ≤ (1+p*A)^(p*p-1) := by
    by_cases zero : p*A=0
    · simp [zero]
    · exact Nat.pow_le_pow_of_le (by omega) (by omega)
  have le := Nat.mul_le_mul_left x pmono
  obtain ⟨a,b,e⟩ := Nat.mod_eq_mod_iff.mp hit
  let r := n-C-x*(1+p*A)^k
  have restored : r+x*(1+p*A)^k=n-C := by dsimp [r]; omega
  have congr : r%(p*p*p)=(p*p)%(p*p*p) :=
    Nat.mod_eq_mod_iff.mpr ⟨b,a,by omega⟩
  have pp := Nat.mul_pos (by omega : 0<p) (by omega : 0<p)
  have bound : p*p<p*p*p := by
    simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left gt pp
  rw [Nat.mod_eq_of_lt bound] at congr
  have red := congrArg (fun z : Nat => z%(p*p)) congr
  simp only [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (p*p) p),Nat.mod_self] at red
  exact ⟨k,hk,congr,Nat.dvd_of_mod_eq_zero red,fun hd => by
    rw [Nat.mod_eq_zero_of_dvd hd] at congr; omega⟩

/-- Adjust an exponent by multiples of H while keeping every previously
fixed modulus for which the step g^H is one. The returned remainder has
exact valuation two at p when p is prime. -/
theorem column_exact_two {n C z g e H A p : Nat} (gt : 1<p) (odd : p%2=1)
    (step : g^H=1+p*A) (unit : p.Coprime (z*g^e*A))
    (same : (z*g^e)%p=(n-C)%p) (room : p*p≤n-C)
    (size : z*g^(e+H*(p*p-1)) ≤ n-C) :
    ∃ k, k<p*p ∧
      (∀ m, (g^H)%m=1%m → (z*g^(e+H*k))%m=(z*g^e)%m) ∧
      let r := n-C-z*g^(e+H*k)
      r%(p*p*p)=p*p ∧ p*p ∣ r ∧ ¬p*p*p ∣ r := by
  have expand (j : Nat) : z*g^(e+H*j)=(z*g^e)*(g^H)^j := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_assoc]
  rw [expand,step] at size
  obtain ⟨k,hk,hit⟩ := exact_two_fixed gt odd unit same room size
  refine ⟨k,hk,?_,?_⟩
  · intro m hm
    have one : ((g^H)^k)%m=1%m := by
      rw [Nat.pow_mod (g^H),hm,←Nat.pow_mod,Nat.one_pow]
    rw [expand,Nat.mul_mod (z*g^e) _,one,←Nat.mul_mod,Nat.mul_one]
  · rw [expand,step]
    exact hit

end SunPrimeLift

