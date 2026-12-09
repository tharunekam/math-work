import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In an ordered positive decomposition of 5/p with p prime and greater than
five, the largest denominator is always a multiple of p. This yields a two-
variable integral equation and a quantitative gap when p does not divide the
middle denominator. -/
namespace SierpinskiOrderedEgyptian

private theorem positive_right_factor {n p t : ℕ} (positive : 0 < n) (bound : n ≤ p*t) : 0 < t := by
  cases t with
  | zero => simp only [Nat.mul_zero] at bound; omega
  | succ t => exact Nat.zero_lt_succ t

private theorem first_bound {p x y z : ℕ} (_hp : p.Prime)
    (xy : x ≤ y) (yz : y ≤ z) (hy : 0 < y) (hz : 0 < z)
    (eqn : 5*x*y*z = p*(y*z+x*z+x*y)) : 5*x ≤ 3*p := by
  have cap : y*z+x*z+x*y ≤ 3*(y*z) := by
    nlinarith only [Nat.mul_le_mul_right z xy,Nat.mul_le_mul_right y (xy.trans yz)]
  by_contra! h
  have bad := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos hy hz)
  have bound := Nat.mul_le_mul_left p cap
  nlinarith only [bad,bound,eqn]

private theorem drop_shared {p x u v : ℕ} (hp : 0 < p)
    (eqn : 5*x*(p*u)*v = p*((p*u)*v+x*v+x*(p*u))) :
    v ∣ p*(u*x) := by
  have red : 5*x*u*v = p*u*v+x*v+p*(u*x) := by
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      p*(5*x*u*v) = 5*x*(p*u)*v := by ring
      _ = p*((p*u)*v+x*v+x*(p*u)) := eqn
      _ = p*(p*u*v+x*v+p*(u*x)) := by ring
  have h : v ∣ (p*u*v+x*v)+p*(u*x) := by
    rw [←red]
    exact dvd_mul_left v (5*x*u)
  have first : v ∣ p*u*v+x*v := Nat.dvd_add (dvd_mul_left v (p*u)) (dvd_mul_left v x)
  exact (Nat.dvd_add_right first).mp h

theorem largest_denominator {p x y z : ℕ} (hp : p.Prime) (p5 : 5 < p)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (xy : x ≤ y) (yz : y ≤ z)
    (eqn : 5*x*y*z = p*(y*z+x*z+x*y)) : p ∣ z := by
  have bound := first_bound hp xy yz hy hz eqn
  have xp : x < p := by omega
  by_contra miss
  have all : p ∣ 5*x*y*z := by rw [eqn]; exact dvd_mul_right p _
  have inside : p ∣ 5*x*y := (hp.dvd_mul.mp all).resolve_right miss
  have no5 : ¬p ∣ 5 := fun h => (Nat.not_le_of_lt p5) (Nat.le_of_dvd (by decide) h)
  have nox : ¬p ∣ x := fun h => (Nat.not_le_of_lt xp) (Nat.le_of_dvd hx h)
  have mid : p ∣ y := (hp.dvd_mul.mp inside).resolve_left (fun h =>
    (hp.dvd_mul.mp h).elim no5 nox)
  obtain ⟨m,em⟩ := mid
  have hm : 0 < m := positive_right_factor hy (le_of_eq em)
  have zm : z ∣ m*x := (hp.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_left
    (drop_shared hp.pos (by simpa only [em] using eqn))
  have small := Nat.le_of_dvd (Nat.mul_pos hm hx) zm
  have strict := Nat.mul_lt_mul_of_pos_left xp hm
  rw [em,Nat.mul_comm p m] at yz
  omega

/-- Positive ordered solutions are parameterized by the middle denominator
and the quotient of the largest denominator by the prime. -/
theorem ordered_iff {p x : ℕ} (hp : p.Prime) (p5 : 5 < p) (hx : 0 < x) :
    (∃ y z : ℕ, x ≤ y ∧ y ≤ z ∧ 5*x*y*z = p*(y*z+x*z+x*y)) ↔
    ∃ y t : ℕ, x ≤ y ∧ y ≤ p*t ∧ 5*x*y*t = p*y*t+x*p*t+x*y := by
  constructor
  · rintro ⟨y,z,xy,yz,h⟩
    obtain ⟨t,et⟩ := largest_denominator hp p5 hx (by omega) (by omega) xy yz h
    refine ⟨y,t,xy,et ▸ yz,?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p*(5*x*y*t) = 5*x*y*z := by rw [et]; ring
      _ = p*(y*z+x*z+x*y) := h
      _ = p*(p*y*t+x*p*t+x*y) := by rw [et]; ring
  · rintro ⟨y,t,xy,yz,h⟩
    refine ⟨y,p*t,xy,yz,?_⟩
    calc
      5*x*y*(p*t) = p*(5*x*y*t) := by ring
      _ = p*(p*y*t+x*p*t+x*y) := by rw [h]
      _ = p*(y*(p*t)+x*(p*t)+x*y) := by ring

/-- If only the largest of the last two denominators is divisible by p, their
ratio is at least p/x, hence at least 5/3. -/
theorem middle_gap {p x y z : ℕ} (hp : p.Prime) (p5 : 5 < p)
    (hx : 0 < x) (xy : x ≤ y) (yz : y ≤ z) (miss : ¬p ∣ y)
    (eqn : 5*x*y*z = p*(y*z+x*z+x*y)) : p*y ≤ x*z ∧ 5*y ≤ 3*z := by
  obtain ⟨t,et⟩ := largest_denominator hp p5 hx (by omega) (by omega) xy yz eqn
  have ht : 0 < t := positive_right_factor (by omega : 0 < y) (by simpa only [et] using yz)
  have swapped : 5*x*(p*t)*y = p*((p*t)*y+x*y+x*(p*t)) := by
    calc
      5*x*(p*t)*y = 5*x*y*z := by rw [et]; ring
      _ = p*(y*z+x*z+x*y) := eqn
      _ = p*((p*t)*y+x*y+x*(p*t)) := by rw [et]; ring
  have div : y ∣ t*x := (hp.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_left
    (drop_shared hp.pos swapped)
  have size := Nat.le_of_dvd (Nat.mul_pos ht hx) div
  have first : p*y ≤ x*z := by
    calc p*y ≤ p*(t*x) := Nat.mul_le_mul_left p size
         _ = x*z := by rw [et]; ring
  refine ⟨first,?_⟩
  have cap := first_bound hp xy yz (by omega) (by omega) eqn
  have combined : p*(5*y) ≤ p*(3*z) := by
    nlinarith only [Nat.mul_le_mul_left 5 first,Nat.mul_le_mul_right z cap]
  by_contra! bad
  exact (Nat.not_lt_of_ge combined) (Nat.mul_lt_mul_of_pos_left bad hp.pos)


private theorem factor_balance {p x y t f a b : ℕ} (hf : 0 < f)
    (hy : f*y=p*x+a) (ht : f*t=x+b) :
    f*y*t=p*x*t+x*y ↔ a*b=p*x*x := by
  have eqn : a*b+f*(p*x*t+x*y) = p*x*x+f*(f*y*t) := by
    calc
      a*b+f*(p*x*t+x*y) = a*b+p*x*(f*t)+x*(f*y) := by ring
      _ = a*b+p*x*(x+b)+x*(p*x+a) := by rw [ht,hy]
      _ = p*x*x+(p*x+a)*(x+b) := by ring
      _ = p*x*x+(f*y)*(f*t) := by rw [ht,hy]
      _ = p*x*x+f*(f*y*t) := by ring
  constructor
  · intro h; rw [h] at eqn; omega
  · intro h; rw [h] at eqn
    exact Nat.eq_of_mul_eq_mul_left hf (show f*(f*y*t)=f*(p*x*t+x*y) by omega)

private theorem offset_equation {p x y t f : ℕ} (total : 5*x=p+f) :
    5*x*y*t=p*y*t+x*p*t+x*y ↔ f*y*t=p*x*t+x*y := by
  have sum : 5*x*y*t=p*y*t+f*y*t := by rw [total]; ring
  have ex : x*p*t=p*x*t := by ring
  rw [sum,ex]
  omega

/-- Fix the smallest denominator x and positive offset f=5x-p. The two
positive factors of p*x² determine the entire ordered triple, including
which of the two complementary factors is on the largest-denominator side. -/
theorem ordered_iff_divisor_pair {p x f : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (hf : 0<f) (total : 5*x=p+f) :
    (∃ y z : ℕ, x≤y ∧ y≤z ∧ 5*x*y*z=p*(y*z+x*z+x*y)) ↔
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ a*b=p*x*x ∧ f∣p*x+a ∧ f∣x+b ∧
      f*x≤p*x+a ∧ a≤p*b := by
  rw [ordered_iff hp p5 hx]
  constructor
  · rintro ⟨y,t,xy,yt,form⟩
    have hy : 0<y := by omega
    have ht : 0<t := positive_right_factor hy yt
    have reduced := (offset_equation total).mp form
    have left : p*x<f*y := by
      by_contra! neg
      have e := Nat.mul_le_mul_right t neg
      nlinarith only [reduced,e,Nat.mul_pos hx hy]
    have right : x<f*t := by
      by_contra! neg
      have e := Nat.mul_le_mul_right y neg
      nlinarith only [reduced,e,Nat.mul_pos (Nat.mul_pos hp.pos hx) ht]
    let a := f*y-p*x
    let b := f*t-x
    have ea : f*y=p*x+a := by dsimp [a]; omega
    have eb : f*t=x+b := by dsimp [b]; omega
    have limits : p*x+a ≤ p*x+p*b := by
      calc p*x+a = f*y := ea.symm
           _ ≤ f*(p*t) := Nat.mul_le_mul_left f yt
           _ = p*(f*t) := by ring
           _ = p*x+p*b := by rw [eb]; ring
    exact ⟨a,b,by dsimp [a]; omega,by dsimp [b]; omega,
      (factor_balance hf ea eb).mp reduced,⟨y,ea.symm⟩,⟨t,eb.symm⟩,
      ea ▸ Nat.mul_le_mul_left f xy,by omega⟩
  · rintro ⟨a,b,_,_,ab,⟨y,ey⟩,⟨t,et⟩,low,ordered⟩
    have xy : x≤y := by
      by_contra! bad
      have strict := Nat.mul_lt_mul_of_pos_left bad hf
      omega
    have yt : y≤p*t := by
      by_contra! bad
      have strict := Nat.mul_lt_mul_of_pos_left bad hf
      have eqn : f*(p*t)=p*x+p*b := by
        calc f*(p*t) = p*(f*t) := by ring
             _ = p*(x+b) := by rw [←et]
             _ = p*x+p*b := by ring
      omega
    exact ⟨y,t,xy,yt,(offset_equation total).mpr ((factor_balance hf ey.symm et.symm).mpr ab)⟩


/-- A solution with p not dividing its middle denominator has positive
parameters k and u with xt=yk, and 5xu=pu+5k+1. -/
theorem ratio_parameters {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (miss : ¬p∣y)
    (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) :
    ∃ t k u : ℕ, 0<t ∧ 0<k ∧ 0<u ∧ z=p*t ∧ t*x=y*k ∧
      5*x*u=p*u+5*k+1 ∧ 5*x≤p+5*k+1 ∧ x*u=t+k := by
  have hy : 0<y := by omega
  obtain ⟨t,et⟩ := largest_denominator hp p5 hx hy (by omega) xy yz eqn
  have ht : 0<t := positive_right_factor hy (by simpa only [et] using yz)
  have swapped : 5*x*(p*t)*y=p*((p*t)*y+x*y+x*(p*t)) := by
    calc 5*x*(p*t)*y = 5*x*y*z := by rw [et]; ring
         _ = p*(y*z+x*z+x*y) := eqn
         _ = p*((p*t)*y+x*y+x*(p*t)) := by rw [et]; ring
  obtain ⟨k,ek⟩ := (hp.coprime_iff_not_dvd.mpr miss).symm.dvd_of_dvd_mul_left
    (drop_shared hp.pos swapped)
  have hk : 0<k := by
    by_contra! bad
    have : k=0 := by omega
    have pos := Nat.mul_pos ht hx
    simp [this] at ek
    omega
  have small : 5*x*t=p*t+p*k+x := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hp.pos hy)
    calc
      (p*y)*(5*x*t) = 5*x*y*z := by rw [et]; ring
      _ = p*(y*z+x*z+x*y) := eqn
      _ = p*(y*(p*t)+p*(t*x)+x*y) := by rw [et]; ring
      _ = (p*y)*(p*t+p*k+x) := by rw [ek]; ring
  have diff : 5*t=(5*t-1)+1 := by omega
  have prod : (5*t-1)*x=p*(t+k) := by
    have a : (5*t)*x=p*(t+k)+x := by
      calc (5*t)*x=5*x*t := by ring
           _ = p*t+p*k+x := small
           _ = p*(t+k)+x := by ring
    rw [diff,Nat.add_mul,Nat.one_mul] at a
    omega
  have xp : x<p := by have := first_bound hp xy yz hy (by omega) eqn; omega
  have nox : ¬p∣x := fun h => (Nat.not_le_of_lt xp) (Nat.le_of_dvd hx h)
  have div : p∣(5*t-1)*x := ⟨t+k,prod⟩
  obtain ⟨u,eu⟩ := (hp.dvd_mul.mp div).resolve_right nox
  have hu : 0<u := by
    by_contra! bad
    have : u=0 := by omega
    simp [this] at eu
    omega
  have xu : x*u=t+k := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc p*(x*u) = (p*u)*x := by ring
         _ = (5*t-1)*x := by rw [eu]
         _ = p*(t+k) := prod
  have recn : 5*x*u=p*u+5*k+1 := by
    calc 5*x*u = 5*(t+k) := by rw [←xu]; ring
         _ = p*u+5*k+1 := by omega
  refine ⟨t,k,u,ht,hk,hu,et,ek,recn,?_,xu⟩
  by_contra! bad
  have opp := Nat.mul_lt_mul_of_pos_right bad hu
  have floor := Nat.le_mul_of_pos_right (5*k+1) hu
  nlinarith only [opp,recn,floor]

/-- The sharp global ratio is attained by the ordered triple (2,6,21) for 5/7. -/
theorem sharp_middle_gap {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (miss : ¬p∣y)
    (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) : 7*y≤2*z := by
  obtain ⟨t,k,u,ht,hk,hu,ez,ek,recn,cap,_⟩ := ratio_parameters hp p5 hx xy yz miss eqn
  have p7 : 7≤p := by
    by_contra! bad
    have : p=6 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 6) hp
  have coeff : 7*x≤2*p*k := by
    by_cases small : k=1
    · subst k
      by_cases large : 14≤p
      · omega
      have primes : ∀ q : Fin 14, 5<q.val → q.val.Prime →
          q.val=7 ∨ q.val=11 ∨ q.val=13 := by decide
      rcases primes ⟨p,by omega⟩ p5 hp with h|h|h <;> change p=_ at h <;> omega
    · have h1 := Nat.mul_le_mul_left p (show 7≤4*k by omega)
      have h2 := Nat.mul_le_mul_right k (show 35≤5*p by omega)
      have h3 := Nat.le_mul_of_pos_right p hk
      nlinarith only [cap,h1,h2,h3,p7]
  have scaled : x*(7*y)≤x*(2*z) := by
    calc
      x*(7*y) = (7*x)*y := by ring
      _ ≤ (2*p*k)*y := Nat.mul_le_mul_right y coeff
      _ = 2*p*(y*k) := by ring
      _ = x*(2*z) := by rw [←ek,ez]; ring
  exact Nat.le_of_mul_le_mul_left scaled hx

theorem sharp_middle_gap_equality :
    5*2*6*21 = 7*(6*21+2*21+2*6) ∧ ¬(7:ℕ)∣6 ∧ 7*6=2*21 := by decide


/-- Arithmetic parameters of an actual ordered type-I triple. Each conductor
divides the square of x, and its offset divides 5k+1. -/
theorem conductor_parameters {p x y z : ℕ} (hp : p.Prime) (p5 : 5<p)
    (hx : 0<x) (xy : x≤y) (yz : y≤z) (miss : ¬p∣y)
    (eqn : 5*x*y*z=p*(y*z+x*z+x*y)) :
    ∃ t k u F : ℕ, 0<t ∧ 0<k ∧ 0<u ∧ 0<F ∧ z=p*t ∧ t*x=y*k ∧
      p+F=5*x ∧ F*u=5*k+1 ∧ k∣x*x ∧ 5*x≤p+5*k+1 := by
  obtain ⟨t,k,u,ht,hk,hu,ez,ek,recn,cap,xu⟩ := ratio_parameters hp p5 hx xy yz miss eqn
  have strict : p<5*x := by
    by_contra! bad
    have bound := Nat.mul_le_mul_right u bad
    omega
  let F := 5*x-p
  have fpos : 0<F := by dsimp [F]; omega
  have total : p+F=5*x := by dsimp [F]; omega
  have fu : F*u=5*k+1 := by
    have h : (p+F)*u=p*u+5*k+1 := by rw [total]; exact recn
    rw [Nat.add_mul] at h
    omega
  have div : k∣u*(x*x) := by
    refine ⟨y+x,?_⟩
    calc
      u*(x*x)=(x*u)*x := by ring
      _=(t+k)*x := by rw [xu]
      _=y*k+k*x := by rw [Nat.add_mul,ek]
      _=k*(y+x) := by ring
  let g := Nat.gcd k u
  have gu : g∣u := Nat.gcd_dvd_right _ _
  have gk : g∣k := Nat.gcd_dvd_left _ _
  have gfu : g∣5*k+1 := fu ▸ gu.trans (dvd_mul_left u F)
  have g5 : g∣5*k := gk.trans (dvd_mul_left k 5)
  have ku : k.Coprime u := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right g5).mp gfu)
  exact ⟨t,k,u,F,ht,hk,hu,fpos,ez,ek,total,fu,ku.dvd_of_dvd_mul_left div,cap⟩

end SierpinskiOrderedEgyptian

#print axioms SierpinskiOrderedEgyptian.largest_denominator
#print axioms SierpinskiOrderedEgyptian.ordered_iff
#print axioms SierpinskiOrderedEgyptian.ordered_iff_divisor_pair
#print axioms SierpinskiOrderedEgyptian.sharp_middle_gap
#print axioms SierpinskiOrderedEgyptian.sharp_middle_gap_equality
