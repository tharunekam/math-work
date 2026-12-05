module

prelude
public import NearPrimeDensity
import Init.RCases
import Init.Data.Int.Pow

@[expose] public section
namespace A154258.Multiplicity.Core

/-- For any fixed positive integer exponent, many inputs in every large
initial segment have logarithmically many distinct prime witnesses with
(n-p)^q ≤ X. -/
theorem every_prefix_near_primes (f : Nat → Nat) (hf : FibonacciLaws f) (P : Nat → Prop)
    (supply : ∀ m : Nat, 2≤m → ∃ ps : List Nat, ps.Nodup ∧ 0<ps.length ∧
      (∀ p ∈ ps, P p ∧ p≤2^m) ∧ 2^m≤5*m*ps.length)
    (q X : Nat) (hq : 0<q) (large : 13000*q+1≤X.log2) :
    ∃ ns : List Nat, ns.Nodup ∧ X≤320*X.log2*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n≤X ∧ X≤320*X.log2*(n+1) ∧
        ∃ pp : List Nat, pp.Nodup ∧ X.log2<1000000*q*q*pp.length ∧
          ∀ p ∈ pp, P p ∧ (n-p)^q≤X ∧ ∃ s t : Nat,
            X.log2<101*q*s ∧ X.log2<101*q*t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ p+f s+f t^2=n := by
  let L := X.log2
  let m := L-1
  let a := m/q
  let N := (a-44)/42
  have h13000 : 13000≤a := (Nat.le_div_iff_mul_le hq).mpr (by dsimp [m,L]; omega)
  have h301 : 301≤N := by dsimp [N]; omega
  have ha1 : 42*N+44≤a := by dsimp [N]; omega
  have ha2 : a+1≤100*N := by dsimp [N]; omega
  have hma : q*a≤m := by simpa only [Nat.mul_comm q] using Nat.div_mul_le_self m q
  have fits := Nat.le_trans (Nat.mul_le_mul_left q ha1) hma
  have ha3 : m<(a+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self a)
  have hu := Nat.mul_le_mul_right q ha2
  have eq : (100*N)*q=(100*q)*N := Nat.mul_right_comm .. 
  rw [eq] at hu
  have up : m≤100*q*N := by omega
  have hL : L=m+1 := by dsimp [m,L]; omega
  have xne : X≠0 := by intro h; subst X; simp at large
  have low := (Nat.le_log2 xne).mp (show m+1≤X.log2 by change _≤L; omega)
  rw [Nat.pow_succ,Nat.mul_comm] at low
  have high := Nat.lt_log2_self (n:=X)
  change X < 2^(L+1) at high
  rw [hL,show m+1+1=m+2 by omega,Nat.pow_add,Nat.mul_comm] at high
  have bound (v : Nat) (hv : 2^m≤80*m*v) : X≤320*X.log2*v := by
    have hh := Nat.mul_le_mul_left 4 hv
    have id : 4*(80*m*v)=320*m*v := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
    rw [id] at hh
    have h4 : X<4*2^m := high
    exact Nat.le_trans (by omega : X≤320*m*v)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 320 (show m≤L by omega)))
  obtain ⟨ps,hpu,hpp,props,hcount⟩ := supply m (by dsimp [m,L]; omega)
  obtain ⟨ns,hns,hsize,all⟩ := near_prime_density_of_supply f hf N q m h301 hq fits up ps hpu hpp
    (fun p hp => (props p hp).2) hcount
  refine ⟨ns,hns,bound _ hsize,?_⟩
  intro n hn
  obtain ⟨h301,hnx,hsize,pp,hu,hdeg,points⟩ := all n hn
  have factor : 0<6000*q := Nat.mul_pos (by decide) hq
  have hpp : N<pp.length*(6000*q) := (Nat.div_lt_iff_lt_mul factor).mp hdeg
  have step := Nat.mul_lt_mul_of_pos_left hpp (Nat.mul_pos (by decide : 0<100) hq)
  have rearrange : 100*q*(pp.length*(6000*q))=(600000*q*q)*pp.length := by
    calc
      _ = (100*6000)*(q*q*pp.length) := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
      _ = _ := by simp only [Nat.mul_assoc]; rw [← Nat.mul_assoc 100 6000]
  rw [rearrange] at step
  have mass := Nat.mul_pos (Nat.mul_pos hq hq) (Nat.zero_lt_of_lt hdeg)
  have widen : 1000000*q*q*pp.length=1000000*(q*q*pp.length) := by simp only [Nat.mul_assoc]
  have small : 600000*q*q*pp.length=600000*(q*q*pp.length) := by simp only [Nat.mul_assoc]
  refine ⟨h301,Nat.le_trans hnx low,bound _ hsize,pp,hu,?_,?_⟩
  · change L<_
    rw [widen]
    rw [small] at step
    omega
  · intro p hp
    obtain ⟨hpr,hpow,s,t,hs,ht,hsi,hti,odd,he⟩ := points p hp
    have bigger {u : Nat} (hu : N<u) : L<101*q*u := by
      have h := Nat.mul_lt_mul_of_pos_left hu (Nat.mul_pos (by decide : 0<100) hq)
      have pos := Nat.mul_pos hq (Nat.zero_lt_of_lt hu)
      simp only [Nat.mul_assoc] at h up ⊢
      omega
    refine ⟨(props p hpr).1,Nat.le_trans hpow ?_,s,t,bigger hs,bigger ht,hsi,hti,odd,he⟩
    have hpos := Nat.two_pow_pos m
    omega

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.every_prefix_near_primes
