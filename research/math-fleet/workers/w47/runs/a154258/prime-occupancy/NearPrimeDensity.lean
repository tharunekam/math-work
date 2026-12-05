module

prelude
public import PrefixDensityBudget
public import DiscardSmall
import Init.RCases
import Init.Data.Int.Pow

@[expose] public section
namespace A154258.Multiplicity.Core

theorem near_prefix_budget (N q m X P : Nat) (hN : 0<N) (hp : 0<P)
    (hx : 0<X) (hm : m≤100*q*N) (supply : X≤5*m*P) :
    (2*X+1)*(N/(6000*q))+(P/4)*(N*N)<(N*N)*P := by
  let r := 2*X+1
  let k := N/(6000*q)
  have hR : r ≤ (15*m)*P := by
    have h := Nat.mul_le_mul_left 3 supply
    have id : 3*(5*m*P)=(15*m)*P := by rw [←Nat.mul_assoc,←Nat.mul_assoc]
    dsimp [r]
    omega
  have h1 := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right k hR)
  have h2 := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 60 hm)
  have h3 := Nat.mul_le_mul_right N (Nat.div_mul_le_self N (6000*q))
  change k*(6000*q)*N ≤ N*N at h3
  have z1 : 4*(15*m*P*k)=(60*m*k)*P := by
    calc
      _ = (4*15)*(m*(P*k)) := by simp only [Nat.mul_assoc]
      _ = (60*m*k)*P := by rw [Nat.mul_comm P k]; simp only [Nat.mul_assoc]; rw [← Nat.mul_assoc 4 15]
  have z2 : 60*(100*q*N)*k = k*(6000*q)*N := by
    calc
      _ = ((60*100)*q*N)*k := by simp only [Nat.mul_assoc]
      _ = _ := by rw [Nat.mul_comm _ k]; simp only [Nat.mul_assoc]; rw [← Nat.mul_assoc 60 100]
  rw [z2] at h2
  rw [z1] at h1
  have light := Nat.le_trans h1 (Nat.mul_le_mul_right P (Nat.le_trans h2 h3))
  have hb := Nat.mul_le_mul_left (N*N) (Nat.div_mul_le_self P 4)
  have eq : (N*N)*(P/4*4)=4*((P/4)*(N*N)) := by
    rw [Nat.mul_comm (N*N) _,Nat.mul_comm (P/4) 4,Nat.mul_assoc]
  rw [eq] at hb
  have hpos := Nat.mul_pos (Nat.mul_pos hN hN) hp
  change r*k+(P/4)*(N*N)<(N*N)*P
  omega

/-- At a dyadic scale, the shift is constrained by a user-chosen integer
power while the two witness indices and multiplicity have logarithmic size.
Discarding small inputs gives a uniform pointwise lower bound for n. -/
theorem near_prime_density_of_supply (f : Nat → Nat) (hf : FibonacciLaws f)
    (N q m : Nat) (hN : 301≤N) (hq : 0<q)
    (fits : q*(42*N+44)≤m) (hm : m≤100*q*N) (ps : List Nat)
    (hp : ps.Nodup) (hp' : 0<ps.length) (upper : ∀ p ∈ ps, p≤2^m)
    (supply : 2^m ≤ 5*m*ps.length) :
    ∃ ns : List Nat, ns.Nodup ∧ 2^m≤80*m*ns.length ∧
      ∀ n ∈ ns, 300<n ∧ n≤2*2^m ∧ 2^m≤80*m*(n+1) ∧
        ∃ pp : List Nat, pp.Nodup ∧ N/(6000*q)<pp.length ∧
          ∀ p ∈ pp, p ∈ ps ∧ (n-p)^q ≤ 2^m ∧ ∃ s t : Nat,
            N<s ∧ N<t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ p+f s+f t^2=n := by
  let X := 2^m
  obtain ⟨shifts,huniq,hlen,hval⟩ := periodic_shift_grid f hf 3 1 0 N (by decide)
  have expo : 42*N+44≤m := Nat.le_trans (Nat.le_mul_of_pos_left _ hq) fits
  have maxval (v : Nat) (hv : v ∈ shifts) : v ≤ 2^(42*N+44) := by
    obtain ⟨_,_,_,_,_,_,_,hh⟩ := hval v hv
    simpa only [third_period_exponent] using hh
  have bounds : ∀ v ∈ shifts, ∀ p ∈ ps, v+p<2*X+1 := by
    intro v hv p hp
    have h1 : v≤X := Nat.le_trans (maxval v hv) (Nat.pow_le_pow_right (by decide) expo)
    have h2 : p≤X := upper p hp
    omega
  have bud := near_prefix_budget N q m X ps.length (by omega) hp' (Nat.two_pow_pos m) hm supply
  obtain ⟨old,hU,hnum,hall⟩ := many_additive_inputs shifts ps huniq hp (2*X+1) (N/(6000*q))
    (ps.length/4) bounds (by rw [hlen]; exact bud)
  have hnum' : ps.length ≤ 4*old.length := by omega
  have oldsize : X≤20*m*old.length := by
    have h := Nat.mul_le_mul_left (5*m) hnum'
    have eq : 5*m*(4*old.length)=20*m*old.length := by rw [←Nat.mul_assoc,Nat.mul_right_comm 5 m 4]
    rw [eq] at h
    exact Nat.le_trans supply h
  obtain ⟨ns,hns,hcount,ret⟩ := discard_small_inputs old hU (by omega)
  have scale (b : Nat) (hh : old.length≤4*b) : X≤80*m*b := by
    have h := Nat.mul_le_mul_left (20*m) hh
    have eq : 20*m*(4*b)=80*m*b := by rw [←Nat.mul_assoc,Nat.mul_right_comm 20 m 4]
    rw [eq] at h
    exact Nat.le_trans oldsize h
  refine ⟨ns,hns,scale _ hcount,?_⟩
  intro n hn
  obtain ⟨hmem,hmin⟩ := ret n hn
  obtain ⟨hub,ws,hk,hp',_,witness⟩ := hall n hmem
  have pts (w : Nat × Nat) (hw : w ∈ ws) : 300<n ∧ w.2 ∈ ps ∧
      (n-w.2)^q≤X ∧ ∃ s t : Nat,
        N<s ∧ N<t ∧ 1<s ∧ 1<t ∧ f s%2=1 ∧ w.2+f s+f t^2=n := by
    obtain ⟨hv,hp,he⟩ := witness w hw
    obtain ⟨i,j,hi,hj,hi',hj',heq,_⟩ := hval w.1 hv
    have hlarge := hf.lower (show 5≤1+3*i by omega)
    have hodd : f (1+3*i)%2=1 := by rw [Nat.add_comm 1]; exact odd_at_three_mul_add_one f hf.one hf.recurrence _
    have hpw : (n-w.2)^q≤X := by
      have eq : n-w.2=w.1 := by omega
      rw [eq]
      calc
        _ ≤ (2^(42*N+44))^q := Nat.pow_le_pow_left (maxval w.1 hv) _
        _ = 2^(q*(42*N+44)) := by rw [←Nat.pow_mul,Nat.mul_comm (42*N+44) q]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) fits
    exact ⟨by omega,hp,hpw,_,_,hi,hj,hi',hj',hodd,by omega⟩
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt hk)
  refine ⟨(pts w hw).1,by omega,scale _ (Nat.le_of_lt hmin),ws.map Prod.snd,hp',by simpa using hk,?_⟩
  intro p hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact (pts z hz).2

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.near_prefix_budget
#print axioms A154258.Multiplicity.Core.near_prime_density_of_supply
