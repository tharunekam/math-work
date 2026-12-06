import SixCoprimeData
import FiveFinite

set_option autoImplicit false
namespace A154258.DisjointFactors
open Nat A154258.Five

private theorem odd_from_mod (n : ℕ) (h : n%2=1) : Odd n := ⟨n/2,by omega⟩

private theorem residual_coprime_lift (a b k : ℕ) (h : Coprime a b) (smooth : a-b ∣ 210^7) :
    Coprime (a+210*k) (b+210*k) := by
  by_contra failure
  obtain ⟨p,prime,diva,divb⟩ := Nat.Prime.not_coprime_iff_dvd.mp failure
  have diff : p ∣ a-b := by simpa only [Nat.add_sub_add_right] using Nat.dvd_sub diva divb
  have p210 : p ∣ 210 := prime.dvd_of_dvd_pow (diff.trans smooth)
  have pk : p ∣ 210*k := dvd_mul_of_dvd_left p210 k
  have pa : p ∣ a := by simpa using Nat.dvd_sub diva pk
  have pb : p ∣ b := by simpa using Nat.dvd_sub divb pk
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,prime,pa,pb⟩) h

private theorem periodic_safe (n : ℕ) (lo : 1260≤n) :
    Safe (big ((n-1260)%210)) n := by
  let r := (n-1260)%210
  let k := (n-1260)/210
  have hr : r<210 := Nat.mod_lt _ (by decide)
  have origin : n=1260+r+210*k := by
    have eq := Nat.mod_add_div (n-1260) 210
    change r+210*k=n-1260 at eq
    omega
  obtain ⟨⟨items,pairs⟩,smooth⟩ := periodic_checked r hr
  have residual (i : Fin 6) : n-(big r i).1 = (1260+r-(big r i).1)+210*k := by
    have cap := (items i).1
    omega
  constructor
  · intro i
    have t := items i
    change (big r i).1+3≤n ∧ (n-(big r i).1)%2=1
    rw [residual]
    omega
  · intro i j lt
    obtain ⟨order,coprime⟩ := pairs i j lt
    change (big r i).1<(big r j).1 ∧ Coprime (n-(big r i).1) (n-(big r j).1)
    refine ⟨order,?_⟩
    rw [residual,residual]
    apply residual_coprime_lift _ _ _ coprime
    have hi := (items i).1
    have hj := (items j).1
    rw [show 1260+r-(big r i).1-(1260+r-(big r j).1)=(big r j).1-(big r i).1 by omega]
    exact smooth i j lt

/-- Every input from 33 admits six genuine bounded shifts with pairwise disjoint odd residual factorizations. -/
theorem six_coprime_candidates (n : ℕ) (hn : 33≤n) :
    ∃ h : Fin 6 → ℕ,
      (∀ i, Eligible (h i) ∧ h i≤1161 ∧ 3≤n-h i ∧ Odd (n-h i)) ∧
      (∀ i j, i<j → h i<h j ∧ Coprime (n-h i) (n-h j)) := by
  have find : ∃ w : Fin 6 → Stamp, (∀ i, Verified (w i)) ∧ Safe w n := by
    by_cases smallN : n<1260
    · exact ⟨small n,small_verified n,small_checked n hn smallN⟩
    · exact ⟨big ((n-1260)%210),big_verified _,periodic_safe n (by omega)⟩
  obtain ⟨w,verified,items,pairs⟩ := find
  refine ⟨fun i => (w i).1,?_,pairs⟩
  intro i
  obtain ⟨s,t,parity,sum,cap⟩ := verified i
  have odd : Odd (fib (w i).2.1) ∨ Odd (fib (w i).2.2) :=
    parity.imp (odd_from_mod _) (odd_from_mod _)
  have hit : Eligible (w i).1 := ⟨(w i).2.1,(w i).2.2,s,t,odd,sum⟩
  have positive := (items i).1
  change Eligible (w i).1 ∧ (w i).1≤1161 ∧ 3≤n-(w i).1 ∧ Odd (n-(w i).1)
  exact ⟨hit,cap,by omega,odd_from_mod _ (items i).2⟩

#print axioms six_coprime_candidates
end A154258.DisjointFactors
