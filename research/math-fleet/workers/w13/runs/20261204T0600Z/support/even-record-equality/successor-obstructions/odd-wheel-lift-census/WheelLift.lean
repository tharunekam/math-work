import Mathlib

namespace W13OddWheelLift

-- Divisor-pairing proof from the verified W13 Mod17BranchPrime source.
theorem divisor_pair_lower {m d : ℕ} (dvd : d ∣ m) (large : d*d < m) :
    2*d.divisors.card ≤ m.divisors.card := by
  classical
  obtain ⟨q,rfl⟩ := dvd
  have hd : 0 < d := by
    by_contra! hz
    have he : d=0 := by omega
    simp [he] at large
  have hq : d < q := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_left d h)) large
  have hqp : 0 < q := by omega
  let B := d.divisors.image (q*·)
  have dis : Disjoint d.divisors B := by
    rw [Finset.disjoint_left]
    intro x hx hb
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hu := Nat.le_of_dvd hd (Nat.dvd_of_mem_divisors hx)
    have h1 := Nat.pos_of_mem_divisors hy
    have hl : q ≤ q*y := by simpa using Nat.mul_le_mul_left q h1
    omega
  have hsub : d.divisors ∪ B ⊆ (d*q).divisors := by
    intro x hx
    refine Nat.mem_divisors.mpr ⟨?_,Nat.mul_ne_zero hd.ne' hqp.ne'⟩
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Nat.dvd_of_mem_divisors hx).mul_right q
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa only [Nat.mul_comm d q] using Nat.mul_dvd_mul_left q (Nat.dvd_of_mem_divisors hy)
  have bc : B.card=d.divisors.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hqp h)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint dis,bc] at hc
  omega

private theorem power_multiple {b p k E : ℕ} (hd : k ∣ E)
    (h : b^k ≡ 1 [MOD p]) : b^E ≡ 1 [MOD p] := by
  obtain ⟨u,rfl⟩ := hd
  simpa [pow_mul] using h.pow u

private theorem lift_table {b m a k : ℕ} (hm : 0<m) (ha : a ∣ m)
    (hb : b%a ≠ 0)
    (tab : ∀ x : Fin m, x.val%a ≠ 0 → x.val^k ≡ 1 [MOD m]) :
    b^k ≡ 1 [MOD m] := by
  have hred : b ≡ b%m [MOD m] := by simp [Nat.ModEq]
  have hredA := hred.of_dvd ha
  change b%a = (b%m)%a at hredA
  have hb' : (b%m)%a ≠ 0 := by rwa [← hredA]
  exact (hred.pow k).trans (tab ⟨b%m,Nat.mod_lt _ hm⟩ hb')

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table64 : ∀ x : Fin 64, x.val%2 ≠ 0 → x.val^16 ≡ 1 [MOD 64] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table27 : ∀ x : Fin 27, x.val%3 ≠ 0 → x.val^18 ≡ 1 [MOD 27] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table25 : ∀ x : Fin 25, x.val%5 ≠ 0 → x.val^20 ≡ 1 [MOD 25] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table49 : ∀ x : Fin 49, x.val%7 ≠ 0 → x.val^42 ≡ 1 [MOD 49] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table121 : ∀ x : Fin 121, x.val%11 ≠ 0 → x.val^110 ≡ 1 [MOD 121] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table169 : ∀ x : Fin 169, x.val%13 ≠ 0 → x.val^156 ≡ 1 [MOD 169] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table29 : ∀ x : Fin 29, x.val%29 ≠ 0 → x.val^28 ≡ 1 [MOD 29] := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table31 : ∀ x : Fin 31, x.val%31 ≠ 0 → x.val^30 ≡ 1 [MOD 31] := by decide

-- Exact unit-power component lift; CRT recombination is in the ordinary proof.
theorem wheel_components {B E : ℕ} (hE : 720720 ∣ E)
    (h2 : B%2≠0) (h3 : B%3≠0) (h5 : B%5≠0)
    (h7 : B%7≠0) (h11 : B%11≠0) (h13 : B%13≠0) :
    B^E ≡ 1 [MOD 64] ∧ B^E ≡ 1 [MOD 27] ∧
    B^E ≡ 1 [MOD 25] ∧ B^E ≡ 1 [MOD 49] ∧
    B^E ≡ 1 [MOD 121] ∧ B^E ≡ 1 [MOD 169] := by
  exact ⟨power_multiple ((by decide : 16 ∣ 720720).trans hE) (lift_table (by decide) (by decide) h2 table64),
    power_multiple ((by decide : 18 ∣ 720720).trans hE) (lift_table (by decide) (by decide) h3 table27),
    power_multiple ((by decide : 20 ∣ 720720).trans hE) (lift_table (by decide) (by decide) h5 table25),
    power_multiple ((by decide : 42 ∣ 720720).trans hE) (lift_table (by decide) (by decide) h7 table49),
    power_multiple ((by decide : 110 ∣ 720720).trans hE) (lift_table (by decide) (by decide) h11 table121),
    power_multiple ((by decide : 156 ∣ 720720).trans hE) (lift_table (by decide) (by decide) h13 table169)⟩

private theorem reject_at16 {n p : ℕ} (hn : 16 ∣ n)
    (hres : n ≡ 16 [MOD p]) (hc : Nat.Coprime 16 p)
    (hs : (16*p)*(16*p)<n-16) (hm : 18<2*(16*p).divisors.card) :
    18 < (n-16).divisors.card := by
  have hd : 16*p ∣ n-16 := hc.mul_dvd_of_dvd_of_dvd
    (Nat.dvd_sub hn (dvd_refl 16)) hres.symm.dvd'
  have hlo := divisor_pair_lower hd hs
  omega

-- This is the concrete uniform all-base successor obstruction for the new lift.
-- The hypothesis n+1=B^E+E is n=r+tau(r)-2 when tau(r)=E+1.
theorem two_absent_at16 {B E n : ℕ} (hB : B.Prime) (hodd : B%2≠0)
    (hE : 720720 ∣ E) (h29 : E%29=16) (h31 : E%31=16)
    (heq : n+1=B^E+E) (hn : 246032<n) :
    18 < (n-16).divisors.card := by
  have h64 : B^E ≡ 1 [MOD 64] := power_multiple
    ((by decide : 16 ∣ 720720).trans hE) (lift_table (by decide) (by decide) hodd table64)
  have h16 := h64.of_dvd (by decide : 16 ∣ 64)
  have he16 : E%16=0 := Nat.mod_eq_zero_of_dvd ((by decide : 16 ∣ 720720).trans hE)
  have hh16 : n+1 ≡ 1+0 [MOD 16] := by
    rw [heq]
    exact h16.add he16
  change (n+1)%16=1 at hh16
  have hn16 : 16 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
  by_cases hb29 : B%29=0
  · have hBeq : 29=B := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 29) hB).mp
      (Nat.dvd_of_mod_eq_zero hb29)
    have hb31 : B%31≠0 := by rw [← hBeq]; decide
    have hp : B^E ≡ 1 [MOD 31] := power_multiple
      ((by decide : 30 ∣ 720720).trans hE) (lift_table (by decide) (by decide) hb31 table31)
    have hh : n+1 ≡ 1+16 [MOD 31] := by rw [heq]; exact hp.add h31
    change (n+1)%31=17 at hh
    have hr : n ≡ 16 [MOD 31] := by change n%31=16; omega
    exact reject_at16 hn16 hr (by decide) (by omega) (by decide)
  · have hp : B^E ≡ 1 [MOD 29] := power_multiple
      ((by decide : 28 ∣ 720720).trans hE) (lift_table (by decide) (by decide) hb29 table29)
    have hh : n+1 ≡ 1+16 [MOD 29] := by rw [heq]; exact hp.add h29
    change (n+1)%29=17 at hh
    have hr : n ≡ 16 [MOD 29] := by change n%29=16; omega
    exact reject_at16 hn16 hr (by decide) (by omega) (by decide)

theorem actual_successor {r n E : ℕ} (he : n+1=r+E) (hE : 17<E)
    (h : 18<(n-16).divisors.card) :
    r<n-16 ∧ n-16<n ∧ n+2<n-16+(n-16).divisors.card := by omega

#print axioms divisor_pair_lower
#print axioms wheel_components
#print axioms two_absent_at16
#print axioms actual_successor
end W13OddWheelLift
