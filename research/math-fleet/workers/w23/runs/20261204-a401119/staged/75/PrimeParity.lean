import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.EightExact
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem parity_double_modulus (m : ℕ) :
    2^(2*m)-1 = (2^m-1)*(2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  have ha : 2^m-1+1 = 2^m := by omega
  have hh : (2^m-1)*(2^m+1)+1 = 2^m*2^m := by
    calc
      _ = (2^m-1+1)*(2^m-1+1) := by
        rw [show 2^m+1=(2^m-1)+2 by omega]
        ring
      _ = _ := by rw [ha]
  rw [show 2*m=m+m by omega, pow_add]
  omega

theorem parity_factors_coprime {m : ℕ} (hm : 0 < m) :
    Nat.Coprime (2^m-1) (2^m+1) := by
  have hq : 0 < (2:ℕ)^m := by positivity
  rw [show 2^m+1=(2^m-1)+2 by omega, Nat.coprime_self_add_right]
  exact (two_coprime_mersenne hm).symm

theorem parity_power_index_dvd {m k : ℕ} (hm : 2 ≤ m)
    (h : Nat.ModEq (2^m-1) (2^k) 1) : m ∣ k := by
  have ht : k%m < m := Nat.mod_lt _ (by omega)
  have hl : 1<2^m-1 := mersenne_one_lt hm
  have hrem : 2^(k%m)%(2^m-1) = 1 := by
    calc
      _ = 2^k%(2^m-1) := by simpa only [mul_one] using (power_index_remainder m 1 k).symm
      _ = 1 := Eq.trans h (Nat.mod_eq_of_lt hl)
  have he : 2^(k%m) = (2:ℕ)^0 :=
    (Nat.mod_eq_of_lt (power_lt_modulus hm ht)).symm.trans hrem
  exact Nat.dvd_of_mod_eq_zero (Nat.pow_right_injective (by decide : 2≤(2:ℕ)) he)

theorem parity_minus_one_dvd {m d : ℕ} (hm : 2 ≤ m) (hnorm : d%(2^m-1)=2^m-2) :
    2^m-1 ∣ d+1 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, hnorm, Nat.mod_eq_of_lt (by omega : 1<2^m-1),
    show 2^m-2+1=2^m-1 by omega, Nat.mod_self]

theorem parity_normalized_square_one {m d : ℕ} (hm : 2 ≤ m) (hnorm : d%(2^m-1)=2^m-2) :
    Nat.ModEq (2^m-1) (d*d) 1 := by
  have hd := (parity_minus_one_dvd hm hnorm).modEq_zero_nat
  have hz : (d : ZMod (2^m-1)) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hd
  have hdneg : (d : ZMod (2^m-1)) = -1 := by linear_combination hz
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simp [hdneg]

theorem parity_self_orbit_square_power {n d : ℕ} (hn : 0<n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) :
    ∃ k<n, Nat.ModEq (2^n-1) (d*d) (2^k) := by
  have hself : d%(2^n-1) ∈ orbit n d := by
    apply Finset.mem_image.mpr
    exact ⟨0, Finset.mem_range.mpr hn, by simp⟩
  rw [hs] at hself
  obtain ⟨k,hk,hh⟩ := Finset.mem_image.mp hself
  have hv : Nat.ModEq (2^n-1) (2^k*mersenneInverse n d) d := hh
  have hp := hv.symm.mul_right d
  rw [show 2^k*mersenneInverse n d*d = 2^k*(d*mersenneInverse n d) by ring] at hp
  exact ⟨k, Finset.mem_range.mp hk, hp.trans (by
    simpa only [mul_one] using (mersenne_inverse_spec hd).mul_left (2^k))⟩

theorem parity_normalized_self_square {m d : ℕ} (hm : 2 ≤ m)
    (hnorm : d%(2^m-1)=2^m-2) (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hs : orbit (2*m) d = orbit (2*m) (mersenneInverse (2*m) d)) :
    Nat.ModEq (2^(2*m)-1) (d^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (d^2) (2^m) := by
  obtain ⟨k,hk,hp⟩ := parity_self_orbit_square_power (by omega : 0<2*m) hd hs
  have hdiv : 2^m-1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_right _ _
  have hsmall := (hp.of_dvd hdiv).symm.trans (parity_normalized_square_one hm hnorm)
  have hkm := parity_power_index_dvd hm hsmall
  obtain ⟨u,hu⟩ := hkm
  have hu2 : u<2 := by
    by_contra! h
    have hle := Nat.mul_le_mul_left m h
    rw [← hu] at hle
    omega
  rcases (show u=0 ∨ u=1 by omega) with h | h
  · left
    simpa only [pow_two, hu, h, mul_zero, pow_zero] using hp
  · right
    simpa only [pow_two, hu, h, mul_one] using hp

theorem parity_normalized_square_slope {m d : ℕ} (hm : 2 ≤ m)
    (hnorm : d%(2^m-1)=2^m-2) (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hs : orbit (2*m) d = orbit (2*m) (mersenneInverse (2*m) d)) :
    d^2%(2^m+1)=1 ∨ d^2%(2^m+1)=2^m := by
  have hdiv : 2^m+1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_left _ _
  have hq : 0 < (2:ℕ)^m := by positivity
  rcases parity_normalized_self_square hm hnorm hd hs with h | h
  · exact Or.inl (Eq.trans (h.of_dvd hdiv) (Nat.mod_eq_of_lt (by omega)))
  · exact Or.inr (Eq.trans (h.of_dvd hdiv) (Nat.mod_eq_of_lt (by omega)))

theorem parity_self_orbit_invariant {n d e : ℕ} (hn : 2≤n) (hd : Nat.gcd d (2^n-1)=1)
    (hs : orbit n d = orbit n (mersenneInverse n d)) (he : e ∈ orbit n d) :
    orbit n e = orbit n (mersenneInverse n e) := by
  have hi := mersenne_inverse_mem_of_mem hn hd he
  exact ((orbit_eq_of_mem (by omega) he).trans hs).trans (orbit_eq_of_mem (by omega) hi).symm

theorem parity_normalized_member {m d : ℕ} (hm : 2 ≤ m)
    (hproj : orbit m (d%(2^m-1)) = orbit m (2^m-2)) :
    ∃ e ∈ orbit (2*m) d, e%(2^m-1)=2^m-2 := by
  have hq : 4≤(2:ℕ)^m := Nat.pow_le_pow_right (by decide : 0<2) hm
  have him : 2^m-2 ∈ orbit m (d%(2^m-1)) := by
    rw [hproj]
    apply Finset.mem_image.mpr
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [pow_zero, one_mul, Nat.mod_eq_of_lt (by omega : 2^m-2<2^m-1)]
  obtain ⟨k,hk,hr⟩ := Finset.mem_image.mp him
  have hdiv : 2^m-1 ∣ 2^(2*m)-1 := by
    rw [parity_double_modulus]
    exact dvd_mul_right _ _
  refine ⟨(2^k*d)%(2^(2*m)-1), Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (by have h := Finset.mem_range.mp hk; omega), rfl⟩, ?_⟩
  rw [Nat.mod_mod_of_dvd _ hdiv]
  simpa only [Nat.mul_mod, Nat.mod_mod] using hr

theorem parity_inverse_projection_normalized_square {m d : ℕ} (hm : 2 ≤ m)
    (hd : Nat.gcd d (2^(2*m)-1)=1)
    (hproj : orbit m (d%(2^m-1))=orbit m (2^m-2))
    (hs : orbit (2*m) d=orbit (2*m) (mersenneInverse (2*m) d)) :
    ∃ e∈orbit (2*m) d, e%(2^m-1)=2^m-2 ∧
      (Nat.ModEq (2^(2*m)-1) (e^2) 1 ∨ Nat.ModEq (2^(2*m)-1) (e^2) (2^m)) := by
  obtain ⟨e,he,hn⟩ := parity_normalized_member hm hproj
  exact ⟨e, he, hn, parity_normalized_self_square hm hn
    (orbit_member_coprime (by omega) hd he) (parity_self_orbit_invariant (by omega) hd hs he)⟩

theorem parity_normalized_sign_orbit {m d : ℕ} (hm : 2 ≤ m)
    (hdlt : d < 2^(2*m)-1) (hnorm : d%(2^m-1)=2^m-2)
    (hsign : d%(2^m+1)=1 ∨ d%(2^m+1)=2^m) :
    orbit (2*m) d = orbit (2*m) (2^(2*m)-2) := by
  let q := 2^m
  let M := 2^(2*m)-1
  let E := 2^(2*m)-2
  have hq : 4 ≤ q := Nat.pow_le_pow_right (by decide : 0<2) hm
  have hmpos : 1<M := mersenne_one_lt (by omega)
  have he : E+1=M := by dsimp only [E,M]; omega
  have hlow : q-1∣d+1 := parity_minus_one_dvd hm hnorm
  have hcop : Nat.Coprime (q-1) (q+1) := parity_factors_coprime (by omega)
  have hM : M=(q-1)*(q+1) := parity_double_modulus m
  change d<M at hdlt
  change d%(q+1)=1 ∨ d%(q+1)=q at hsign
  rcases hsign with hplus | hminus
  · have hlowq : q-1∣d+q :=
      Nat.modEq_zero_iff_dvd.mp (((power_period m).add_left d).trans hlow.modEq_zero_nat)
    have hhigh : q+1∣d+q := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hplus, Nat.mod_eq_of_lt (by omega : q<q+1),
        show 1+q=q+1 by omega, Nat.mod_self]
    have hall : M∣d+q := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlowq hhigh
    have hi : M∣q*E+q := by
      rw [show q*E+q=q*M by rw [← he]; ring]
      exact dvd_mul_left _ _
    have hmod : Nat.ModEq M (q*E) d :=
      Nat.ModEq.add_right_cancel' q (hi.modEq_zero_nat.trans hall.modEq_zero_nat.symm)
    apply orbit_eq_of_mem (by omega : 0<2*m)
    apply Finset.mem_image.mpr
    refine ⟨m, Finset.mem_range.mpr (by omega), ?_⟩
    exact Eq.trans hmod (Nat.mod_eq_of_lt hdlt)
  · have hhigh : q+1∣d+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hminus, Nat.mod_eq_of_lt (by omega : 1<q+1), Nat.mod_self]
    have hall : M∣d+1 := by
      rw [hM]
      exact hcop.mul_dvd_of_dvd_of_dvd hlow hhigh
    have hle : M≤d+1 := Nat.le_of_dvd (by omega) hall
    have hde : d=E := by omega
    rw [hde]

end

section

open OMA.S_oeis_a401119

theorem parity_prime_square_sign {p d r : ℕ} (hp : p.Prime) (hr : 0<r) (hrp : r<p)
    (h : Nat.ModEq p (d^2) (r^2)) : d%p=r ∨ d%p=p-r := by
  let : Fact p.Prime := ⟨hp⟩
  have he : (d : ZMod p)^2 = (r : ZMod p)^2 := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hprod : ((d : ZMod p)-r)*((d : ZMod p)+r)=0 := by linear_combination he
  rcases mul_eq_zero.mp hprod with hpos | hneg
  · exact Or.inl (Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp (sub_eq_zero.mp hpos))
      (Nat.mod_eq_of_lt hrp))
  · right
    have hsum : Nat.ModEq p (d+r) 0 := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_add, Nat.cast_zero] using hneg
    have hzero : (d%p+r)%p=0 := by
      calc
        _ = (d%p+r%p)%p := by rw [Nat.mod_eq_of_lt hrp]
        _ = (d+r)%p := (Nat.add_mod d r p).symm
        _ = 0 := Eq.trans hsum (Nat.zero_mod _)
    have hl := Nat.mod_lt d hp.pos
    have hge : p≤d%p+r := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hzero)
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega : d%p+r-p<p)] at hzero
    omega

theorem parity_prime_circle_roots {m j d : ℕ} (hj : 2*j=m) (hp : (2^m+1).Prime)
    (h : d^2%(2^m+1)=1 ∨ d^2%(2^m+1)=2^m) :
    d%(2^m+1)=1 ∨ d%(2^m+1)=2^m ∨ d%(2^m+1)=2^j ∨ d%(2^m+1)=2^m+1-2^j := by
  have hq : 0 < (2:ℕ)^m := by positivity
  have hjp : 2^j<2^m+1 := by
    have hle := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j ≤ m by omega)
    omega
  rcases h with h | h
  · have hh : Nat.ModEq (2^m+1) (d^2) (1^2) := by
      change d^2%(2^m+1)=1%(2^m+1)
      rw [Nat.mod_eq_of_lt (by omega : 1<2^m+1)]
      exact h
    rcases parity_prime_square_sign hp (by decide : 0<1) (by omega) hh with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (by omega))
  · have hr : ((2:ℕ)^j)^2=2^m := by rw [← pow_mul, Nat.mul_comm j 2, hj]
    have hh : Nat.ModEq (2^m+1) (d^2) ((2^j)^2) := by
      change d^2%(2^m+1)=((2^j)^2)%(2^m+1)
      rw [hr, Nat.mod_eq_of_lt (by omega : 2^m<2^m+1)]
      exact h
    exact Or.inr (Or.inr (parity_prime_square_sign hp (by positivity) hjp hh))

theorem parity_prime_sixteen_directions {d : ℕ} (hd : d≠0) (hbase : d%255=254)
    (hsq : d^2%257=1 ∨ d^2%257=256) (hdu : diffUnif 16 d≤4) :
    d%257=1 ∨ d%257=256 := by
  have ha : Nat.ModEq 255 d 254 := Eq.trans hbase (by decide : 254=254%255)
  have hroots := parity_prime_circle_roots (m := 8) (j := 4) (d := d)
    (by decide) (by decide +kernel) hsq
  rcases hroots with hp | hp | hp | hp
  · exact Or.inl hp
  · exact Or.inr hp
  · have hlow : Nat.ModEq 17 d (2^4) :=
      (ha.of_dvd (by decide : 17∣255)).trans (by decide)
    have hhi : Nat.ModEq 257 d (2^4) :=
      Eq.trans hp (by decide : 16=(2^4)%257)
    have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 17 257)).mp
      ⟨hlow,hhi⟩
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := d) (g := 4369)
      (by decide) hd 4 (by decide) hboth).trans (Nat.mul_le_mul_left _ hdu)
    exact False.elim ((by decide : ¬((4369+1)*4369 ≤ (2^16-1)*4)) hbad)
  · have hlow : Nat.ModEq 17 d (2^12) :=
      (ha.of_dvd (by decide : 17∣255)).trans (by decide)
    have hhi : Nat.ModEq 257 d (2^12) :=
      Eq.trans hp (by decide : 241=(2^12)%257)
    have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 17 257)).mp
      ⟨hlow,hhi⟩
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := d) (g := 4369)
      (by decide) hd 12 (by decide) hboth).trans (Nat.mul_le_mul_left _ hdu)
    exact False.elim ((by decide : ¬((4369+1)*4369 ≤ (2^16-1)*4)) hbad)

set_option maxRecDepth 8000 in
theorem parity_prime_thirtytwo_directions {d : ℕ} (hd : d≠0) (hbase : d%65535=65534)
    (hsq : d^2%65537=1 ∨ d^2%65537=65536) (hdu : diffUnif 32 d≤4) :
    d%65537=1 ∨ d%65537=65536 := by
  have ha : Nat.ModEq 65535 d 65534 := Eq.trans hbase (by decide : 65534=65534%65535)
  have hroots := parity_prime_circle_roots (m := 16) (j := 8) (d := d)
    (by decide) (by norm_num) hsq
  rcases hroots with hp | hp | hp | hp
  · exact Or.inl hp
  · exact Or.inr hp
  · have hlow : Nat.ModEq 257 d (2^8) :=
      (ha.of_dvd (by decide : 257∣65535)).trans (by decide)
    have hhi : Nat.ModEq 65537 d (2^8) :=
      Eq.trans hp (by decide : 256=(2^8)%65537)
    have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 257 65537)).mp
      ⟨hlow,hhi⟩
    have hbad := (frobenius_agreement_divisor_sieve (n := 32) (d := d) (g := 16843009)
      (by decide) hd 8 (by decide) hboth).trans (Nat.mul_le_mul_left _ hdu)
    exact False.elim ((by decide : ¬((16843009+1)*16843009 ≤ (2^32-1)*4)) hbad)
  · have hlow : Nat.ModEq 257 d (2^24) :=
      (ha.of_dvd (by decide : 257∣65535)).trans (by decide)
    have hhi : Nat.ModEq 65537 d (2^24) :=
      Eq.trans hp (by decide : 65281=(2^24)%65537)
    have hboth := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 257 65537)).mp
      ⟨hlow,hhi⟩
    have hbad := (frobenius_agreement_divisor_sieve (n := 32) (d := d) (g := 16843009)
      (by decide) hd 24 (by decide) hboth).trans (Nat.mul_le_mul_left _ hdu)
    exact False.elim ((by decide : ¬((16843009+1)*16843009 ≤ (2^32-1)*4)) hbad)

end

section

open OMA.S_oeis_a401119
open Classical

theorem parity_inverse_restricts {n t d : ℕ} (ht : 2≤t) (hdiv : t∣n)
    (hd : Nat.gcd d (2^n-1)=1) :
    mersenneInverse n d % (2^t-1) = mersenneInverse t (d%(2^t-1)) := by
  symm
  apply mersenne_inverse_eq_of_modEq (Nat.mod_lt _ (by have h := mersenne_one_lt ht; omega))
  exact ((Nat.mod_modEq d (2^t-1)).mul (Nat.mod_modEq (mersenneInverse n d) (2^t-1))).trans
    ((mersenne_inverse_spec hd).of_dvd (subfield_mersenne_dvd hdiv))

theorem parity_self_orbit_restricts {n t d : ℕ} (ht : 2≤t) (hn : 0<n) (hdiv : t∣n)
    (hd : Nat.gcd d (2^n-1)=1)
    (hself : orbit n d=orbit n (mersenneInverse n d)) :
    orbit t (d%(2^t-1)) = orbit t (mersenneInverse t (d%(2^t-1))) := by
  have h := congrArg (fun u : Finset ℕ => u.image (fun x => x%(2^t-1))) hself
  change (orbit n d).image (fun x => x%(2^t-1)) =
    (orbit n (mersenneInverse n d)).image (fun x => x%(2^t-1)) at h
  rw [frobenius_orbit_restrict hn (by omega : 0<t) hdiv d,
    frobenius_orbit_restrict hn (by omega : 0<t) hdiv (mersenneInverse n d),
    parity_inverse_restricts ht hdiv hd] at h
  exact h

theorem parity_fixed_orbit_from_square_sieve {m d : ℕ} (hm : 2 ≤ m)
    (had : d ∈ (Finset.Icc 1 (2^(2*m)-2)).filter
      (fun x => Nat.gcd x (2^(2*m)-1)=1 ∧ diffUnif (2*m) x=4))
    (hbase : orbit m (d%(2^m-1)) = orbit m (2^m-2))
    (hself : orbit (2*m) d = orbit (2*m) (mersenneInverse (2*m) d))
    (hsieve : ∀ e : ℕ, e≠0 → e%(2^m-1)=2^m-2 →
      (e^2%(2^m+1)=1 ∨ e^2%(2^m+1)=2^m) → diffUnif (2*m) e≤4 →
      e%(2^m+1)=1 ∨ e%(2^m+1)=2^m) :
    orbit (2*m) d = orbit (2*m) (2^(2*m)-2) := by
  obtain ⟨_,hcop,_⟩ := Finset.mem_filter.mp had
  obtain ⟨e,he,hnorm⟩ := parity_normalized_member hm hbase
  obtain ⟨hI,hc,hu⟩ := Finset.mem_filter.mp (admissible_orbit_stable (by omega) d had he)
  have hfixed := parity_self_orbit_invariant (by omega) hcop hself he
  have hsq := parity_normalized_square_slope hm hnorm hc hfixed
  have hpm := hsieve e (Nat.ne_of_gt (Finset.mem_Icc.mp hI).1) hnorm hsq hu.le
  exact (orbit_eq_of_mem (by omega) he).symm.trans
    (parity_normalized_sign_orbit hm (mersenne_orbit_member_lt (by omega) he) hnorm hpm)

theorem parity_sixteen_unique_fixed {d : ℕ}
    (hd : d ∈ (Finset.Icc 1 (2^16-2)).filter (fun j => Nat.gcd j (2^16-1)=1 ∧ diffUnif 16 j=4))
    (hs : orbit 16 d=orbit 16 (mersenneInverse 16 d)) : orbit 16 d=orbit 16 (2^16-2) := by
  apply parity_fixed_orbit_from_square_sieve (m := 8) (by decide) hd
    (unique_inverse_projection_mod_255 (by decide) (by decide) hd) hs
  intro e he hn hsq hu
  exact parity_prime_sixteen_directions he hn hsq hu

theorem parity_thirtytwo_unique_fixed {d : ℕ}
    (hd : d ∈ (Finset.Icc 1 (2^32-2)).filter (fun j => Nat.gcd j (2^32-1)=1 ∧ diffUnif 32 j=4))
    (hs : orbit 32 d=orbit 32 (mersenneInverse 32 d)) : orbit 32 d=orbit 32 (2^32-2) := by
  have hl := even_subfield_admissible_residue (t := 16) (n := 32)
    (by decide) (by decide) (by decide) (by decide) hd
  have hfix := parity_self_orbit_restricts (t := 16) (n := 32)
    (by decide) (by decide) (by decide) (Finset.mem_filter.mp hd).2.1 hs
  apply parity_fixed_orbit_from_square_sieve (m := 16) (by decide) hd
    (parity_sixteen_unique_fixed hl hfix) hs
  intro e he hn hsq hu
  exact parity_prime_thirtytwo_directions he hn hsq hu

end


open OMA.S_oeis_a401119

theorem stable_involution_pair_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x) :
    s.card = (s.filter (fun x => f x=x)).card +
      2 * ((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card := by
  classical
  let F := s.filter (fun x => f x=x)
  let T := s.filter (fun x => f x≠x)
  let P : α → Finset α := fun x => {x,f x}
  have hpartner (x : α) (hx : x∈T) : f x∈T := by
    obtain ⟨hxs,hne⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hst x hxs,by rw [hi x hxs]; exact Ne.symm hne⟩
  have hflip (x : α) (hx : x∈T) : P (f x)=P x := by
    have hh := hi x (Finset.mem_filter.mp hx).1
    dsimp [P]
    rw [hh,Finset.pair_comm]
  have hbased (x : α) (hx : x∈T) (z : α) (hz : z∈P x) : P z=P x := by
    obtain h | h := Finset.mem_insert.mp hz
    · rw [h]
    · rw [Finset.mem_singleton.mp h,hflip x hx]
  have hd : (↑(T.image P) : Set (Finset α)).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    exact hab ((hbased x hx z hz1).symm.trans (hbased y hy z hz2))
  have hU : (T.image P).biUnion id=T := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain h | h := Finset.mem_insert.mp hz
      · rw [h]; exact hx
      · rw [Finset.mem_singleton.mp h]
        exact hpartner x hx
    · intro hz
      exact Finset.mem_biUnion.mpr ⟨P z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,
        Finset.mem_insert_self _ _⟩
  have ht : T.card = 2*(T.image P).card := by
    calc
      T.card = ((T.image P).biUnion id).card := congrArg Finset.card hU.symm
      _ = ∑ p∈T.image P, p.card := Finset.card_biUnion hd
      _ = ∑ _p∈T.image P, 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.card_pair (Ne.symm (Finset.mem_filter.mp hx).2)
      _ = 2*(T.image P).card := by simp [Nat.mul_comm]
  have hsum : F.card+T.card=s.card := Finset.card_filter_add_card_filter_not _
  change s.card=F.card+2*(T.image P).card
  omega

theorem odd_card_of_only_fixed_point {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x) (u : α)
    (hu : u∈s) (hfix : f u=u) (honly : ∀ v∈s, f v=v → v=u) : Odd s.card := by
  classical
  have hF : s.filter (fun x => f x=x) = {u} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hfx⟩
      exact honly x hx hfx
    · rintro rfl
      exact ⟨hu,hfix⟩
  have h := stable_involution_pair_card s f hst hi
  rw [hF,Finset.card_singleton] at h
  exact ⟨((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card,by omega⟩

noncomputable def admissiblePowerOrbits (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n)

noncomputable def reciprocalPowerOrbit (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (mersenneInverse n)

theorem reciprocal_power_orbit_stable {n : ℕ} (hn : 2≤n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n S∈admissiblePowerOrbits n := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  have hlt : d<2^n-1 := by omega
  have hip := mersenne_inverse_pos hn hc
  have hit := mersenne_inverse_lt hn d
  have hiu := mersenne_inverse_coprime hc
  have hiE := mersenne_inverse_spec hc
  change (d*mersenneInverse n d)%(2^n-1)=1%(2^n-1) at hiE
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hiE
  have hinv := diffUnif_eq_of_mod_inverse n d (mersenneInverse n d) (by omega) (by omega)
    (by omega) hiE
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn hlt hc]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hip,by omega⟩,hiu,hinv.symm.trans hf⟩,rfl⟩

theorem reciprocal_power_orbit_involution {n : ℕ} (hn : 2≤n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n (reciprocalPowerOrbit n S)=S := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,_⟩ := Finset.mem_filter.mp hd
  have hb := Finset.mem_Icc.mp hr
  have ht : d<2^n-1 := by omega
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn ht hc,
    mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hc),
    mersenne_inverse_involution ht hc]

theorem odd_a_of_only_inverse_fixed {n : ℕ} (hn : 2≤n) (he : Even n)
    (honly : ∀ S∈admissiblePowerOrbits n, reciprocalPowerOrbit n S=S →
      S=orbit n (2^n-2)) : Odd (a n) := by
  apply odd_card_of_only_fixed_point (admissiblePowerOrbits n) (reciprocalPowerOrbit n)
    (reciprocal_power_orbit_stable hn) (reciprocal_power_orbit_involution hn)
    (orbit n (2^n-2)) (inverse_orbit_mem hn he) _ honly
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn (by have h := mersenne_one_lt hn; omega)
    (inverse_exponent_gcd hn),mersenne_inverse_of_inverse_exponent hn]


theorem odd_a_of_elementwise_fixed_classification {n : ℕ} (hn : 2≤n) (he : Even n)
    (hclass : ∀ d∈(Finset.Icc 1 (2^n-2)).filter
      (fun x => Nat.gcd x (2^n-1)=1 ∧ diffUnif n x=4),
      orbit n d=orbit n (mersenneInverse n d) → orbit n d=orbit n (2^n-2)) :
    Odd (a n) := by
  apply odd_a_of_only_inverse_fixed hn he
  intro S hS hs
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  have ⟨hr,hc,_⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  unfold reciprocalPowerOrbit at hs
  rw [mersenne_inverse_image_orbit hn (by omega) hc] at hs
  exact hclass d hd hs.symm

theorem degree_sixteen_orbit_count_odd : Odd (a 16) :=
  odd_a_of_elementwise_fixed_classification (by decide) (by decide)
    (fun _ hd hs => parity_sixteen_unique_fixed hd hs)

theorem degree_thirtytwo_orbit_count_odd : Odd (a 32) :=
  odd_a_of_elementwise_fixed_classification (by decide) (by decide)
    (fun _ hd hs => parity_thirtytwo_unique_fixed hd hs)

end MathFleet.W23.A401119
