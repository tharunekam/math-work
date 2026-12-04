import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.EighteenChartInputs
import FleetResearch.W23.A401119.EighteenChartTable
import FleetResearch.W23.A401119.EighteenChartField
import Mathlib

namespace MathFleet.W23.A401119

section

open Polynomial

theorem packed_value_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (z : R) (w a : ℕ) : f (packedValue z w a) = packedValue (f z) w a := by
  induction w generalizing a with
  | zero => exact map_zero f
  | succ w ih =>
    change f ((if a.testBit 0 then 1 else 0)+z*packedValue z w (a/2)) =
      (if a.testBit 0 then 1 else 0) + f z * packedValue (f z) w (a/2)
    rw [map_add, map_mul, ih]
    cases a.testBit 0 <;> simp

theorem packed_model_polynomial_divides {K : Type*} [Field K] [CharP K 2] {w red : ℕ}
    (hw : 2≤ w) (hc : packedPow w red 2 (w+1) (2^w)=2) :
    packedModelPolynomial K w red ∣ (X^(2^w)-X : K[X]) := by
  let f := packedModelPolynomial K w red
  let z := AdjoinRoot.root f
  have h2 : (1 : AdjoinRoot f) + 1 = 0 := by
    simpa only [map_add, map_one, map_zero] using
      congrArg (AdjoinRoot.of f) (CharTwo.add_self_eq_zero (1 : K))
  have hz : z^w=packedValue z w red := by
    apply sub_eq_zero.mp
    have hm := AdjoinRoot.mk_self (f:=f)
    change AdjoinRoot.mk f (X^w-packedValue X w red)=0 at hm
    simpa only [map_sub, map_pow, packed_value_map, AdjoinRoot.mk_X] using hm
  have hd : 2^w < 2^(w+1) := by rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have hp := packed_pow_sound z h2 (by omega : 0< w) red 2 (w+1) (2^w) hz hd
  rw [hc, packed_value_variable z hw] at hp
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr hp.symm

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2)
    (hdeg : (packedModelPolynomial (GaloisField 2 n) n red).natDegree≠0) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  let K := GaloisField 2 n
  have hs : (X^(2^n : ℕ)-X : K[X]).Splits := by
    rw [← GaloisField.card 2 n (by omega)]
    exact Polynomial.splits_X_pow_nat_card_sub_X
  have hp : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hnz : (X^(2^n : ℕ)-X : K[X])≠0 := by
    intro h
    have hh := congrArg Polynomial.natDegree (sub_eq_zero.mp h)
    simp only [natDegree_X_pow, natDegree_X] at hh
    omega
  have hf := hs.of_dvd hnz (packed_model_polynomial_divides hn hc)
  obtain ⟨z,hz⟩ := hf.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne hdeg)
  refine ⟨z,sub_eq_zero.mp ?_⟩
  have he := packed_value_map (evalRingHom z) X n red
  change eval z (packedValue X n red) = packedValue (eval z X) n red at he
  rw [eval_X] at he
  simpa only [packedModelPolynomial, eval_sub, eval_pow, eval_X, he] using hz

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0< w) :
    (packedValue (X : K[X]) w a).natDegree< w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree< k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0< w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

theorem packed_model_exists_root_of_frob {n red : ℕ} (hn : 2≤ n)
    (hc : packedPow n red 2 (n+1) (2^n)=2) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  exact packed_model_exists_root hn hc (by
    rw [packed_model_natDegree (by omega : 0< n)]
    omega)

theorem packed_model_order_of_certificates {K : Type*} [Field K] [CharP K 2] {n red : ℕ}
    (hn : 2≤ n) (z : K) (hz : z^n=packedValue z n red)
    (hfull : packedPow n red 2 n (2^n-1)=1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 → ∃ t : ℕ,
      packedMul n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t=1) :
    orderOf z=2^n-1 := by
  have h2 := CharTwo.add_self_eq_zero (1:K)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hs (d : ℕ) (hd : d<2^n) : packedValue z n (packedPow n red 2 n d) = z^d := by
    simpa only [packed_value_variable z hn] using
      packed_pow_sound z h2 (by omega : 0< n) red 2 n d hz hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [← hs (2^n-1) (by omega), hfull, packed_value_one z (by omega)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := hprime p hp hd
    have hh := packed_mul_sound z h2 n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t hz
    have hlt : (2^n-1)/p < 2^n := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [ht, packed_value_one z (by omega), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by omega), he, h2, zero_mul] at hh
    exact one_ne_zero hh

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem eighteen_model_6 : ∃ z : GaloisField 2 6, z^6=packedValue z 6 3 ∧
    Function.Bijective (fun a:Fin (2^6)=>packedValue z 6 a.val) := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=6) (red:=3) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 6) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^6-1:ℕ)≠0)
    have he : (2^6-1:ℕ).primeFactors={3,7} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨59,by decide +kernel⟩
    · exact ⟨15,by decide +kernel⟩)
  exact ⟨z,hz,packed_model_bijective (by decide) z hz ho⟩

theorem packed_difference_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) {w : ℕ} (hw : 0 < w) (red k d x : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedDifference w red k d x) =
      (packedValue z w x + 1)^d + (packedValue z w x)^d := by
  have h2 := CharTwo.add_self_eq_zero (1 : K)
  rw [packedDifference, packed_value_xor z h2,
    packed_pow_sound z h2 hw red (x ^^^ 1) k d hz hd,
    packed_pow_sound z h2 hw red x k d hz hd, packed_value_xor z h2,
    packed_value_one z hw]

theorem packed_collision_six {n w red k d b : ℕ} (z : GaloisField 2 n)
    (hw : 0< w) (hz : z^w = packedValue z w red)
    (hi : Function.Injective (fun x : Fin (2^w) => packedValue z w x.val))
    (xs : List ℕ) (h : packedCollisionCheck w red k d b xs = true) :
    6 ≤ diffUnif n d := by
  classical
  simp only [packedCollisionCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨hd,hcard,hxs⟩ := h
  let W := (packedPairInputs xs).toFinset
  let f := packedValue z w
  have hrow {u : ℕ} (hu : u ∈ xs) :
      u < 2^w ∧ (u ^^^ 1) < 2^w ∧ (f u + 1)^d + (f u)^d = f b := by
    obtain ⟨ha,ht,hv⟩ := hxs u hu
    refine ⟨ha,ht,?_⟩
    exact (packed_difference_sound z hw red k d u hz hd).symm.trans (congrArg f hv)
  have hfull {x : ℕ} (hx : x ∈ W) : x < 2^w ∧ (f x+1)^d+(f x)^d=f b := by
    change x ∈ (packedPairInputs xs).toFinset at hx
    have hx' := List.mem_toFinset.mp hx
    obtain ⟨u,hu,hpair⟩ := List.mem_flatMap.mp hx'
    obtain ⟨hr,ht,hout⟩ := hrow hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
    rcases hpair with rfl|rfl
    · exact ⟨hr,hout⟩
    · refine ⟨ht,?_⟩
      have hp : f (u ^^^ 1)=f u+1 := by
        rw [show f (u ^^^ 1)=f u+f 1 from packed_value_xor z (CharTwo.add_self_eq_zero _) w u 1,
          show f 1=1 from packed_value_one z hw]
      rw [hp, CharTwo.add_cancel_right, add_comm]
      exact hout
  have hinj : Set.InjOn f (W : Set ℕ) := by
    intro x hx y hy he
    let xx : Fin (2^w) := ⟨x,(hfull hx).1⟩
    let yy : Fin (2^w) := ⟨y,(hfull hy).1⟩
    exact congrArg Fin.val (hi (show packedValue z w xx.val=packedValue z w yy.val from he))
  have hsz : (W.image f).card=6 := (Finset.card_image_of_injOn hinj).trans hcard
  have hsub : (↑(W.image f) : Set (GaloisField 2 n)) ⊆ differenceFiber d 1 (f b) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (hfull hx).2
  have hlow := Set.ncard_le_ncard hsub
  rw [Set.ncard_coe_finset, hsz] at hlow
  exact hlow.trans (ncard_differenceFiber_le_diffUnif n d 1 (f b) one_ne_zero)

theorem eighteen_6_collision_bound {r:ℕ} (hr:r∈eighteenSixBad) : 4 < diffUnif 6 r := by
  obtain ⟨z,hz,hbij⟩:=eighteen_model_6
  obtain ⟨p,hp,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hr)
  have h:=packed_collision_six z (by decide : 0 < 6) hz hbij.1 p.2.2
    (List.all_eq_true.mp eighteen_6_collision_checks p hp)
  rw [←he]
  exact lt_of_lt_of_le (by decide : 4 < 6) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem eighteen_6_residue_chart : ∀ u:Fin 63, Nat.gcd u.val 63=1 →
    eighteenSixGoodBit u.val=true ∨ u.val∈eighteenSixBad.biUnion (orbit 6) := by decide +kernel

end

section

open OMA.S_oeis_a401119
open Classical

theorem subfield_mersenne_dvd {t n : ℕ} (h : t ∣ n) : 2^t-1 ∣ 2^n-1 := by
  apply Nat.gcd_eq_left_iff_dvd.mp
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.gcd_eq_left_iff_dvd.mpr h]

theorem subfield_unit_residue {t n d : ℕ} (ht : 2 ≤ t) (hdiv : t ∣ n)
    (hc : Nat.gcd d (2^n-1)=1) :
    d%(2^t-1) ∈ Finset.Icc 1 (2^t-2) ∧ Nat.gcd (d%(2^t-1)) (2^t-1)=1 := by
  have hu : Nat.gcd d (2^t-1) = 1 := by
    apply Nat.gcd_eq_one_iff.mpr
    intro a ha hb
    exact Nat.gcd_eq_one_iff.mp hc a ha (hb.trans (subfield_mersenne_dvd hdiv))
  have hr : Nat.gcd (d%(2^t-1)) (2^t-1)=1 := (Nat.mod_modEq d (2^t-1)).gcd_eq.trans hu
  have hq : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have hp : d%(2^t-1) ≠ 0 := by
    intro h
    rw [h, Nat.gcd_zero_left] at hr
    omega
  have hlt := Nat.mod_lt d (by omega : 0 < 2^t-1)
  exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,hr⟩

end

section

open OMA.S_oeis_a401119

theorem eighteen_6_universal_restriction {n d:ℕ} (hn:n≠0) (hD:6∣n)
    (hd:d≠0) (hc:Nat.gcd d (2^n-1)=1) (hδ:diffUnif n d≤4) : eighteenSixGoodBit (d%63)=true := by
  let u:=d%63
  obtain ⟨hr,hu⟩:=subfield_unit_residue (by decide : 2 ≤ 6) hD hc
  change Nat.gcd u 63=1 at hu
  have hpos : d%63≠0:=Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  have hx:=eighteen_6_residue_chart ⟨u,Nat.mod_lt _ (by decide)⟩ hu
  rcases hx with hy|hy
  · exact hy
  · obtain ⟨r,hb,hrot⟩:=Finset.mem_biUnion.mp hy
    obtain ⟨hrp,hrc⟩:=eighteen_6_bad_coprime r hb
    have hh:=diffUnif_eq_of_mem_orbit (by decide : 2 ≤ 6) hrc hrp hrot
    have he:=eighteen_6_collision_bound hb
    have hle:=diffUnif_subfield_mod_le (by decide : 6≠0) hn hD d hd hpos
    change diffUnif 6 u ≤ diffUnif n d at hle
    change diffUnif 6 u = diffUnif 6 r at hh
    omega

def eighteenNineRows : List (ℕ × ℕ × List ℕ) :=
  [(1,1,[0,2,4]),(9,339,[76,80,256]),(11,28,[126,128,226]),(15,14,[30,64,94]),(23,1,[0,28,332]),(25,28,[56,202,238]),(29,1,[0,28,332]),(37,1,[0,28,42]),(39,1,[0,28,332]),(41,15,[16,30,160]),(43,28,[8,112,308]),(51,467,[30,160,194]),(53,28,[186,230,268]),(55,1,[0,42,60]),(57,288,[62,70,136]),(61,147,[48,84,166]),(75,1,[0,42,60]),(79,1,[0,28,332]),(83,473,[66,126,136]),(85,359,[8,106,150]),(93,1,[0,28,332]),(95,1,[0,28,332]),(107,1,[0,28,332]),(109,1,[0,28,332]),(111,351,[30,34,160]),(117,17,[12,132,220]),(123,28,[160,212,292]),(127,185,[56,70,126]),(183,1,[0,28,42]),(187,101,[22,32,80]),(191,132,[66,126,136]),(223,1,[0,42,60]),(239,28,[52,90,114])]

def eighteenNineBad : Finset ℕ := (eighteenNineRows.map Prod.fst).toFinset

theorem eighteen_9_bad_coprime : ∀ r∈eighteenNineBad, 0 < r ∧ Nat.gcd r 511=1 := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem eighteen_9_collision_checks : eighteenNineRows.all (fun p =>
    packedCollisionCheck 9 17 9 p.1 p.2.1 p.2.2)=true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem eighteen_model_9 : ∃ z : GaloisField 2 9, z^9=packedValue z 9 17 ∧
    Function.Bijective (fun a:Fin (2^9)=>packedValue z 9 a.val) := by
  obtain ⟨z,hz⟩:=packed_model_exists_root_of_frob (n:=9) (red:=17) (by decide) (by decide +kernel)
  have ho:=packed_model_order_of_certificates (by decide : 2 ≤ 9) z hz (by decide +kernel) (by
    intro p hp hd
    have hm:=hp.mem_primeFactors hd (by decide : (2^9-1:ℕ)≠0)
    have he : (2^9-1:ℕ).primeFactors={7,73} := by decide +kernel
    rw [he] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨28,by decide +kernel⟩
    · exact ⟨488,by decide +kernel⟩)
  exact ⟨z,hz,packed_model_bijective (by decide) z hz ho⟩

theorem eighteen_9_collision_bound {r:ℕ} (hr:r∈eighteenNineBad) : 4 < diffUnif 9 r := by
  obtain ⟨z,hz,hbij⟩:=eighteen_model_9
  obtain ⟨p,hp,he⟩:=List.mem_map.mp (List.mem_toFinset.mp hr)
  have h:=packed_collision_six z (by decide : 0 < 9) hz hbij.1 p.2.2
    (List.all_eq_true.mp eighteen_9_collision_checks p hp)
  rw [←he]
  exact lt_of_lt_of_le (by decide : 4 < 6) h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5500000 in
theorem eighteen_9_residue_chart : ∀ u:Fin 511, Nat.gcd u.val 511=1 →
    eighteenNineGoodBit u.val=true ∨ u.val∈eighteenNineBad.biUnion (orbit 9) := by decide +kernel

theorem eighteen_9_universal_restriction {n d:ℕ} (hn:n≠0) (hD:9∣n)
    (hd:d≠0) (hc:Nat.gcd d (2^n-1)=1) (hδ:diffUnif n d≤4) : eighteenNineGoodBit (d%511)=true := by
  let u:=d%511
  obtain ⟨hr,hu⟩:=subfield_unit_residue (by decide : 2 ≤ 9) hD hc
  change Nat.gcd u 511=1 at hu
  have hpos : d%511≠0:=Nat.ne_of_gt (Finset.mem_Icc.mp hr).1
  have hx:=eighteen_9_residue_chart ⟨u,Nat.mod_lt _ (by decide)⟩ hu
  rcases hx with hy|hy
  · exact hy
  · obtain ⟨r,hb,hrot⟩:=Finset.mem_biUnion.mp hy
    obtain ⟨hrp,hrc⟩:=eighteen_9_bad_coprime r hb
    have hh:=diffUnif_eq_of_mem_orbit (by decide : 2 ≤ 9) hrc hrp hrot
    have he:=eighteen_9_collision_bound hb
    have hle:=diffUnif_subfield_mod_le (by decide : 9≠0) hn hD d hd hpos
    change diffUnif 9 u ≤ diffUnif n d at hle
    change diffUnif 9 u = diffUnif 9 r at hh
    omega

theorem eighteen_six_nine_projection {n d:ℕ} (hn:n≠0) (hD:18∣n) (hd:d≠0)
    (hc:Nat.gcd d (2^n-1)=1) (hδ:diffUnif n d≤4) :
    eighteenSixGoodBit (d%63)=true ∧ eighteenNineGoodBit (d%511)=true :=
  ⟨eighteen_6_universal_restriction hn (dvd_trans (by decide : 6∣18) hD) hd hc hδ,
    eighteen_9_universal_restriction hn (dvd_trans (by decide : 9∣18) hD) hd hc hδ⟩

theorem eighteen_survivor_count : eighteenSurvivingOrbits.card=13 := by decide +kernel

theorem eighteen_upper_from_certificates
    (H:∀ i<1209,6 ≤ diffUnif 18 (eighteenReferenceExponent i)) : a 18 ≤ 13 := by
  classical
  let S:=(Finset.Icc 1 (2^18-2)).filter (fun u => Nat.gcd u (2^18-1)=1 ∧ diffUnif 18 u=4)
  have ht:S.image (orbit 18) ⊆ eighteenSurvivingOrbits := by
    intro C hC
    obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hC
    obtain ⟨hr,hc,hfour⟩:=Finset.mem_filter.mp hd
    obtain ⟨h6,h9⟩:=eighteen_six_nine_projection (by decide : 18≠0) (dvd_refl 18)
      (Nat.ne_of_gt (Finset.mem_Icc.mp hr).1) hc hfour.le
    exact eighteen_pointwise_from_certificates hd h6 h9 H
  change (S.image (orbit 18)).card≤13
  exact (Finset.card_le_card ht).trans_eq eighteen_survivor_count

end

end MathFleet.W23.A401119
