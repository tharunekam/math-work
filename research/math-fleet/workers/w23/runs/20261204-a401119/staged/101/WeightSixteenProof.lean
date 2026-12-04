import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.WeightSixteenField
import FleetResearch.W23.A401119.WeightSixteenOrbit
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem packed16_order_checks :
    packedPow 16 45 2 16 65535 = 1 ∧
    packed16OrderChecks.all (fun pt =>
      packedMul 16 45 ((packedPow 16 45 2 16 (65535/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed16_prime_index {p : ℕ} (hp : p.Prime) (hd : p∣65535) :
    ∃ t : ℕ, (p,t) ∈ packed16OrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (65535:ℕ)≠0)
  have hset : (65535:ℕ).primeFactors = {3,5,17,257} := by decide +kernel
  rw [hset] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl
  · exact ⟨44234, by decide⟩
  · exact ⟨15375, by decide⟩
  · exact ⟨32631, by decide⟩
  · exact ⟨43632, by decide⟩

end

section

variable {R : Type*} [CommRing R]

def packedValue (z : R) : ℕ → ℕ → R
  | 0, _ => 0
  | w+1, a => (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)

theorem packed_value_high (z : R) (w a : ℕ) :
    packedValue z (w+1) a = packedValue z w a + (if a.testBit w then z^w else 0) := by
  induction w generalizing a with
  | zero => simp [packedValue]
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z (w+1) (a/2) =
      ((if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2)) +
        (if a.testBit (w+1) then z^(w+1) else 0)
    rw [ih, Nat.testBit_add_one, pow_succ]
    cases (a/2).testBit w <;> simp
    ring

theorem packed_value_congr (z : R) (w a b : ℕ)
    (h : ∀ i < w, a.testBit i = b.testBit i) : packedValue z w a = packedValue z w b := by
  induction w generalizing a b with
  | zero => rfl
  | succ w ih =>
    change (if a.testBit 0 then 1 else 0) + z * packedValue z w (a/2) =
      (if b.testBit 0 then 1 else 0) + z * packedValue z w (b/2)
    rw [h 0 (Nat.zero_lt_succ w), ih (a/2) (b/2) (fun i hi => by
      rw [Nat.testBit_div_two, Nat.testBit_div_two]
      exact h (i+1) (by omega))]

theorem packed_value_mod (z : R) (w a : ℕ) :
    packedValue z w (a % 2 ^ w) = packedValue z w a := by
  apply packed_value_congr
  intro i hi
  simp only [Nat.testBit_mod_two_pow, hi, decide_true, Bool.true_and]

theorem packed_value_xor (z : R) (h2 : (1:R)+1=0) (w a b : ℕ) :
    packedValue z w (a ^^^ b) = packedValue z w a + packedValue z w b := by
  induction w generalizing a b with
  | zero => simp [packedValue]
  | succ w ih =>
    have hbit (x y : Bool) : (if x ^^ y then (1:R) else 0) =
        (if x then 1 else 0) + (if y then 1 else 0) := by
      cases x <;> cases y <;> simp_all
    simp only [packedValue, Nat.testBit_xor, Nat.xor_div_two, ih, hbit, mul_add]
    ring

theorem packed_value_zero (z : R) (w : ℕ) : packedValue z w 0 = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [packedValue, ih]

theorem packed_value_X (z : R) (h2 : (1:R)+1=0) (w red a : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedX w red a) = z * packedValue z w a := by
  have hs : packedValue z (w+1) (a*2) = z * packedValue z w a := by
    simp [packedValue, Nat.testBit_zero]
  rw [packedX, packed_value_mod, packed_value_xor z h2, ← hs, packed_value_high]
  cases (a*2).testBit w <;> simp [hz, packed_value_zero]

theorem packed_mul_aux_sound (z : R) (h2 : (1:R)+1=0) (w red a k b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMulAux w red a k b) = packedValue z w a * packedValue z k b := by
  induction k generalizing b with
  | zero => simp [packedMulAux, packedValue, packed_value_zero]
  | succ k ih =>
    rw [packedMulAux, packed_value_xor z h2, packed_value_X z h2 w red _ hz, ih]
    change packedValue z w (if b.testBit 0 then a else 0) +
      z * (packedValue z w a * packedValue z k (b/2)) =
      packedValue z w a * ((if b.testBit 0 then 1 else 0) + z * packedValue z k (b/2))
    cases b.testBit 0 <;> simp [packed_value_zero] <;> ring

theorem packed_mul_sound (z : R) (h2 : (1:R)+1=0) (w red a b : ℕ)
    (hz : z^w = packedValue z w red) :
    packedValue z w (packedMul w red a b) = packedValue z w a * packedValue z w b := by
  rw [packedMul, packed_value_mod, packed_mul_aux_sound z h2 w red a w b hz]

theorem packed_value_one (z : R) {w : ℕ} (hw : 0 < w) : packedValue z w 1 = 1 := by
  cases w with
  | zero => omega
  | succ w => simp [packedValue, packed_value_zero]

theorem packed_pow_sound (z : R) (h2 : (1:R)+1=0) {w : ℕ} (hw : 0 < w) (red a k d : ℕ)
    (hz : z^w = packedValue z w red) (hd : d < 2^k) :
    packedValue z w (packedPow w red a k d) = packedValue z w a ^ d := by
  induction k generalizing d with
  | zero =>
    have hd0 : d=0 := by simpa using hd
    simp [packedPow, hd0, packed_value_one z hw]
  | succ k ih =>
    have hdiv : d/2 < 2^k := by
      rw [pow_succ] at hd
      omega
    have he := ih (d/2) hdiv
    have hpow : (packedValue z w a ^ (d/2)) * (packedValue z w a ^ (d/2)) =
        packedValue z w a ^ (d/2+d/2) := (pow_add _ _ _).symm
    by_cases h : d%2=1
    · simp only [packedPow, h, if_true, packed_mul_sound z h2 w red _ _ hz, he, hpow,
        ← pow_succ]
      congr 1
      omega
    · have hh : d/2+d/2=d := by omega
      simp only [packedPow, h, if_false, packed_mul_sound z h2 w red _ _ hz, he, hpow, hh]

end

section

open Polynomial

theorem packed_value_variable {R : Type*} [CommRing R] (z : R) {w : ℕ}
    (hw : 2≤ w) : packedValue z w 2=z := by
  obtain ⟨k,hk⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  rw [hk]
  change 0 + z * (1 + z * packedValue z k 0) = z
  rw [packed_value_zero]
  ring

theorem packed_model_bijective {n red : ℕ} (hn : 2≤ n) (z : GaloisField 2 n)
    (hz : z^n=packedValue z n red) (ho : orderOf z=2^n-1) :
    Function.Bijective (fun a : Fin (2^n) => packedValue z n a.val) := by
  classical
  let K := GaloisField 2 n
  let _ : Fintype K := Fintype.ofFinite K
  have hc : Nat.card K=2^n := GaloisField.card 2 n (by omega)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hne : z≠0 := by
    intro h
    have hh := pow_orderOf_eq_one z
    rw [ho,h,zero_pow (by omega : 2^n-1≠0)] at hh
    exact zero_ne_one hh
  let u : Kˣ := Units.mk0 z hne
  have hu : orderOf u=2^n-1 := (orderOf_units (y:=u)).symm.trans ho
  let g : Fin (2^n-1) → Kˣ := fun i=>u^i.val
  have hg : Function.Injective g := by
    intro i j hij
    have hh := pow_eq_pow_iff_modEq.mp (show u^i.val=u^j.val from hij)
    rw [hu] at hh
    exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
  have hcard : Fintype.card (Fin (2^n-1))=Fintype.card Kˣ := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_units, hc]
  have hsur := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hcard⟩).2
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro x
    by_cases hx : x=0
    · let a : Fin (2^n) := ⟨0,by omega⟩
      exact ⟨a,(packed_value_zero z n).trans hx.symm⟩
    · obtain ⟨i, hi⟩ := hsur (Units.mk0 x hx)
      have hpow : z^i.val=x := congrArg Units.val hi
      let word := packedPow n red 2 n i.val
      refine ⟨⟨word % 2^n, Nat.mod_lt _ (by omega)⟩, ?_⟩
      change packedValue z n (word % 2^n)=x
      rw [packed_value_mod]
      have hh := packed_pow_sound z (CharTwo.add_self_eq_zero (1:K)) (by omega : 0< n)
        red 2 n i.val hz (i.isLt.trans (by omega : 2^n-1 < 2^n))
      exact hh.trans (by rw [packed_value_variable z hn, hpow])
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

noncomputable def packedModelPolynomial (K : Type*) [CommRing K] (w red : ℕ) : K[X] :=
  X^w - packedValue X w red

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

theorem packed16_model :
    ∃ z : GaloisField 2 16, z^16=packedValue z 16 45 ∧
      Function.Bijective (fun a : Fin (2^16) => packedValue z 16 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n := 16) (red := 45)
    (by decide) packed16_frobenius_check
  have ho := packed_model_order_of_certificates (by decide : 2≤16) z hz packed16_order_checks.1
    (fun p hp hd => by
      obtain ⟨t,ht⟩ := packed16_prime_index hp hd
      exact ⟨t,beq_iff_eq.mp (List.all_eq_true.mp packed16_order_checks.2 (p,t) ht)⟩)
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

theorem packed16_collision_six {d b : ℕ} {xs : List ℕ}
    (h : packedCollisionCheck 16 45 16 d b xs=true) : 6≤ diffUnif 16 d := by
  obtain ⟨z,hz,hi⟩ := packed16_model
  exact packed_collision_six z (by decide) hz hi.1 xs h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_0 : ∀ j : Fin 10, packed16RowCheck 0 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_1 : ∀ j : Fin 10, packed16RowCheck 1 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_2 : ∀ j : Fin 10, packed16RowCheck 2 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_3 : ∀ j : Fin 10, packed16RowCheck 3 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_4 : ∀ j : Fin 10, packed16RowCheck 4 j = true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem packed16_witness_block_5 : ∀ j : Fin 10, packed16RowCheck 5 j = true := by
  decide +kernel

theorem packed16_sixty_exclusions (i : Fin 6) (j : Fin 10) :
    6≤ diffUnif 16 (packed16WitnessRows i j).1 := by
  apply packed16_collision_six (b := (packed16WitnessRows i j).2.1)
    (xs := (packed16WitnessRows i j).2.2)
  change packed16RowCheck i j = true
  fin_cases i
  · exact packed16_witness_block_0 j
  · exact packed16_witness_block_1 j
  · exact packed16_witness_block_2 j
  · exact packed16_witness_block_3 j
  · exact packed16_witness_block_4 j
  · exact packed16_witness_block_5 j

end

section

open OMA.S_oeis_a401119
open Classical

def sixteenBadRep (i : Fin 64) : ℕ :=
  ![253, 763, 1783, 3823, 127, 191, 223, 239, 247, 251,
    509, 637, 701, 733, 749, 757, 761, 1019, 1147, 1211,
    1243, 1259, 1267, 1271, 1273, 1721, 1753, 1769, 1781, 2039,
    2167, 2231, 2279, 2287, 2291, 2293, 2549, 2741, 2789, 2801,
    2803, 3059, 3283, 3761, 3793, 3817, 4079, 4717, 4781, 4829,
    4843, 5227, 5323, 5609, 5737, 5861, 6343, 6359, 6373, 6629,
    6821, 6869, 7897, 10933] i

end

section

open OMA.S_oeis_a401119
open scoped BigOperators

theorem additive_agreement_pair_bound {K : Type*} [Field K] [CharP K 2]
    [Fintype K] [DecidableEq K] (f : K → K) (L : K →+ K) (s : Finset K) (D : ℕ)
    (hag : ∀ x ∈ s, f x = L x)
    (hD : ∀ a : K, a ≠ 0 →
      (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card ≤ D) :
    s.card * (s.card - 1) ≤ (Fintype.card K - 1) * D := by
  let inc : K × K → K := fun p => p.1 + p.2
  let T : Finset K := Finset.univ.erase 0
  have hmaps : Set.MapsTo inc (s.offDiag : Set (K × K)) (T : Set K) := by
    intro p hp
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hz
    change p.1 + p.2 = 0 at hz
    exact (Finset.mem_offDiag.mp hp).2.2 (CharTwo.add_eq_zero.mp hz)
  have hcount (a : K) :
      (s.offDiag.filter (fun p => inc p = a)).card ≤
        (Finset.univ.filter (fun x : K => f (x + a) + f x = L a)).card := by
    apply Finset.card_le_card_of_injOn (fun p : K × K => p.1)
    · rintro ⟨x,y⟩ hp
      obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hy, _⟩ := Finset.mem_offDiag.mp hp
      change x + y = a at he
      subst a
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change f (x + (x + y)) + f x = L (x + y)
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, hag y hy, hag x hx, map_add]
      exact add_comm _ _
    · rintro ⟨x,y⟩ hp ⟨w,z⟩ hq hfirst
      change x = w at hfirst
      subst w
      have h1 := (Finset.mem_filter.mp hp).2
      have h2 := (Finset.mem_filter.mp hq).2
      change x + y = a at h1
      change x + z = a at h2
      exact Prod.ext rfl (add_left_cancel (h1.trans h2.symm))
  calc
    s.card * (s.card - 1) = s.offDiag.card := by
      rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
    _ = ∑ a ∈ T, (s.offDiag.filter (fun p => inc p = a)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    _ ≤ ∑ _a ∈ T, D := Finset.sum_le_sum fun a ha =>
      (hcount a).trans (hD a (Finset.mem_erase.mp ha).1)
    _ = (Fintype.card K - 1) * D := by
      simp [T]

theorem power_additive_agreement_sieve {n d : ℕ} (hn : 0 < n)
    (L : GaloisField 2 n →+ GaloisField 2 n) (s : Finset (GaloisField 2 n))
    (hag : ∀ x ∈ s, x ^ d = L x) :
    s.card * (s.card - 1) ≤ (2 ^ n - 1) * diffUnif n d := by
  classical
  let : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  have hD (a : GaloisField 2 n) (ha : a ≠ 0) :
      (Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)).card ≤
        diffUnif n d := by
    let t := Finset.univ.filter (fun x : GaloisField 2 n => (x + a)^d + x^d = L a)
    have heq : (t : Set (GaloisField 2 n)) = differenceFiber d a (L a) := by
      ext x
      simp [t, differenceFiber]
    calc
      t.card = (t : Set (GaloisField 2 n)).ncard := (Set.ncard_coe_finset t).symm
      _ = (differenceFiber d a (L a)).ncard := congrArg Set.ncard heq
      _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d a (L a) ha
  have hh := additive_agreement_pair_bound (fun x : GaloisField 2 n => x^d) L s
    (diffUnif n d) hag hD
  simpa only [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn.ne'] using hh

theorem power_agreement_finset {K : Type*} [Field K] [Finite K]
    {g d e : ℕ} (hd : d ≠ 0) (he : e ≠ 0)
    (hg : g ∣ Nat.card K - 1) (hde : Nat.ModEq g d e) :
    ∃ s : Finset K, s.card = g + 1 ∧ ∀ x ∈ s, x ^ d = x ^ e := by
  classical
  obtain ⟨v, hv⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := Kˣ)).mp inferInstance
  have hgo : g ∣ orderOf v := by rwa [hv, Nat.card_units]
  have hnz : orderOf v ≠ 0 := by rw [hv]; exact Nat.card_pos.ne'
  let H := Subgroup.zpowers (v ^ (orderOf v / g))
  have hcardH : Nat.card H = g := by
    change Nat.card (Subgroup.zpowers (v ^ (orderOf v / g))) = g
    rw [Nat.card_zpowers, orderOf_pow_orderOf_div hnz hgo]
  let : Fintype H := Fintype.ofFinite H
  let f : H → K := fun u => ((u : Kˣ) : K)
  have hf : Function.Injective f := fun u v h => Subtype.ext (Units.ext h)
  have hzero : (0 : K) ∉ Finset.univ.image f := by
    intro h
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp h
    exact (u : Kˣ).ne_zero hu
  refine ⟨insert 0 (Finset.univ.image f), ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hzero, Finset.card_image_of_injective _ hf,
      Finset.card_univ, ← Nat.card_eq_fintype_card, hcardH]
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [zero_pow hd, zero_pow he]
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      have hup : u ^ g = 1 := by rw [← hcardH]; exact pow_card_eq_one'
      have hu := pow_eq_pow_of_modEq hde hup
      have hu' := congrArg (fun y : H => ((y : Kˣ) : K)) hu
      simpa only [f, SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val] using hu'

theorem frobenius_agreement_divisor_sieve {n d g : ℕ} (hn : 0 < n) (hd : d ≠ 0)
    (i : ℕ) (hg : g ∣ 2 ^ n - 1) (hde : Nat.ModEq g d (2 ^ i)) :
    (g + 1) * g ≤ (2 ^ n - 1) * diffUnif n d := by
  have hcard : Nat.card (GaloisField 2 n) = 2 ^ n := GaloisField.card 2 n hn.ne'
  obtain ⟨s, hs, hag⟩ := power_agreement_finset (K := GaloisField 2 n) hd
    (pow_ne_zero i (by decide : (2 : ℕ) ≠ 0)) (hcard.symm ▸ hg) hde
  let L := (iterateFrobenius (GaloisField 2 n) 2 i).toAddMonoidHom
  have hl (x : GaloisField 2 n) : L x = x^(2^i) := iterateFrobenius_def ..
  have hh := power_additive_agreement_sieve hn L s (fun x hx => (hag x hx).trans (hl x).symm)
  simpa only [hs, Nat.add_sub_cancel] using hh

end

section

open OMA.S_oeis_a401119

theorem sixteen_agreement_exclusions :
    4 < diffUnif 16 253 ∧ 4 < diffUnif 16 763 ∧ 4 < diffUnif 16 1783 ∧ 4 < diffUnif 16 3823 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 253) (g := 771)
      (by decide) (by decide) 10 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((771+1)*771 ≤ (2^16-1)*4)) hbad
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 763) (g := 1285)
      (by decide) (by decide) 11 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((1285+1)*1285 ≤ (2^16-1)*4)) hbad
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 1783) (g := 771)
      (by decide) (by decide) 12 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((771+1)*771 ≤ (2^16-1)*4)) hbad
  · by_contra! h
    have hbad := (frobenius_agreement_divisor_sieve (n := 16) (d := 3823) (g := 4369)
      (by decide) (by decide) 13 (by decide) (by decide)).trans (Nat.mul_le_mul_left _ h)
    exact (by decide : ¬((4369+1)*4369 ≤ (2^16-1)*4)) hbad

def sixteenWitnessBlock (i : Fin 64) : Fin 6 := ⟨(i.val-4)/10%6,Nat.mod_lt _ (by decide)⟩

def sixteenWitnessOffset (i : Fin 64) : Fin 10 := ⟨(i.val-4)%10,Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 5000 in
theorem sixteen_core_row_lookup : ∀ i : Fin 64,
    sixteenBadRep i=253 ∨ sixteenBadRep i=763 ∨ sixteenBadRep i=1783 ∨ sixteenBadRep i=3823 ∨
    sixteenBadRep i=(packed16WitnessRows (sixteenWitnessBlock i) (sixteenWitnessOffset i)).1 := by
  decide +kernel

theorem sixteen_all_exclusions (i : Fin 64) : 4 < diffUnif 16 (sixteenBadRep i) := by
  obtain ⟨h1,h2,h3,h4⟩ := sixteen_agreement_exclusions
  rcases sixteen_core_row_lookup i with h | h | h | h | h
  · rw [h]; exact h1
  · rw [h]; exact h2
  · rw [h]; exact h3
  · rw [h]; exact h4
  · rw [h]
    exact lt_of_lt_of_le (by decide : 4<6) (packed16_sixty_exclusions _ _)

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

end

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem differenceFiber_zero_eq_empty_of_injective (d : ℕ)
    (hinj : Function.Injective (fun x : K => x ^ d)) (a : K) (ha : a ≠ 0) :
    differenceFiber d a 0 = ∅ := by
  ext x
  constructor
  · intro hx
    have heq : (x + a) ^ d = x ^ d := CharTwo.add_eq_zero.mp hx
    have hxa : x + a = x := hinj heq
    have ha0 : a = 0 := add_left_cancel (hxa.trans (add_zero x).symm)
    exact (ha ha0).elim
  · intro hx
    exact hx.elim

def inversePowerFiberEquiv (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x)
    (hrev : ∀ x : K, (x ^ e) ^ d = x) (a b : K) :
    differenceFiber d a b ≃ differenceFiber e b a where
  toFun x := by
    refine ⟨(x : K) ^ d, ?_⟩
    change ((x : K) ^ d + b) ^ e + ((x : K) ^ d) ^ e = a
    have hs : (x : K) ^ d + b = ((x : K) + a) ^ d :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp x.property).symm
    rw [hs, hinv, hinv]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  invFun y := by
    refine ⟨(y : K) ^ e, ?_⟩
    change ((y : K) ^ e + a) ^ d + ((y : K) ^ e) ^ d = b
    have hs : (y : K) ^ e + a = ((y : K) + b) ^ e :=
      (add_comm _ _).trans (CharTwo.add_eq_iff_eq_add.mp y.property).symm
    rw [hs, hrev, hrev]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  left_inv := by
    intro x
    apply Subtype.ext
    exact hinv (x : K)
  right_inv := by
    intro y
    apply Subtype.ext
    exact hrev (y : K)

omit [CharP K 2] in
theorem power_injective_of_inverse (d e : ℕ)
    (hinv : ∀ x : K, (x ^ d) ^ e = x) :
    Function.Injective (fun x : K => x ^ d) := by
  intro x y h
  have hh := congrArg (fun z : K => z ^ e) h
  simpa only [hinv] using hh

end

end MathFleet.W23.A401119
