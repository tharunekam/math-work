import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ThirtySixTransport
import FleetResearch.W23.A401119.ThirtySixProjection
import FleetResearch.W23.A401119.ThirtySixWord
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem packed36_prime_index {p : ℕ} (hp : p.Prime) (hd : p ∣ 2^36-1) :
    ∃ x : ℕ, (p,x) ∈ packed36OrderChecks := by
  have H {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p=q :=
    ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
  have hds : p ∣ 3*(3*(3*(5*(7*(13*(19*(37*(73*(109))))))))) := hd
  simp only [hp.dvd_mul] at hds
  rcases hds with h0|h1|h2|h3|h4|h5|h6|h7|h8|h9
  · obtain rfl := H (by decide : Nat.Prime 3) h0
    exact ⟨87308995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 3) h1
    exact ⟨87308995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 3) h2
    exact ⟨87308995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 5) h3
    exact ⟨36669479917,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 7) h4
    exact ⟨965678017,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 13) h5
    exact ⟨13232752273,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 19) h6
    exact ⟨31379085995,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 37) h7
    exact ⟨32144270256,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 73) h8
    exact ⟨54731497092,by decide⟩
  · obtain rfl := H (by decide : Nat.Prime 109) h9
    exact ⟨18815224584,by decide⟩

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

theorem packed36_model : ∃ z : GaloisField 2 36, z^36=packedValue z 36 119 ∧
    Function.Bijective (fun a : Fin (2^36) => packedValue z 36 a.val) := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n := 36) (red := 119) (by decide) packed36_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2≤36) z hz packed36_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩ := packed36_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp packed36_model_checks.2.2 (p,x) hx)⟩)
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

theorem degree36_cubic_excludes {d : ℕ} (hd : d ∈ degree36CubicExcluded) : 4 < diffUnif 36 d := by
  obtain ⟨z,hz,hbij⟩ := packed36_model
  change d ∈ (degree36CollisionRows.map Prod.fst).toFinset at hd
  obtain ⟨p,hp,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
  have h := packed_collision_six z (by decide : 0<36) hz hbij.1 p.2.2
    (List.all_eq_true.mp degree36_collision_checks p hp)
  rw [← he]
  exact lt_of_lt_of_le (by decide : 4<6) h

theorem orbit_mod_base (n d : ℕ) :
    orbit n (d % (2 ^ n - 1)) = orbit n d := by
  simp only [orbit, Nat.mul_mod, Nat.mod_mod]

theorem power_period (n : ℕ) :
    Nat.ModEq (2 ^ n - 1) (2 ^ n) 1 := by
  have hp : 0 < (2 : ℕ) ^ n := by positivity
  exact Nat.modEq_sub (by omega)

theorem power_index_remainder (n d k : ℕ) :
    (2 ^ k * d) % (2 ^ n - 1) =
      (2 ^ (k % n) * d) % (2 ^ n - 1) := by
  have hpow : Nat.ModEq (2 ^ n - 1) (2 ^ (n * (k / n))) 1 := by
    simpa only [pow_mul, one_pow] using (power_period n).pow (k / n)
  have hsplit : (2 : ℕ) ^ k = 2 ^ (k % n) * 2 ^ (n * (k / n)) := by
    rw [← pow_add, Nat.mod_add_div]
  have hbase : Nat.ModEq (2 ^ n - 1) (2 ^ k) (2 ^ (k % n)) := by
    rw [hsplit]
    simpa only [mul_one] using hpow.mul_left (2 ^ (k % n))
  exact hbase.mul_right d

theorem shift_comp (n d i j : ℕ) :
    (2 ^ i * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
      (2 ^ (i + j) * d) % (2 ^ n - 1) := by
  simp only [pow_add, Nat.mul_assoc, Nat.mul_mod, Nat.mod_mod]

theorem orbit_subset_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e ⊆ orbit n d := by
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  apply Finset.mem_image.mpr
  refine ⟨(k + j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
  exact (power_index_remainder n d (k + j)).symm.trans (shift_comp n d k j).symm

theorem orbit_eq_of_mem {n d e : ℕ} (hn : 0 < n)
    (he : e ∈ orbit n d) :
    orbit n e = orbit n d := by
  have hforward := orbit_subset_of_mem hn he
  apply Finset.Subset.antisymm hforward
  rcases Finset.mem_image.mp he with ⟨j, hj, rfl⟩
  have hjlt : j < n := Finset.mem_range.mp hj
  have hback : d % (2 ^ n - 1) ∈ orbit n ((2 ^ j * d) % (2 ^ n - 1)) := by
    apply Finset.mem_image.mpr
    refine ⟨(n - j) % n, Finset.mem_range.mpr (Nat.mod_lt _ hn), ?_⟩
    calc
      (2 ^ ((n - j) % n) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
          (2 ^ (n - j) * ((2 ^ j * d) % (2 ^ n - 1))) % (2 ^ n - 1) :=
        (power_index_remainder n ((2 ^ j * d) % (2 ^ n - 1)) (n - j)).symm
      _ = (2 ^ ((n - j) + j) * d) % (2 ^ n - 1) :=
        shift_comp n d (n - j) j
      _ = (2 ^ n * d) % (2 ^ n - 1) := by
        rw [Nat.sub_add_cancel (Nat.le_of_lt hjlt)]
      _ = d % (2 ^ n - 1) := by
        simpa only [Nat.ModEq, one_mul] using (power_period n).mul_right d
  simpa only [orbit_mod_base] using orbit_subset_of_mem hn hback

theorem admissible_cubic_at_thirtysix_aux {i j k : ℕ} (hij : i ≤ j) (hik : i ≤ k)
    (hj : j < 36) (hk : k < 36)
    (hd : 2^i+2^j+2^k ∈ (Finset.Icc 1 (2^36-2)).filter
      (fun s => Nat.gcd s (2^36-1)=1 ∧ diffUnif 36 s=4)) :
    orbit 36 (2^i+2^j+2^k)=orbit 36 262657 := by
  let w:=1+2^(j-i)+2^(k-i)
  have rep : 2^i+2^j+2^k=2^i*w := by
    dsimp [w]
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,←pow_add,←pow_add,
      show i+(j-i)=j by omega,show i+(k-i)=k by omega]
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
  obtain ⟨_,hi⟩ := Finset.mem_Icc.mp hr
  have hpos : 0 < (2:ℕ)^i := by positivity
  have hle : w ≤ 2^i+2^j+2^k := by
    rw [rep]
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right w hpos
  have hwpos : 0 < w := by dsimp [w]; omega
  have hwmem : w ∈ Finset.Icc 1 (2^36-2) := Finset.mem_Icc.mpr ⟨hwpos,hle.trans hi⟩
  have hwcop : Nat.Coprime w (2^36-1) := by
    rw [rep] at hc
    exact (Nat.coprime_mul_iff_left.mp hc).2
  have hwfour : diffUnif 36 w=4 := by rwa [rep,diffUnif_frobenius] at hf
  have hw12 := admissible_mod4095_mem_explicit (n:=36) (d:=w) (by decide) (by decide)
    (Finset.mem_filter.mpr ⟨hwmem,hwcop,hwfour⟩)
  have cover := cubic_thirtysix_index_cover ⟨j-i,by omega⟩ ⟨k-i,by omega⟩ hwmem hw12 hwcop
  obtain ⟨s,hs,hsw⟩ := Finset.mem_biUnion.mp cover
  obtain ⟨hspos,hscop⟩:=cubic_thirtysix_seeds_units s hs
  have hs4 : diffUnif 36 s=4 :=
    (diffUnif_eq_of_mem_orbit (by decide : 2 ≤ 36) hscop hspos hsw).symm.trans hwfour
  have hseed : s=262657 := by
    rcases cubic_thirtysix_seed_cases hs with e|e
    · exact e
    · have heq : degree36CubicExcluded = ([521,262153,2097161,1073741833,32833,134217793] : List ℕ).toFinset := by decide +kernel
      have hn := degree36_cubic_excludes (d:=s) (by rw [heq]; exact List.mem_toFinset.mpr e)
      omega
  have hrotation : 2^i+2^j+2^k ∈ orbit 36 w := by
    refine Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    rw [←rep,Nat.mod_eq_of_lt (by omega)]
  exact (orbit_eq_of_mem (by decide) hrotation).trans ((orbit_eq_of_mem (by decide) hsw).trans
    (congrArg (orbit 36) hseed))

theorem only_bracken_cubic_at_thirtysix {i j k : ℕ} (hi : i < 36) (hj : j < 36) (hk : k < 36)
    (hd : 2^i+2^j+2^k ∈ (Finset.Icc 1 (2^36-2)).filter
      (fun s => Nat.gcd s (2^36-1)=1 ∧ diffUnif 36 s=4)) :
    orbit 36 (2^i+2^j+2^k)=orbit 36 262657 := by
  by_cases hij : i ≤ j
  · by_cases hik : i ≤ k
    · exact admissible_cubic_at_thirtysix_aux hij hik hj hk hd
    · have e : 2^i+2^j+2^k=2^k+2^i+2^j := by ac_rfl
      rw [e] at hd ⊢
      exact admissible_cubic_at_thirtysix_aux (by omega) (by omega) hi hj hd
  · by_cases hjk : j ≤ k
    · have e : 2^i+2^j+2^k=2^j+2^i+2^k := by ac_rfl
      rw [e] at hd ⊢
      exact admissible_cubic_at_thirtysix_aux (by omega) hjk hi hk hd
    · have e : 2^i+2^j+2^k=2^k+2^i+2^j := by ac_rfl
      rw [e] at hd ⊢
      exact admissible_cubic_at_thirtysix_aux (by omega) (by omega) hi hj hd

end

end MathFleet.W23.A401119
