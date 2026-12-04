import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.PackedBinary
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
    cases h : a.testBit 0 <;> simp [h]

theorem packed_value_variable {R : Type*} [CommRing R] (z : R) {w : ℕ}
    (hw : 2≤w) : packedValue z w 2=z := by
  obtain ⟨k,hk⟩ : ∃ k, w=k+2 := ⟨w-2,by omega⟩
  rw [hk]
  change 0 + z * (1 + z * packedValue z k 0) = z
  rw [packed_value_zero]
  ring

noncomputable def packedModelPolynomial (K : Type*) [CommRing K] (w red : ℕ) : K[X] :=
  X^w - packedValue X w red

theorem packed_model_polynomial_divides {K : Type*} [Field K] [CharP K 2] {w red : ℕ}
    (hw : 2≤w) (hc : packedPow w red 2 (w+1) (2^w)=2) :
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
  have hp := packed_pow_sound z h2 (by omega : 0<w) red 2 (w+1) (2^w) hz hd
  rw [hc, packed_value_variable z hw] at hp
  apply (AdjoinRoot.mk_eq_zero (f := f)).mp
  simp only [map_sub, map_pow, AdjoinRoot.mk_X]
  exact sub_eq_zero.mpr hp.symm

theorem packed_model_exists_root {n red : ℕ} (hn : 2≤n)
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

theorem packed_model_order_of_certificates {K : Type*} [Field K] [CharP K 2] {n red : ℕ}
    (hn : 2≤n) (z : K) (hz : z^n=packedValue z n red)
    (hfull : packedPow n red 2 n (2^n-1)=1)
    (hprime : ∀ p : ℕ, p.Prime → p ∣ 2^n-1 → ∃ t : ℕ,
      packedMul n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t=1) :
    orderOf z=2^n-1 := by
  have h2 := CharTwo.add_self_eq_zero (1:K)
  have hpos : 1 < 2^n := Nat.one_lt_two_pow (by omega)
  have hs (d : ℕ) (hd : d<2^n) : packedValue z n (packedPow n red 2 n d) = z^d := by
    simpa only [packed_value_variable z hn] using
      packed_pow_sound z h2 (by omega : 0<n) red 2 n d hz hd
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [← hs (2^n-1) (by omega), hfull, packed_value_one z (by omega)]
  · intro p hp hd he
    obtain ⟨t,ht⟩ := hprime p hp hd
    have hh := packed_mul_sound z h2 n red ((packedPow n red 2 n ((2^n-1)/p)) ^^^ 1) t hz
    have hlt : (2^n-1)/p < 2^n := (Nat.div_le_self _ _).trans_lt (by omega)
    rw [ht, packed_value_one z (by omega), packed_value_xor z h2,
      hs _ hlt, packed_value_one z (by omega), he, h2, zero_mul] at hh
    exact one_ne_zero hh

theorem packed_model_bijective {n red : ℕ} (hn : 2≤n) (z : GaloisField 2 n)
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
      have hh := packed_pow_sound z (CharTwo.add_self_eq_zero (1:K)) (by omega : 0<n)
        red 2 n i.val hz (i.isLt.trans (by omega : 2^n-1 < 2^n))
      exact hh.trans (by rw [packed_value_variable z hn, hpow])
  · rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]

theorem packed_value_natDegree_lt {K : Type*} [Field K] (w a : ℕ) (hw : 0<w) :
    (packedValue (X : K[X]) w a).natDegree<w := by
  induction w generalizing a with
  | zero => omega
  | succ k ih =>
    by_cases hk : k=0
    · subst k
      cases h : a.testBit 0 <;> simp [packedValue,h]
    · have hlow := ih (a/2) (by omega)
      change ((if a.testBit 0 then (1:K[X]) else 0) + X*packedValue X k (a/2)).natDegree<k+1
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · cases h : a.testBit 0 <;> simp
      · have hmul := natDegree_mul_le (p:=(X : K[X])) (q:=packedValue X k (a/2))
        rw [natDegree_X] at hmul
        omega

theorem packed_model_natDegree {K : Type*} [Field K] {w : ℕ} (hw : 0<w) (red : ℕ) :
    (packedModelPolynomial K w red).natDegree=w := by
  have he := packed_value_natDegree_lt (K:=K) w red hw
  rw [packedModelPolynomial, natDegree_sub_eq_left_of_natDegree_lt (by
    rwa [natDegree_X_pow]), natDegree_X_pow]

theorem packed_model_exists_root_of_frob {n red : ℕ} (hn : 2≤n)
    (hc : packedPow n red 2 (n+1) (2^n)=2) :
    ∃ z : GaloisField 2 n, z^n=packedValue z n red := by
  exact packed_model_exists_root hn hc (by
    rw [packed_model_natDegree (by omega : 0<n)]
    omega)

end

section

open OMA.S_oeis_a401119

theorem packed_pair_odd_value {K : Type*} [Field K] [CharP K 2]
    (z : K) {w : ℕ} (hw : 0<w) (i : ℕ) :
    packedValue z w (2*i+1)=packedValue z w (2*i)+1 := by
  have he : Even (2*i) := ⟨i, by omega⟩
  rw [← Nat.xor_one_of_even he, packed_value_xor z (CharTwo.add_self_eq_zero _),
    packed_value_one z hw]

theorem packed_pair_upper_sound {n w d : ℕ} (z : GaloisField 2 n) (hw : 0<w)
    (hbij : Function.Bijective (fun a : Fin (2^w) => packedValue z w a.val))
    (tag : Fin (2^(w-1)) → ℕ) (back : ℕ → ℕ)
    (htable : ∀ i : Fin (2^(w-1)), tag i/2 < 2^w ∧
      (packedValue z w (2*i.val)+1)^d+(packedValue z w (2*i.val))^d=packedValue z w (tag i/2) ∧
      back (tag i)=i.val) : diffUnif n d ≤ 4 := by
  classical
  let V := packedValue z w
  have hsize : (2:ℕ)^w=2*2^(w-1) := by
    calc
      _ = 2^((w-1)+1) := congrArg (fun i : ℕ => 2^i) (by omega)
      _ = _ := by rw [pow_succ, Nat.mul_comm]
  rw [diffUnif_eq_normalized]
  refine csSup_le ?_ ?_
  · exact ⟨_, (0 : GaloisField 2 n), rfl⟩
  · rintro t ⟨b,rfl⟩
    obtain ⟨B,hB⟩ := hbij.2 b
    let rep (p : Fin 2 × Fin 2) := V (2 * back (2*B.val+p.1.val) + p.2.val)
    let W := (Finset.univ : Finset (Fin 2 × Fin 2)).image rep
    have hsub : {x : GaloisField 2 n | (x+1)^d+x^d=b} ⊆ (W : Set (GaloisField 2 n)) := by
      intro x hx
      obtain ⟨a,rfl⟩ := hbij.2 x
      have halt := a.isLt
      let i : Fin (2^(w-1)) := ⟨a.val/2, by omega⟩
      have hi : i.val=a.val/2 := rfl
      obtain ⟨htag,hder,hback⟩ := htable i
      have hout : (V (2*i.val)+1)^d + (V (2*i.val))^d = b := by
        change (V a.val+1)^d+(V a.val)^d=b at hx
        rcases (show a.val=2*i.val ∨ a.val=2*i.val+1 by omega) with h | h
        · rw [h] at hx
          exact hx
        · rw [h] at hx
          change (packedValue z w (2*i.val+1)+1)^d+(packedValue z w (2*i.val+1))^d=b at hx
          rw [packed_pair_odd_value z hw, CharTwo.add_cancel_right, add_comm] at hx
          exact hx
      let aout : Fin (2^w) := ⟨tag i/2,htag⟩
      have hval : aout=B := hbij.1 (hder.symm.trans (hout.trans hB.symm))
      have hidx : tag i/2=B.val := congrArg Fin.val hval
      let s : Fin 2 := ⟨tag i%2, Nat.mod_lt _ (by decide)⟩
      let b0 : Fin 2 := ⟨a.val%2, Nat.mod_lt _ (by decide)⟩
      have hs : 2*B.val+s.val=tag i := by
        change 2*B.val+tag i%2=tag i
        omega
      apply Finset.mem_image.mpr
      refine ⟨(s,b0),Finset.mem_univ _,?_⟩
      change V (2*back (2*B.val+s.val)+a.val%2)=V a.val
      rw [hs,hback]
      exact congrArg V (by omega)
    have hc : W.card ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card := Finset.card_image_le
    exact (Set.ncard_le_ncard hsub).trans (by
      rw [Set.ncard_coe_finset]
      exact hc.trans (by decide))

theorem packed_exponent_table_sound {K : Type*} [Field K] [CharP K 2]
    (z : K) {w red N : ℕ} (hw : 0<w) (hz : z^w=packedValue z w red)
    (E : ℕ → ℕ) (h0 : E 0=1) (hstep : ∀ j, j+1<N → E (j+1)=packedX w red (E j)) :
    ∀ j<N, packedValue z w (E j)=z^j := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [h0, packed_value_one z hw, pow_zero]
  | succ j ih =>
    intro hj
    rw [hstep j hj, packed_value_X z (CharTwo.add_self_eq_zero _) w red _ hz, ih (by omega),
      pow_succ, mul_comm]

def packedLogPower (N : ℕ) (E L : ℕ → ℕ) (x d : ℕ) : ℕ :=
  if x=0 then 0 else E ((L x*d)%N)

theorem packed_log_power_sound {K : Type*} [Field K] (z : K) {w d N x : ℕ}
    (hN : 0<N) (hd : d≠0) (hzN : z^N=1) (E L : ℕ → ℕ)
    (hexp : ∀ j<N, packedValue z w (E j)=z^j)
    (hlog : ∀ a<2^w, a≠0 → L a<N ∧ E (L a)=a) (hx : x<2^w) :
    packedValue z w (packedLogPower N E L x d)=(packedValue z w x)^d := by
  by_cases h : x=0
  · subst x
    simp [packedLogPower, packed_value_zero, hd]
  · obtain ⟨hl,hv⟩ := hlog x hx h
    rw [packedLogPower, if_neg h, hexp _ (Nat.mod_lt _ hN)]
    calc
      _ = z^(L x*d) := pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hzN
      _ = (z^(L x))^d := pow_mul _ _ _
      _ = _ := congrArg (fun y : K => y^d) ((hexp _ hl).symm.trans (congrArg (packedValue z w) hv))

theorem packed_log_pair_upper {n w d N : ℕ} (z : GaloisField 2 n) (hw : 0<w)
    (hN : 0<N) (hd : d≠0) (hzN : z^N=1)
    (hbij : Function.Bijective (fun a : Fin (2^w) => packedValue z w a.val))
    (E L : ℕ → ℕ) (hexp : ∀ j<N, packedValue z w (E j)=z^j)
    (hlog : ∀ a<2^w, a≠0 → L a<N ∧ E (L a)=a)
    (tag : Fin (2^(w-1)) → ℕ) (back : ℕ → ℕ)
    (ht : ∀ i : Fin (2^(w-1)), tag i/2<2^w ∧ back (tag i)=i.val ∧
      (packedLogPower N E L (2*i.val+1) d ^^^ packedLogPower N E L (2*i.val) d)=tag i/2) :
    diffUnif n d ≤ 4 := by
  apply packed_pair_upper_sound z hw hbij tag back
  intro i
  obtain ⟨hv,hb,hdiff⟩ := ht i
  refine ⟨hv,?_,hb⟩
  have hi := i.isLt
  have hsz : 2^w=2*2^(w-1) := by
    calc
      _ = 2^((w-1)+1) := congrArg (fun j : ℕ => 2^j) (by omega)
      _ = _ := by rw [pow_succ, Nat.mul_comm]
  rw [← hdiff, packed_value_xor z (CharTwo.add_self_eq_zero _),
    packed_log_power_sound z hN hd hzN E L hexp hlog (by omega : 2*i.val+1 < 2^w),
    packed_log_power_sound z hN hd hzN E L hexp hlog (by omega : 2*i.val < 2^w),
    packed_pair_odd_value z hw]

end

section

def packedTableRead (width table i : ℕ) : ℕ := (table >>> (width*i))%2^width

def packed10Exp (j : ℕ) : ℕ := packedTableRead 10 0x20440881911222464c4989393722646cc598b39772a656ce59eb7d7fabf47ec7d8fb9e738670ce19e37c7f8bf07e47c8f99e13c2784f88f15e39c7b9f77effdbfa7f07e0fc1f83f86f09e01c0380700e01c0380781f07e1fc7f9ff7ffffbfe7f87f0fe1fe3bc6788710e21c63c4788f90f25e59cbb87746e8dd9a935a794fa8f55eb9d7bbf73ef7da7b6f25e6b8570ae15e2fc4f8df09e1bd17a2f65a4b692526a0540a81502a0560e41e87d1fa7f5feffcffdfe9fdbe97dae95daa955ab957abf53eb7d27a6f05e0bc1782f84f0de09c1b91722e6584b09612e21c518a316664ce9dd29a5b596bac75c6b8d79bf33e77ca796f65eeb9d61ac3586b8c71c638c799f37e7fcbf87f47e8fd9e93da694da8951ab1562ae51cb19632e61cd19a336624c69c538a795f2fe4fcdf89f1bf17e2fe5bca790720e41c8398610c218438971662ec1d91b2366684d09a136224468c518a39572e65ecfd8fb5f79efbcf7dee9ddba975af95faaf51eb1d63ae71cf19e33e63cd79e73ee3dd7be77eebdc7bc778ef9cf3de69cdb8971af15e2be53cb792726e05c0b81702e05e0fc0f85f19e3bd77e6fedbda7b0760ec1d83b86708610c2186344688d90921a514a296564ae91d31a634e6dcc999b21642c8598a1142284589913a3742686d45a8b59792fa4f4de89d1bb1762ee59ca194328658d91ba2740680d01a0340680d80901a1142286544a89593927a5f4fe8fd5fb9f7bff7bee7d87b0f61ee39c618c318638d71e63ec3d97b676ee9dc1b83706e0de1fc2f81f11e23c67c4f89f92f21e51ca396764ee99d21a4348698c1182304608e15c3987b1f67edfdffaff1ff1fe3fe7bce798730e61ce3dc698db0961ad15a2b6524a690520a4148298410821042086144288591923a574e69ed7dbfb3f77ea7d6fe5febbd67a8750ea1d63e47e8bd07a4748e99c1382704e09e17c3f83f17e67cefdde9bdb696dac959aa1542a8558b917a3f43e97d67aef1df1be37e6bcc79c738e79df3fe6fc9f81f03e07c0f81f82f01e11c2386744e89d92925a594ba87546a8d59b937a7f4be87d47a8f59f93fa6f49e81d03a0740e81d82905a1943a97566aed1db1b636e69cc198330660ce1dc2985b1963ad75e6bed3db7b2766e85d0ba1762a4568e51ea7d5faff4fedfc9f9be17c2f85f8af11e31c638e75cf99fb2f61ed1da3b6724e698530a614e2dc4989b01602c0580b01602e01c1182306644c89992124248498811022044088118310620e45c9993b37626c6dc5b8b797f2be47cc798f39f73a676ca596b656ea9d41a83506a0d61e43e83d17a674eeddc9b9b616c2d85b8a710620c4188318710e21e47c9f97f3fe3fd7fe7fefbde7b8770ee1de3fc6f89f01e03c0780f01e03e03c178670ee5dd9bbb67686d0da1b63246688510a21462c4588b90724648c9981302604c0981383702606c4588b19712e25e4fc8f95f39e7bdf7feefd9fa1f43e87d8e91da2945a9953ab7526a6d05a0b41682d84909a0140280500a0140280581903a174668ed5db9b7b7f6bec7dc7b8f79ff3be67c8790f21e6384708e11e27c5f8ff0fe5fd9fbbe7786f0de1be33c778a716e65cebdd69adb4969ac1582b0560ae11c318630e65cd99bb27606c0d81b03606e09c0180300600c0180300600e05c1983b17666ceddda9b5b796facf5dea9d5bb977aff5bea7d07a0f41e83d8690da0941a91522a6504a094128258590ba0744688d19b13626e49c8190320640c819821042084189112226404809012024048098010020040080100200400801 j

def packed10Log (a : ℕ) : ℕ := packedTableRead 10 0xed4f8dc21ded36fecfb2ed87b3e72cdc56787bcadca5b5a3e687df4f2cb5eddda1f3da3eb0fcb5b9882e97d48ef33922da56dcdc89719e5a762f9c383ecbbc4124cbb3e6e888ee2b376e3d1f787f6cedf36d0e4ecc2dee595cf488648ba9577d97623eac5ab97d8eddfa03f0e5eedd110725e69767d67d97cbed4cfdc06eec7226183f3a32f235c46be497081fbd1e215ff70723bbacee4e4ad1b1773598fbc32e2b0b99c5961d73d478f38e1b47a0e510db36457dc935dd8924045ab4de88848926fbbad2c5605cfa57a103440e86d7bf395ad8ce61a6d90aab7919979fa9fa97683496622fdd4964442472a8679e706f15bb22d922920867e2cc05fb571bd029370585c4aeeaff1f49beec26773f52fe90d02f7f48d81df764c1cf343be13eb6511fefef4b4fe254d5810677625d68638fd7ff12a6ee84b39543ad4c66c855965f27630d3db6d1e5652e73cac785b9f9071b60e543d43a7bb3ae391974f3c7038b57b4ac5e86bc244431192aab9d537d0b7e347252845e06b628a8bb3ec4b7f25651e1769188d7d124c492a11bf14b0eee11bac37c36bceb8efa91c5ee0f105d3d1469d97672af23b7f69469d15b0ad6342fe672569f7e6879bd2b16667278c15297da97ee9d9ff80a620a72d6ea1ef27a0af9c4d8dd98f25e6744831094a122d9b4863a86b29f8fd76f632571aeb2554b69e3d05a3a502170b9d61af8cc74c18140b5b18c70cd49e81fbcc1c2b829e354c4e9abbe64b020cc802c2fa61fd7f88ddab0793d3f9fd4c3fbe969f344103c1ea853a8eb8b194884f7a73936a21d0dacd62be29cd538d45857041e8d20289bfc13f4ef4d41399011460101f1433a9f037782789a00d6ca319205adb7831d336cd9115817eec99133fe39a69510093de1cdbbb11eb2b59bc996be57ccb4767d9c39b8ba08de465571d9dd84372e923cf487aca3ce18ecb3ecbb90f391d565d6abe5adc0f9ed43de59f196b4dbfb1a17e8a34af707f415e1c7ab38db0d63c2abdc4758773839f4324424988110dd11efa4ac5b5e7431b33862da52a5187e696d222e25423a166f56ad847fe117b1aa4984bb71efb6764b8cffcc1c92f3384a50bf74e53105890625faa512942314547c70cdb164cef84e3f5f0f27ab89731bf56b12bb109297510ad1a831a8a7faff1476905f0c38414ab82c2dab8d46e0e74868d9b22da1d02b02ec937de6b15c99516a29cdfe095b6f12b8d763a660c0a066a39ca3d68c5ad54de268820e72f7d2d3fc5ccca00c0e0753a666382c2b983f76a93c7f3faa780f7a7a72c0839caa13662a730d35be8ca2012bcd3844d000cb02099ff28a04ddd3264016263fd9a00886fb0cabc8f90b3f61b72325467036488868ecebb28f2556aab6dec791956fa168cf06577aa6bfc170c76e7a4361cdcbe45ad0b3769117a562d08a6eb5fe0c6583c76753381bcca4fd3504186a450453c2d63e0f5e9e572d56ba4a109a08a6fc28f30949b078c83467c85cf0b77cc5150a6e08bc0d69949f8e3d56b1e107ef64f8cb2ff529882afd93bfe40ee9882a822934a8b045373ff017fa034c415ff007ebfc72c9b694c35214ea3c6a97ad9485705ea7c01d64236c59cd9168b26df7d829d01a93903a8c5258b5d5c6b9420a5a3948e2c6673b7b53e073549ef51e0bd4cad44294e80d20628a2936c020205006f19b50d0e9aa193c13bf904584566c6041940851d72b8291471977a8189d77cc90a00c89d35804056d0e864bbe15e6b06050add46de49c3200b4d00439fbd9a84f5149b02803ef04e268021340100000 a

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem packed10_exponent_steps : packed10Exp 0=1 ∧ ∀ j : Fin 1022,
    packed10Exp (j.val+1)=packedX 10 9 (packed10Exp j.val) := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem packed10_log_inverse : ∀ a : Fin 1024, a.val≠0 →
    packed10Log a.val<1023 ∧ packed10Exp (packed10Log a.val)=a.val := by decide +kernel

def packed10OrderChecks : List (ℕ × ℕ) := [(3,237),(11,654),(31,855)]

set_option maxRecDepth 4000 in
theorem packed10_model_checks : packedPow 10 9 2 11 1024=2 ∧ packedPow 10 9 2 10 1023=1 ∧
    packed10OrderChecks.all (fun pt =>
      packedMul 10 9 ((packedPow 10 9 2 10 (1023/pt.1)) ^^^ 1) pt.2 == 1) = true := by
  decide +kernel

theorem packed10_prime_index {p : ℕ} (hp : p.Prime) (hd : p∣1023) :
    ∃ x : ℕ, (p,x) ∈ packed10OrderChecks := by
  have hm := hp.mem_primeFactors hd (by decide : (1023:ℕ)≠0)
  have hset : (1023:ℕ).primeFactors = {3,11,31} := by decide +kernel
  rw [hset] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl|rfl|rfl
  · exact ⟨237,by decide⟩
  · exact ⟨654,by decide⟩
  · exact ⟨855,by decide⟩

theorem packed10_model : ∃ z : GaloisField 2 10, z^1023=1 ∧
    Function.Bijective (fun a : Fin 1024 => packedValue z 10 a.val) ∧
    ∀ j<1023, packedValue z 10 (packed10Exp j)=z^j := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n := 10) (red := 9)
    (by decide) packed10_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2≤10) z hz packed10_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩ := packed10_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp packed10_model_checks.2.2 (p,x) hx)⟩)
  refine ⟨z, ?_, packed_model_bijective (by decide) z hz ho, ?_⟩
  · calc
      z^1023=z^orderOf z := congrArg (fun k : ℕ => z^k) ho.symm
      _=1 := pow_orderOf_eq_one z
  · exact packed_exponent_table_sound z (by decide : 0<10) hz packed10Exp
      packed10_exponent_steps.1 (fun j hj => packed10_exponent_steps.2 ⟨j,by omega⟩)

end

end MathFleet.W23.A401119
