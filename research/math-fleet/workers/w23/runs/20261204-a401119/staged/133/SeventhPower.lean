import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SeventhConic
import FleetResearch.W23.A401119.SeventhMoment
import FleetResearch.W23.A401119.SeventhBases
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def packedPairInputs (xs : List ℕ) : List ℕ := xs.flatMap (fun x => [x, x ^^^ 1])

def packedCollisionCheck (w red k d b : ℕ) (xs : List ℕ) : Bool :=
  decide (d < 2^k) && (((packedPairInputs xs).toFinset.card == 6) &&
    xs.all (fun x => decide (x < 2^w) && (decide ((x ^^^ 1) < 2^w) &&
      (packedDifference w red k d x == b))))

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

end

section

open Polynomial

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
open Polynomial

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem seventh_six_base : 6 ≤ diffUnif 6 7 := by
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
  exact packed_collision_six (k:=6) (d:=7) (b:=0) z
    (by decide : 0 < 6) hz (packed_model_bijective (by decide) z hz ho).1
    [14,22,24] (by decide +kernel)

end

section

variable {K : Type*} [Field K] [CharP K 2]

def normEightCubic (u : K) : K := 1+u+u^3

theorem norm_eight_conic_same {u v : K} (hc : u^2+u*v+v^2=1) :
    normEightCubic u=normEightCubic v := by
  unfold normEightCubic
  linear_combination (u-v)*hc+CharTwo.add_self_eq_zero (u-v)

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem seventh_derivative_chart {K:Type*} [Field K] [CharP K 2] (x:K) :
    (x+1)^7+x^7=normEightCubic (x^2+x) := by
  unfold normEightCubic
  have hc : (2:K)=0:=by rw [←one_add_one_eq_two];exact CharTwo.add_self_eq_zero 1
  linear_combination (x^7+3*x^6+9*x^5+16*x^4+17*x^3+10*x^2+3*x)*hc

end

section

open OMA.S_oeis_a401119

theorem six_fiber_of_three_pairs {K : Type*} [Field K] [CharP K 2] [Finite K]
    (d : ℕ) (y r s t : K)
    (hr : (r + 1) ^ d + r ^ d = y) (hs : (s + 1) ^ d + s ^ d = y)
    (ht : (t + 1) ^ d + t ^ d = y)
    (hrs : r ^ 2 + r ≠ s ^ 2 + s) (hrt : r ^ 2 + r ≠ t ^ 2 + t)
    (hst : s ^ 2 + s ≠ t ^ 2 + t) : 6 ≤ (differenceFiber d (1 : K) y).ncard := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]
  have hswap (x : K) (h : (x + 1) ^ d + x ^ d = y) :
      ((x + 1) + 1) ^ d + (x + 1) ^ d = y := by
    rw [CharTwo.add_cancel_right, add_comm]
    exact h
  have hsub : ({r, r + 1, s, s + 1, t, t + 1} : Set K) ⊆ differenceFiber d 1 y := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr
    · exact hswap r hr
    · exact hs
    · exact hswap s hs
    · exact ht
    · exact hswap t ht
  rw [← hsize]
  exact Set.ncard_le_ncard hsub

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem seventh_six_of_conic {n:ℕ} (hn:0 < n) {u v:GaloisField 2 n}
    (htu:Algebra.trace (ZMod 2) (GaloisField 2 n) u=0)
    (htv:Algebra.trace (ZMod 2) (GaloisField 2 n) v=0)
    (hu:u≠0) (hv:v≠0) (hneq:u≠v) (hc:u^2+u*v+v^2=1) : 6 ≤ diffUnif n 7 := by
  obtain ⟨r,hr⟩:=(galoisField_artinSchreier_iff_algebraTrace hn.ne' u).mpr htu
  obtain ⟨s,hs⟩:=(galoisField_artinSchreier_iff_algebraTrace hn.ne' v).mpr htv
  have hsum : (r+s)^2+(r+s)=u+v:=by rw [as_square_add,←hr,←hs];ring
  have hw : u^2+u*(u+v)+(u+v)^2=1 := by
    rw [as_square_add]
    linear_combination hc+u*(CharTwo.add_self_eq_zero u)
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif n 7 1 (normEightCubic u) one_ne_zero)
  apply six_fiber_of_three_pairs 7 (normEightCubic u) r s (r+s)
  · rw [seventh_derivative_chart,hr]
  · rw [seventh_derivative_chart,hs,norm_eight_conic_same hc]
  · rw [seventh_derivative_chart,hsum,norm_eight_conic_same hw]
  · rwa [hr,hs]
  · rw [hr,hsum]
    exact fun e=>hv (add_left_cancel ((add_zero u).trans e)).symm
  · rw [hs,hsum,add_comm u v]
    exact fun e=>hu (add_left_cancel ((add_zero v).trans e)).symm

end

section

variable {K : Type*} [Field K] [CharP K 2]
open Polynomial

noncomputable def conicCubicZeros (K : Type*) [Field K] : Finset K := by
  classical
  exact (Polynomial.X^3+Polynomial.X+1 : K[X]).roots.toFinset

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem conic_square_one {u : K} (h : u^2=1) : u=1 := by
  have h2 : (u+1)^2=0 := by
    change (u+1)^(2^1)=0
    rw [add_pow_char_pow,one_pow,show u^(2^1)=1 from h,CharTwo.add_self_eq_zero]
  exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero h2)

theorem conic_boundary_three [DecidableEq K] {u v : K}
    (h : u^2+u*v+v^2=1) (hb : u=0 ∨ v=0 ∨ u=v) :
    (u,v) ∈ ({(0,1),(1,0),(1,1)} : Finset (K×K)) := by
  rcases hb with e|e|e
  · subst u
    have j : v=1 := conic_square_one (by simpa using h)
    simp [j]
  · subst v
    have j : u=1 := conic_square_one (by simpa using h)
    simp [j]
  · subst v
    have j : u=1 := conic_square_one (by simpa only [←pow_two,CharTwo.add_self_eq_zero,zero_add] using h)
    simp [j]

end

section

variable {K : Type*} [Field K] [CharP K 2]
open Polynomial

omit [CharP K 2] in
theorem conic_cubic_poly_degree :
    (X^3+X+1 : K[X]).natDegree=3 := by compute_degree!

omit [CharP K 2] in
theorem conic_cubic_roots_le : (conicCubicZeros K).card ≤ 3 := by
  classical
  calc
    _ ≤ (X^3+X+1 : K[X]).roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := (Polynomial.card_roots' _).trans_eq conic_cubic_poly_degree

omit [CharP K 2] in
theorem conic_cubic_bad_set [DecidableEq K] :
    (conicCubicZeros K).offDiag.card ≤ 6 := by
  rw [Finset.offDiag_card,show (conicCubicZeros K).card*(conicCubicZeros K).card-(conicCubicZeros K).card = (conicCubicZeros K).card*((conicCubicZeros K).card-1) by rw [Nat.mul_sub,Nat.mul_one]]
  have h := conic_cubic_roots_le (K:=K)
  have h' : (conicCubicZeros K).card - 1 ≤ 2 := by omega
  exact Nat.mul_le_mul h h'

omit [CharP K 2] in
theorem conic_cubic_root_mem {u : K} (h : 1+u+u^3=0) : u∈conicCubicZeros K := by
  classical
  let P : K[X] := X^3+X+1
  have hn : P≠0 := by
    intro e
    have hd : P.natDegree=3 := conic_cubic_poly_degree
    rw [e,natDegree_zero] at hd
    omega
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hn).mpr
  change P.eval u=0
  simpa [P,add_comm,add_left_comm,add_assoc] using h

theorem norm_eight_good_pair_of_ten [DecidableEq K] (good : Finset (K×K))
    (hcount : 10 ≤ good.card)
    (hc : ∀ p∈good, p.1^2+p.1*p.2+p.2^2=1) :
    ∃ p∈good, p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2 ∧ 1+p.1+p.1^3≠0 := by
  classical
  let B : Finset (K×K) := {(0,1),(1,0),(1,1)}
  have hB : B.card ≤ 3 := by
    dsimp [B]
    calc
      _ ≤ ({(1,0),(1,1)} : Finset (K×K)).card+1 := Finset.card_insert_le _ _
      _ ≤ 3 := by have h:=Finset.card_insert_le (1,0) ({(1,1)} : Finset (K×K))
                  simp only [Finset.card_singleton] at h
                  omega
  by_contra! h
  have sub : good ⊆ B ∪ (conicCubicZeros K).offDiag := by
    intro p hp
    obtain ⟨u,v⟩:=p
    have eqC := hc (u,v) hp
    by_cases bd : u=0 ∨ v=0 ∨ u=v
    · exact Finset.mem_union_left _ (conic_boundary_three eqC bd)
    · push Not at bd
      have hu := h (u,v) hp bd.1 bd.2.1 bd.2.2
      have hv : 1+v+v^3=0 := by
        change 1+u+u^3=0 at hu
        have e : 1+u+u^3=1+v+v^3 := by
          linear_combination (u-v)*eqC+CharTwo.add_self_eq_zero (u-v)
        exact e.symm.trans hu
      exact Finset.mem_union_right _ (Finset.mem_offDiag.mpr
        ⟨conic_cubic_root_mem hu,conic_cubic_root_mem hv,bd.2.2⟩)
  have bound := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have six := conic_cubic_bad_set (K:=K)
  omega

end

section



theorem norm_eight_trace_pairs_mem (m : ℕ) (p : GaloisField 2 m × GaloisField 2 m) :
    p∈normEightTracePairs m ↔
    p.1^2+p.1*p.2+p.2^2=1 ∧ Algebra.trace (ZMod 2) (GaloisField 2 m) p.1=0 ∧
      Algebra.trace (ZMod 2) (GaloisField 2 m) p.2=0 := by
  classical
  simp [normEightTracePairs]

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem seventh_six_of_conic_count {n:ℕ} (hn:0 < n) (h:10 ≤ (normEightTracePairs n).card) :
    6 ≤ diffUnif n 7 := by
  classical
  obtain ⟨p,hp,hu,hv,hd,_⟩:=norm_eight_good_pair_of_ten _ h
    (fun a ha=>((norm_eight_trace_pairs_mem _ _).mp ha).1)
  obtain ⟨hc,ht,ht'⟩:=(norm_eight_trace_pairs_mem _ _).mp hp
  exact seventh_six_of_conic hn ht ht' hu hv hd hc

end

section

variable {K : Type*} [Field K]

theorem difference_scale (d : ℕ) (a x : K) :
    (a * x + a) ^ d + (a * x) ^ d =
      a ^ d * ((x + 1) ^ d + x ^ d) := by
  rw [show a * x + a = a * (x + 1) by ring]
  rw [mul_pow, mul_pow, mul_add]

def fiberScalingEquiv (d : ℕ) (a b : K) (ha : a ≠ 0) :
    differenceFiber d (1 : K) b ≃ differenceFiber d a (a ^ d * b) where
  toFun x := by
    refine ⟨a * (x : K), ?_⟩
    change (a * (x : K) + a) ^ d + (a * (x : K)) ^ d = a ^ d * b
    rw [difference_scale]
    exact congrArg (fun z : K => a ^ d * z) x.property
  invFun y := by
    refine ⟨a⁻¹ * (y : K), ?_⟩
    change (a⁻¹ * (y : K) + 1) ^ d + (a⁻¹ * (y : K)) ^ d = b
    have hs := difference_scale d a (a⁻¹ * (y : K))
    have hc : a * (a⁻¹ * (y : K)) = (y : K) := by
      simp [ha]
    rw [hc] at hs
    have hy : ((y : K) + a) ^ d + (y : K) ^ d = a ^ d * b := y.property
    exact mul_left_cancel₀ (pow_ne_zero d ha) (hs.symm.trans hy)
  left_inv := by
    intro x
    apply Subtype.ext
    change a⁻¹ * (a * (x : K)) = (x : K)
    simp [ha]
  right_inv := by
    intro y
    apply Subtype.ext
    change a * (a⁻¹ * (y : K)) = (y : K)
    simp [ha]

theorem ncard_differenceFiber_scale (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a (a ^ d * b)).ncard =
      (differenceFiber d (1 : K) b).ncard := by
  exact (Set.ncard_congr' (fiberScalingEquiv d a b ha)).symm

theorem ncard_differenceFiber_normalize (d : ℕ) (a b : K) (ha : a ≠ 0) :
    (differenceFiber d a b).ncard =
      (differenceFiber d (1 : K) ((a ^ d)⁻¹ * b)).ncard := by
  have h := ncard_differenceFiber_scale d a ((a ^ d)⁻¹ * b) ha
  have hc : a ^ d * ((a ^ d)⁻¹ * b) = b := by
    simp [pow_ne_zero d ha]
  rw [hc] at h
  exact h

theorem diffUnif_eq_normalized (n d : ℕ) :
    OMA.S_oeis_a401119.diffUnif n d =
      sSup {m : ℕ | ∃ b : GaloisField 2 n,
        m = Set.ncard {x : GaloisField 2 n | (x + 1) ^ d + x ^ d = b}} := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply congrArg sSup
  ext m
  constructor
  · rintro ⟨a, ha, b, rfl⟩
    exact ⟨(a ^ d)⁻¹ * b, ncard_differenceFiber_normalize d a b ha⟩
  · rintro ⟨b, rfl⟩
    exact ⟨1, one_ne_zero, b, rfl⟩

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem seventh_uniformity_upper (n:ℕ) : diffUnif n 7 ≤ 6 := by
  classical
  rw [diffUnif_eq_normalized]
  apply csSup_le
  · exact ⟨_,0,rfl⟩
  · rintro _ ⟨b,rfl⟩
    let K:=GaloisField 2 n
    let T:K[X]:=X^2+X
    let P:K[X]:=1+T+T^3-C b
    have ht:P.natDegree=6:=by dsimp [P,T];compute_degree!
    have hp:P≠0:=fun e=>by rw [e,natDegree_zero] at ht;omega
    have hs : {x:K | (x+1)^7+x^7=b} ⊆ (P.roots.toFinset:Set K):=by
      intro x hx
      apply Multiset.mem_toFinset.mpr
      apply (Polynomial.mem_roots hp).mpr
      change (x+1)^7+x^7=b at hx
      rw [seventh_derivative_chart] at hx
      simp only [P,T,eval_sub,eval_add,eval_one,eval_pow,eval_X,eval_C]
      exact sub_eq_zero.mpr hx
    exact (Set.ncard_le_ncard hs).trans (by
      rw [Set.ncard_coe_finset]
      exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq ht))

end

section

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem asTraceSum_add_length (m n : ℕ) (x : K) :
    asTraceSum (m+n) x=asTraceSum m x+asTraceSum n (x^(2^m)) := by
  induction n with
  | zero => simp [asTraceSum]
  | succ n ih =>
    have h : (x^(2^m))^(2^n)=x^(2^(m+n)) := by rw [←pow_mul,pow_add]
    rw [Nat.add_succ,asTraceSum_succ,ih,asTraceSum_succ,h,add_assoc]

theorem asTraceSum_double_of_fixed {m : ℕ} {x : K} (hx : x^(2^m)=x) :
    asTraceSum (m+m) x=0 := by rw [asTraceSum_add_length,hx,CharTwo.add_self_eq_zero]

end

section

open OMA.S_oeis_a401119
variable {K : Type*} [Field K] [CharP K 2]

theorem exists_nontrivial_fifth_root_256 :
    ∃ b : GaloisField 2 8, b ≠ 1 ∧ b ^ 5 = 1 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hdiv : 5 ∣ Nat.card (GaloisField 2 8)ˣ := by
    rw [Nat.card_units, GaloisField.card 2 8 (by decide : (8 : ℕ) ≠ 0)]
    decide
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (GaloisField 2 8)ˣ) 5 hdiv
  refine ⟨(u : GaloisField 2 8), ?_, ?_⟩
  · intro h
    have h1 : u = 1 := Units.ext h
    simp [h1] at hu
  · have h5 : u ^ 5 = 1 := by rw [← hu, pow_orderOf_eq_one]
    have h := congrArg (fun v : (GaloisField 2 8)ˣ => (v : GaloisField 2 8)) h5
    simpa only [Units.val_pow_eq_pow_val, Units.val_one] using h

end

section

open OMA.S_oeis_a401119

theorem gf256_symbolic_basis : ∃ b t : GaloisField 2 8,
    b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 ∧ t ^ 2 + t = b := by
  obtain ⟨b, hb1, hb5⟩ := exists_nontrivial_fifth_root_256
  have hb : b ^ 4 + b ^ 3 + b ^ 2 + b + 1 = 0 := by
    have h : (b - 1) * (b ^ 4 + b ^ 3 + b ^ 2 + b + 1) = 0 := by
      calc
        _ = b ^ 5 - 1 := by ring
        _ = 0 := by rw [hb5, sub_self]
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hb1)
  have hfixed : b ^ (2 ^ 4) = b := by
    calc
      _ = (b ^ 5) ^ 3 * b := by ring
      _ = b := by rw [hb5, one_pow, one_mul]
  obtain ⟨t, ht⟩ := (galoisField_artinSchreier_iff (n := 8) (by decide) b).mpr
    (asTraceSum_double_of_fixed (m := 4) hfixed)
  exact ⟨b, t, hb, ht⟩

theorem six_le_diffUnif_eight_seven : 6 ≤ diffUnif 8 7 := by
  obtain ⟨b, t, hb, ht⟩ := gf256_symbolic_basis
  have hchar : (2 : GaloisField 2 8) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1 : GaloisField 2 8))
  have hneq {u v c : GaloisField 2 8} (h : (u - v) * c = 1) : u ≠ v := by
    intro he
    rw [he, sub_self, zero_mul] at h
    exact zero_ne_one h
  have hfac (u : GaloisField 2 8) : u ^ 7 = u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by ring
  have hsplit (u : GaloisField 2 8) : (u + 1) ^ 7 + u ^ 7 = (u ^ (2 ^ 2) + 1) * (u ^ (2 ^ 1) + 1) * (u + 1) + u ^ (2 ^ 2) * u ^ (2 ^ 1) * u := by
    rw [hfac (u + 1), hfac u]
    simp only [add_pow_char_pow, one_pow]
  refine le_trans ?_ (ncard_differenceFiber_le_diffUnif 8 7 1 (b * t + t + b ^ 2) one_ne_zero)
  apply six_fiber_of_three_pairs 7 (b * t + t + b ^ 2) (b * t) (b ^ 2 * t + b) (b ^ 2 * t + b * t + b)
  · have s1 : (b * t) ^ 2 = (b ^ 2 * t + b ^ 3) := by
      linear_combination (b ^ 2) * ht + (-b ^ 2 * t) * hchar
    have s2 : (b * t) ^ 4 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) := by
      calc
        _ = ((b * t) ^ 2) ^ 2 := pow_mul (b * t) 2 2
        _ = (b ^ 2 * t + b ^ 3) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 4) * ht + (2 * b * t - 3 * t + b ^ 2 - 1) * hb + (t) * hchar
    calc
      _ = ((b * t) ^ (2 ^ 2) + 1) * ((b * t) ^ (2 ^ 1) + 1) * ((b * t) + 1) + ((b * t) ^ (2 ^ 2)) * ((b * t) ^ (2 ^ 1)) * (b * t) := hsplit (b * t)
      _ = ((b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) + 1) * ((b ^ 2 * t + b ^ 3) + 1) * ((b * t) + 1) + (b ^ 3 * t + b ^ 2 * t + b * t + t + b + 1) * (b ^ 2 * t + b ^ 3) * (b * t) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 6 * t + 2 * b ^ 5 * t + 2 * b ^ 4 * t + 2 * b ^ 3 * t + 2 * b ^ 7 + b ^ 5 + 4 * b ^ 4 + 3 * b ^ 3 + 2 * b ^ 2 + b) * ht + (3 * b ^ 2 * t + b * t - 2 * t + 2 * b ^ 4 - 2 * b ^ 3 + b ^ 2 + 3 * b) * hb + (-b ^ 3 * t + b * t + t + b ^ 3 - 2 * b ^ 2 - b + 1) * hchar
  · have s1 : (b ^ 2 * t + b) ^ 2 = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) := by
      linear_combination (b ^ 4) * ht + (-t + b - 1) * hb + (b ^ 3 * t) * hchar
    have s2 : (b ^ 2 * t + b) ^ 4 = (b ^ 3 * t + 1) := by
      calc
        _ = ((b ^ 2 * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b) 2 2
        _ = (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 5 + 3 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2 + 2 * b + 1) * ht + (-b ^ 2 * t + b * t - t + b ^ 3 + b ^ 2 + b + 2) * hb + (b ^ 2 * t + t - b ^ 3 - b - 1) * hchar
    calc
      _ = ((b ^ 2 * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b) + 1) + ((b ^ 2 * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b) := hsplit (b ^ 2 * t + b)
      _ = ((b ^ 3 * t + 1) + 1) * ((b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b) + 1) + (b ^ 3 * t + 1) * (b ^ 3 * t + b ^ 2 * t + b * t + t + b ^ 2 + 1) * (b ^ 2 * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 8 * t + 2 * b ^ 7 * t + 2 * b ^ 6 * t + 2 * b ^ 5 * t - 2 * b ^ 8 + 2 * b ^ 7 + b ^ 6 + 7 * b ^ 5 + 6 * b ^ 4 + 4 * b ^ 3 + 3 * b ^ 2) * ht + (2 * b ^ 5 * t + 2 * b ^ 4 * t - 4 * b ^ 3 * t + 3 * b ^ 2 * t - 9 * b * t + 11 * t - 2 * b ^ 5 + 4 * b ^ 4 - b ^ 3 + 6 * b ^ 2 - b - 4) * hb + (b ^ 3 * t + b ^ 2 * t + b * t - 5 * t + 3 * b ^ 3 + 5 * b + 4) * hchar
  · have s1 : (b ^ 2 * t + b * t + b) ^ 2 = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) := by
      linear_combination (b ^ 4 + 2 * b ^ 3 + b ^ 2) * ht + (-t + b + 1) * hb + (b ^ 2 * t - b ^ 3 - b ^ 2 - b - 1) * hchar
    have s2 : (b ^ 2 * t + b * t + b) ^ 4 = (b ^ 2 * t + b * t + t + b) := by
      calc
        _ = ((b ^ 2 * t + b * t + b) ^ 2) ^ 2 := pow_mul (b ^ 2 * t + b * t + b) 2 2
        _ = (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) ^ 2 := congrArg (fun z : GaloisField 2 8 => z ^ 2) s1
        _ = _ := by linear_combination (b ^ 6 + 2 * b ^ 4 + 2 * b ^ 3 + b ^ 2 + 2 * b + 1) * ht + (b ^ 2 * t + b * t - 2 * t + b ^ 3 + 3 * b - 1) * hb + (2 * b ^ 3 * t + t + b ^ 2 - b + 1) * hchar
    calc
      _ = ((b ^ 2 * t + b * t + b) ^ (2 ^ 2) + 1) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + ((b ^ 2 * t + b * t + b) ^ (2 ^ 2)) * ((b ^ 2 * t + b * t + b) ^ (2 ^ 1)) * (b ^ 2 * t + b * t + b) := hsplit (b ^ 2 * t + b * t + b)
      _ = ((b ^ 2 * t + b * t + t + b) + 1) * ((b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) + 1) * ((b ^ 2 * t + b * t + b) + 1) + (b ^ 2 * t + b * t + t + b) * (b ^ 3 * t + b * t + t + b ^ 3 + b ^ 2 + 1) * (b ^ 2 * t + b * t + b) := by rw [show (2 : ℕ) ^ 2 = 4 by decide, show (2 : ℕ) ^ 1 = 2 by decide, s2, s1]
      _ = _ := by linear_combination (2 * b ^ 7 * t + 4 * b ^ 6 * t + 6 * b ^ 5 * t + 8 * b ^ 4 * t + 8 * b ^ 3 * t + 6 * b ^ 2 * t + 2 * b * t + 6 * b ^ 6 + 8 * b ^ 5 + 9 * b ^ 4 + 11 * b ^ 3 + 10 * b ^ 2 + 6 * b + 1) * ht + (2 * b ^ 4 * t + 2 * b ^ 3 * t + 8 * b * t - t + 6 * b ^ 3 + 2 * b ^ 2 + 3 * b + 4) * hb + (-2 * b * t + t - b ^ 3 - b - 1) * hchar
  · apply hneq (c := b ^ 2 * t + b * t + t + b ^ 3 + b)
    linear_combination (-b ^ 6 * t - b ^ 5 * t + b ^ 3 * t + b ^ 2 * t - b ^ 7 + b ^ 6 - b ^ 5 - 3 * b ^ 4 - 2 * b ^ 3 - b ^ 2 + b) * ht + (-4 * b ^ 2 * t + 4 * b * t + 2 * t - b ^ 4 + 2 * b ^ 3 - 2 * b ^ 2 - 3 * b + 1) * hb + (-b ^ 3 * t - b ^ 2 * t - 4 * b * t - t + 2 * b ^ 2 + b - 1) * hchar
  · apply hneq (c := t + b ^ 3 + b)
    linear_combination (-b ^ 4 * t - 2 * b ^ 3 * t - b ^ 7 - 2 * b ^ 6 - b ^ 5 - b ^ 4 - 3 * b ^ 2) * ht + (b ^ 3 * t - b ^ 2 * t - 3 * b * t - b ^ 4 - b ^ 3 + b ^ 2 - b + 1) * hb + (3 * b ^ 2 * t + b * t - 2 * b ^ 3 - b ^ 2 - 1) * hchar
  · apply hneq (c := b ^ 3 * t + b * t + t + b ^ 2 + 1)
    linear_combination (-2 * b ^ 6 * t - b ^ 5 * t - 2 * b ^ 4 * t - 3 * b ^ 3 * t - b ^ 2 * t + 2 * b ^ 6 - 3 * b ^ 5 - b ^ 3 - 3 * b ^ 2 - b) * ht + (-2 * b ^ 3 * t - b ^ 2 * t + 4 * b * t - 6 * t + 2 * b ^ 3 - 5 * b ^ 2 + 3 * b - 1) * hb + (2 * b ^ 3 * t + 2 * b ^ 2 * t + b * t + 3 * t - b ^ 3 + b ^ 2 - b) * hchar

end

section

open OMA.S_oeis_a401119
open Polynomial

theorem seventh_uniformity_exact {n:ℕ} (hn:6 ≤ n) : diffUnif n 7=6 := by
  apply le_antisymm (seventh_uniformity_upper n)
  by_cases H : 9 ≤ n
  · exact seventh_six_of_conic_count (by omega) (norm_eight_geometric_count H)
  · rcases (show n=6 ∨ n=7 ∨ n=8 by omega) with rfl|rfl|rfl
    · exact seventh_six_base
    · obtain ⟨u,v,htu,htv,hu,hv,hne,hc,_⟩:=norm_eight_conic_base_seven
      exact seventh_six_of_conic (by decide) htu htv hu hv hne hc
    · exact six_le_diffUnif_eight_seven

end

end MathFleet.W23.A401119
