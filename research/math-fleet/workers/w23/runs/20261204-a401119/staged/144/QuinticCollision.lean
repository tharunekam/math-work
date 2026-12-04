import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.QuinticTraceField
import FleetResearch.W23.A401119.QuinticTracePairs
import FleetResearch.W23.A401119.QuinticKernelPartner
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

theorem opposite_six_in_coordinate_fiber {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]
    (F : K →+* K) (c T S u v h : K) (hTS : T≠S) (hh0 : h≠0) (hh1 : h≠1)
    (hker : oppositeLinear F T h=0) (heq : oppositeCoordinateMap F c (T,u)=oppositeCoordinateMap F c (S,v)) :
    ∃ b : K×K, 6≤(Finset.univ.filter (fun p : K×K => oppositeCoordinateMap F c p=b)).card := by
  classical
  let A : Finset K := {h+1,h,1,0}
  let B : Finset K := {1,0}
  let a := fun j : K => (T,u+j)
  let b := fun j : K => (S,v+j)
  have ha : Function.Injective a := fun x y e => add_left_cancel (congrArg Prod.snd e)
  have hb : Function.Injective b := fun x y e => add_left_cancel (congrArg Prod.snd e)
  have hc0 : h+1≠0 := fun e => hh1 (CharTwo.add_eq_zero.mp e)
  have hc1 : h+1≠1 := by intro e;exact hh0 (add_right_cancel (show h+1=0+1 by simpa only [zero_add] using e))
  have hch : h+1≠h := by intro e;exact one_ne_zero (add_left_cancel (show h+1=h+0 by simpa only [add_zero] using e))
  have H1 : h+1 ∉ ({h,1,0}:Finset K) := by simp [hch,hc1,hc0]
  have H2 : h ∉ ({1,0}:Finset K) := by simp [hh1,hh0]
  have ca : A.card=4 := by
    change (insert (h+1) (insert h ({1,0}:Finset K))).card=4
    rw [Finset.card_insert_of_notMem H1,Finset.card_insert_of_notMem H2]
    simp
  have cb : B.card=2 := by simp [B]
  have hdis : Disjoint (A.image a) (B.image b) := by
    apply Finset.disjoint_left.mpr
    intro p ha0 hb0
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp ha0
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hb0
    exact hTS (congrArg Prod.fst (hi.trans hj.symm))
  have lin0 (t : K) : oppositeLinear F t 0=0 := by simp [oppositeLinear]
  have lin1 (t : K) : oppositeLinear F t 1=0 := by
    rw [opposite_kernel_parameter_iff,map_one,one_pow,CharTwo.add_self_eq_zero,mul_zero]
  have same (t x j : K) (hj : oppositeLinear F t j=0) :
      oppositeCoordinateMap F c (t,x+j)=oppositeCoordinateMap F c (t,x) := by
    simp only [oppositeCoordinateMap,opposite_linear_add,hj,add_zero]
  have sub : A.image a ∪ B.image b ⊆
      Finset.univ.filter (fun p : K×K => oppositeCoordinateMap F c p=oppositeCoordinateMap F c (T,u)) := by
    intro p hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rcases Finset.mem_union.mp hp with ha0|hb0
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha0
      apply same
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · rw [opposite_linear_add,hker,lin1,add_zero]
      · exact hker
      · exact lin1 T
      · exact lin0 T
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb0
      apply Eq.trans _ heq.symm
      apply same
      simp only [B,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl|rfl
      · exact lin1 S
      · exact lin0 S
  refine ⟨oppositeCoordinateMap F c (T,u),?_⟩
  have hbnd := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective A ha,
    Finset.card_image_of_injective B hb,ca,cb] at hbnd

end

section

open OMA.S_oeis_a401119

theorem opposite_quartic_six_in_model {m : ℕ} (hm : 5 ≤ m) (ho : Odd m)
    [Fintype (GaloisField 2 m)] [DecidableEq (GaloisField 2 m)]
    (c : GaloisField 2 m) (hc : kloTraceSign m c= -1) :
    ∃ b : GaloisField 2 m × GaloisField 2 m,
      6≤(Finset.univ.filter (fun p : GaloisField 2 m × GaloisField 2 m =>
        oppositeCoordinateMap (iterateFrobenius (GaloisField 2 m) 2 2) c p=b)).card := by
  classical
  let K := GaloisField 2 m
  let F := iterateFrobenius K 2 2
  let J := iterateFrobenius K 2 1
  let L := (Algebra.trace (ZMod 2) K).toAddMonoidHom
  have hp : 0 < m := by omega
  have hq : 8 < Fintype.card K := by
    rw [←Nat.card_eq_fintype_card,GaloisField.card 2 m hp.ne']
    exact lt_of_lt_of_le (by decide : 8 < (2:ℕ)^5) (Nat.pow_le_pow_right (by decide) hm)
  obtain ⟨w,hw,htw,htcube⟩ := opposite_trace_cube_witness L
    (Algebra.trace_surjective (ZMod 2) K 1) hq
  have h1 : w^3≠1 := by
    intro e
    rw [e] at htcube
    have ht : L 1=1 := opposite_odd_trace_one hp ho
    exact one_ne_zero (ht.symm.trans htcube)
  have hfw : F w≠w := fun e => h1 (by
    apply mul_right_cancel₀ hw
    rw [←pow_succ,one_mul]
    exact e)
  obtain ⟨h,hhas⟩ := (galoisField_artinSchreier_iff_algebraTrace hp.ne' _).mpr htcube
  obtain ⟨hh0,hh1,hker⟩ := opposite_quartic_kernel_witness hw h1 hhas
  obtain ⟨z,hz⟩ := opposite_quartic_trace_preimage hp ho htw
  obtain ⟨d,hd,hG⟩ := opposite_partner_of_trace F hw hfw hz
  let T := F w/(F w+w)
  have hb : F w+w≠0 := fun e => hfw (CharTwo.add_eq_zero.mp e)
  have hT0 : T≠0 := div_ne_zero ((map_ne_zero F).mpr hw) hb
  have hT1 : T≠1 := by
    intro e
    have he := (div_eq_iff hb).mp e
    rw [one_mul] at he
    exact hw (add_left_cancel ((add_zero (F w)).trans he)).symm
  have hdf : F d≠d := by
    intro he
    have hd1 := opposite_quartic_fixed_binary hp ho hd he
    have hh := (opposite_trace_pair_iff F T d).mp hG
    rw [hd1,map_one,one_mul,mul_one,CharTwo.add_cancel_right] at hh
    exact hT1 (opposite_quartic_fixed_binary hp ho hT0 hh)
  have hF (x : K) : F x=(J x)^2 := by
    change x^4=(x^2)^2
    ring
  have hcard := opposite_cross_offset_exact (klo_trace_sign_zero m) (klo_trace_sign_add m)
    (klo_trace_sign_orthogonal m) F J hF (opposite_trace_sign_frob hp 2)
    (opposite_trace_sign_frob hp 1) T d c hc hd hG
  rw [if_neg hdf,sub_zero,mul_one] at hcard
  have hpos : 0 < (oppositeCrossPairs F T (T+d) (d^2*c+d)).card := by omega
  obtain ⟨p,hp0⟩ := Finset.card_pos.mp hpos
  have heq := (Finset.mem_filter.mp hp0).2
  change oppositeLinear F T p.1+oppositeLinear F (T+d) p.2=d^2*c+d at heq
  apply opposite_six_in_coordinate_fiber F c T (T+d) p.1 p.2 h (fun e =>
    hd (add_left_cancel ((add_zero T).trans e)).symm) hh0 hh1 hker
  apply (opposite_coordinate_equal F c T (T+d) p.1 p.2).mpr
  exact ⟨hG.symm,by rwa [CharTwo.add_cancel_left]⟩

end

section

open OMA.S_oeis_a401119

theorem opposite_q_plus_five_exclusion {m : ℕ} (hm : 5 ≤ m) (ho : Odd m) :
    6 ≤ diffUnif (2*m) (2^m+5) := by
  classical
  rw [two_mul]
  let K := GaloisField 2 m
  let E := GaloisField 2 (m+m)
  let _ : Fintype K := Fintype.ofFinite _
  let _ : Fintype E := Fintype.ofFinite _
  obtain ⟨c,hc,e,Y,_,he⟩ := opposite_full_coordinate_presentation (m:=m) (by omega) 2
  obtain ⟨b,hb⟩ := opposite_quartic_six_in_model hm ho c hc
  let W := Finset.univ.filter (fun p : K×K => oppositeCoordinateMap (iterateFrobenius K 2 2) c p=b)
  have hu : ((W.image e):Set E) ⊆ differenceFiber (2^m+5) (1:E) (Y b) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp (show x∈W.image e from hx)
    have h := he p
    rw [(Finset.mem_filter.mp hp).2] at h
    change (e p+1)^(2^m+5)+(e p)^(2^m+5)=Y b
    simpa only [show 2^m+2^2+1=2^m+5 by omega] using h.symm
  calc
    6 ≤ W.card := hb
    _ = (W.image e).card := (Finset.card_image_of_injective W e.injective).symm
    _ = ((W.image e):Set E).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ _ := (Set.ncard_le_ncard hu).trans (ncard_differenceFiber_le_diffUnif (m+m) (2^m+5) 1 (Y b) one_ne_zero)

end

section

open OMA.S_oeis_a401119

theorem opposite_q_plus_five_never_admissible {m : ℕ} (hm : 5 ≤ m) :
    ¬(Nat.Coprime (2^m+5) (2^(2*m)-1) ∧ diffUnif (2*m) (2^m+5)=4) := by
  rintro ⟨hc,hδ⟩
  rcases Nat.even_or_odd m with he|ho
  · have ht := three_dvd_mersenne_of_even he
    have hn := three_dvd_mersenne_of_even (even_two_mul m)
    have hp : 0 < 2^m := Nat.two_pow_pos _
    have hd : 3 ∣ 2^m+5 := by
      rw [show 2^m+5=(2^m-1)+6 by omega]
      exact dvd_add ht (by decide)
    have hh := Nat.dvd_gcd hd hn
    rw [hc.gcd_eq_one] at hh
    omega
  · have h := opposite_q_plus_five_exclusion hm ho
    omega

end

end MathFleet.W23.A401119
