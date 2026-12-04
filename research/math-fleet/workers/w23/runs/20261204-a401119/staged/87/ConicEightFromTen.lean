import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.ConicPointCount
import FleetResearch.W23.A401119.ConicEightNorm
import FleetResearch.W23.A401119.ConicFourShifts
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem norm_eight_conic_same {u v : K} (hc : u^2+u*v+v^2=1) :
    normEightCubic u=normEightCubic v := by
  unfold normEightCubic
  linear_combination (u-v)*hc+CharTwo.add_self_eq_zero (u-v)

theorem norm_eight_parameter {u v : K} (hc : u^2+u*v+v^2=1) (hz : normEightCubic u≠0) :
    ∃ T : K, (T+1)*normEightCubic u=1 ∧ (T+1)*normEightCubic v=1 := by
  refine ⟨(normEightCubic u)⁻¹+1,?_,?_⟩
  · rw [CharTwo.add_cancel_right,inv_mul_cancel₀ hz]
  · rw [←norm_eight_conic_same hc,CharTwo.add_cancel_right,inv_mul_cancel₀ hz]

end

section



theorem norm_eight_conic_lift {m : ℕ} (hm : 0 < m) {u v : GaloisField 2 m}
    (htu : Algebra.trace (ZMod 2) (GaloisField 2 m) u=0)
    (htv : Algebra.trace (ZMod 2) (GaloisField 2 m) v=0)
    (hu : u≠0) (hv : v≠0) (hne : u≠v) (hC : u^2+u*v+v^2=1)
    (hS : normEightCubic u≠0) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) := by
  rw [two_mul]
  obtain ⟨h,hh⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' u).mpr htu
  obtain ⟨k,hk⟩ := (galoisField_artinSchreier_iff_algebraTrace hm.ne' v).mpr htv
  obtain ⟨T,h1,h2⟩ := norm_eight_parameter hC hS
  obtain ⟨z,hz⟩ := norm_eight_exists_trace_one hm
  obtain ⟨ι⟩:= galoisField_subfield_embeds (t:=m) (n:=m+m) hm.ne' (by omega) (dvd_add (dvd_refl m) (dvd_refl m))
  have fixed (c : GaloisField 2 m) : (ι c)^(2^m)=ι c := by
    have hc : c^(2^m)=c := by
      let _ : Fintype (GaloisField 2 m):=Fintype.ofFinite _
      rw [←GaloisField.card 2 m hm.ne',Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hc]
  let x:=ι T*z
  have hx : x+x^(2^m)=ι T := by
    dsimp [x]
    rw [mul_pow,fixed,hz,←mul_add,CharTwo.add_cancel_left,mul_one]
  have hhu : normEightCenter (ι h)=ι u := by
    simpa only [normEightCenter,map_add,map_pow] using congrArg ι hh
  have hkv : normEightCenter (ι k)=ι v := by
    simpa only [normEightCenter,map_add,map_pow] using congrArg ι hk
  apply norm_eight_conic_witness x (ι h) (ι k) (fixed h) (fixed k)
  · rw [hhu]
    exact (map_ne_zero ι).mpr hu
  · rw [hkv]
    exact (map_ne_zero ι).mpr hv
  · rw [hhu,hkv]
    exact fun e => hne (ι.injective e)
  · rw [hx,hhu]
    simpa only [normEightCubic,map_mul,map_add,map_one,map_pow] using congrArg ι h1
  · rw [hx,hkv]
    simpa only [normEightCubic,map_mul,map_add,map_one,map_pow] using congrArg ι h2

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
    · push_neg at bd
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

theorem norm_eight_diffUnif_from_ten {m : ℕ} (hm : 0 < m)
    (hn : 10 ≤ (normEightTracePairs m).card) :
    8 ≤ OMA.S_oeis_a401119.diffUnif (2*m) (2^m+9) := by
  classical
  obtain ⟨p,hp,hu,hv,hd,hs⟩ := norm_eight_good_pair_of_ten _ hn
    (fun a ha => ((norm_eight_trace_pairs_mem _ _).mp ha).1)
  obtain ⟨hc,ht,ht'⟩ := (norm_eight_trace_pairs_mem _ _).mp hp
  exact norm_eight_conic_lift hm ht ht' hu hv hd hc hs

end

end MathFleet.W23.A401119
