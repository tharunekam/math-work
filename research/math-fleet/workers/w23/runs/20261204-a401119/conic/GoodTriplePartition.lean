import OMAStatements.S_oeis_a401119
import Mathlib

namespace MathFleet.W23.A401119

open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def sliceCubicRoots (L : K →+ ZMod 2) [Fintype K] [DecidableEq K] (c : K) : Finset K :=
  Finset.univ.filter (fun u => u ≠ 0 ∧ L u = 0 ∧ normEightCubic u = c)

omit [CharP K 2] in
theorem slice_cubic_mem [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (u c : K) :
    u ∈ sliceCubicRoots L c ↔ u ≠ 0 ∧ L u = 0 ∧ normEightCubic u = c := by
  simp [sliceCubicRoots]

theorem slice_cubic_conic_iff {u v : K} (huv : u ≠ v) :
    normEightCubic u = normEightCubic v ↔ kloConicForm u v = 1 := by
  have e : (u-v)*(kloConicForm u v-1)=normEightCubic u-normEightCubic v := by
    unfold kloConicForm normEightCubic
    linear_combination -CharTwo.add_self_eq_zero (u-v)
  constructor
  · intro h
    rw [h,sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr huv))
  · intro h
    rw [h,sub_self,mul_zero] at e
    exact sub_eq_zero.mp e.symm

omit [CharP K 2] in
theorem slice_cubic_roots_le_three [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K) :
    (sliceCubicRoots L c).card ≤ 3 := by
  classical
  let p : K[X] := X^3+X+C (1-c)
  have hd : p.natDegree=3 := by dsimp [p]; compute_degree!
  have hn : p ≠ 0 := by intro he; rw [he, natDegree_zero] at hd; omega
  have hs : sliceCubicRoots L c ⊆ p.roots.toFinset := by
    intro x hx
    have hw := ((slice_cubic_mem L x c).mp hx).2.2
    change 1+x+x^3=c at hw
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hn).mpr
    change p.eval x=0
    simpa only [p,eval_add,eval_pow,eval_X,eval_C] using
      (show x^3+x+(1-c)=0 by linear_combination hw)
  exact (Finset.card_le_card hs).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans_eq hd))

theorem slice_cubic_roots_three_of_two [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K)
    (h : 1 < (sliceCubicRoots L c).card) : (sliceCubicRoots L c).card=3 := by
  classical
  obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp h
  obtain ⟨hu0,htu,hcu⟩ := (slice_cubic_mem L u c).mp hu
  obtain ⟨hv0,htv,hcv⟩ := (slice_cubic_mem L v c).mp hv
  have hc := (slice_cubic_conic_iff huv).mp (hcu.trans hcv.symm)
  have hw0 : u+v ≠ 0 := fun he => huv (CharTwo.add_eq_zero.mp he)
  have hwn : u+v ≠ u := by intro he; exact hv0 (by simpa using he)
  have hwv : u+v ≠ v := by intro he; exact hu0 (by simpa using he)
  have hcw : kloConicForm u (u+v)=1 := by
    unfold kloConicForm at hc ⊢
    linear_combination hc+u*CharTwo.add_self_eq_zero (u+v)
  have hw : u+v ∈ sliceCubicRoots L c :=
    (slice_cubic_mem L _ _).mpr ⟨hw0,by rw [map_add,htu,htv,add_zero],
      ((slice_cubic_conic_iff (Ne.symm hwn)).mpr hcw).symm.trans hcu⟩
  have hsub : ({u+v,u,v} : Finset K) ⊆ sliceCubicRoots L c := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact hw
    · exact hu
    · exact hv
  have hb := Finset.card_le_card hsub
  simp [hwn,hwv,huv] at hb
  exact le_antisymm (slice_cubic_roots_le_three L c) hb

theorem slice_offdiag_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K) :
    (sliceCubicRoots L c).offDiag.card=if (sliceCubicRoots L c).card=3 then 6 else 0 := by
  rw [Finset.offDiag_card]
  by_cases h : 1 < (sliceCubicRoots L c).card
  · rw [slice_cubic_roots_three_of_two L c h]
    decide
  · have h01 : (sliceCubicRoots L c).card=0 ∨ (sliceCubicRoots L c).card=1 := by omega
    rcases h01 with h0|h1
    · rw [h0]
      decide
    · rw [h1]
      decide

noncomputable def sliceGoodConic (L : K →+ ZMod 2) [Fintype K] [DecidableEq K] : Finset (K×K) :=
  Finset.univ.filter (fun p => kloConicForm p.1 p.2=1 ∧ L p.1=0 ∧ L p.2=0 ∧ p.1≠0 ∧ p.2≠0 ∧ p.1≠p.2)

theorem slice_good_conic_fiber [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) (c : K) :
    (sliceGoodConic L).filter (fun p => normEightCubic p.1=c)=(sliceCubicRoots L c).offDiag := by
  ext p
  obtain ⟨u,v⟩ := p
  simp only [sliceGoodConic,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_offDiag,slice_cubic_mem]
  constructor
  · rintro ⟨⟨hc,htu,htv,hu,hv,huv⟩,he⟩
    exact ⟨⟨hu,htu,he⟩,⟨hv,htv,((slice_cubic_conic_iff huv).mpr hc).symm.trans he⟩,huv⟩
  · rintro ⟨⟨hu,htu,he⟩,⟨hv,htv,hv'⟩,huv⟩
    exact ⟨⟨(slice_cubic_conic_iff huv).mp (he.trans hv'.symm),htu,htv,hu,hv,huv⟩,he⟩

noncomputable def sliceTriples (L : K →+ ZMod 2) [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter (fun c => (sliceCubicRoots L c).card=3)

theorem slice_good_conic_card [Fintype K] [DecidableEq K] (L : K →+ ZMod 2) :
    (sliceGoodConic L).card=6*(sliceTriples L).card := by
  classical
  have hmap : ∀ p ∈ sliceGoodConic L, normEightCubic p.1 ∈ (Finset.univ : Finset K) :=
    fun _ _ => Finset.mem_univ _
  calc
    _ = ∑ c : K, ((sliceGoodConic L).filter (fun p => normEightCubic p.1=c)).card :=
      Finset.card_eq_sum_card_fiberwise hmap
    _ = ∑ c : K, if c ∈ sliceTriples L then 6 else 0 := by
      apply Finset.sum_congr rfl
      intro c _
      rw [slice_good_conic_fiber,slice_offdiag_card]
      simp [sliceTriples]
    _ = _ := by simp [Finset.sum_boole,mul_comm]

end MathFleet.W23.A401119
