import Geometry
import ThreeAux
import DenseTwice

namespace W01MO364725.DenseThree

open OMA.S_mo_364725 W01MO364725.Dense W01MO364725.GeneralExpansion
open W01MO364725.Stopping W01MO364725.DenseParity W01MO364725.ThreeLayers
open W01MO364725.DenseThreeAux

/-- An odd coface of a stopped missing family forces at least three times the
number of vertices outside a ridge, using integral acyclicity to exclude a full star. -/
theorem cost_of_odd {m n : ℕ} {Y : Finset (Finset (Fin m))} {T : Finset (Fin m)}
    (hn : 2 ≤ n) (hu : 2 ≤ m-n) (ha : Acyclic Y)
    (hl : ∀ s : Finset (Fin m), s.card=n-1 → s∈Y)
    (hstop : Stops (missing Y n)) (hT : T.card=n+1)
    (ho : Odd (((missing Y n).filter (· ⊆ T)).card)) :
    3*(m-n) ≤ (missing Y n).card := by
  classical
  let M := missing Y n
  let A := M.filter (· ⊆ T)
  let F := children M n T
  let P := outsidePairs M T
  let W := Tᶜ
  have hcard (s : Finset (Fin m)) (hs : s ∈ M) : s.card=n := (Finset.mem_filter.mp hs).2.1
  have hwc : W.card = m-(n+1) := by simp [W,Finset.card_compl,hT]
  have hwne : W.Nonempty := Finset.card_pos.mp (by omega)
  have htally : A.card + (∑ w ∈ W, (F w).card) + P.card ≤ M.card := layer_tally hn hT hcard
  have hodd : Odd A.card := ho
  have hate : A.card ≠ 1 := by
    intro hone
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
    have hsm : s ∈ A := hs ▸ Finset.mem_singleton_self s
    obtain ⟨hsM,hst⟩ := Finset.mem_filter.mp hsm
    have hsT : 0 < (T \ s).card := by rw [Finset.card_sdiff_of_subset hst,hT,hcard s hsM]; omega
    obtain ⟨w,hw⟩ := Finset.card_pos.mp hsT
    obtain ⟨hwt,hws⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨t,htM,htne,hts⟩ := hstop s hsM w hws
    have htm : t ∈ A := Finset.mem_filter.mpr ⟨htM,hts.trans (Finset.insert_subset hwt hst)⟩
    exact htne (Finset.mem_singleton.mp (hs ▸ htm))
  have hcover (w : Fin m) (hw : w ∈ W) : A.card ≤ 2*(F w).card :=
    cover_count hn hcard hstop (Finset.mem_compl.mp hw) hT
  by_cases hthree : A.card=3
  · let Q := marked A n T
    have hQ : Q.card ≤ 3 := marked_card hn hT hthree
    have hmin (w : Fin m) (hw : w ∈ W) : 2 ≤ (F w).card := by have := hcover w hw; omega
    have hsmall (w : Fin m) (hw : w ∈ W) (hc : (F w).card=2) : F w ⊆ Q := by
      intro r hr
      have hpow := (Finset.mem_filter.mp hr).1
      exact Finset.mem_filter.mpr ⟨hpow, parents_selected hn hcard hstop (Finset.mem_compl.mp hw) hT hthree hc hr⟩
    have hnot (r : Finset (Fin m)) (hr : r ∈ Q) : ¬ ∀ w ∈ W, r ∈ F w := by
      intro hall
      obtain ⟨hpow,hpar⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrt,hrc⟩ := Finset.mem_powersetCard.mp hpow
      obtain ⟨v,hvr,hyes⟩ := no_missing_star hn ha hl hrc (by omega)
      by_cases hvt : v ∈ T
      · have hp : insert v r ∈ parents n T r := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset hvt hrt,
            by rw [Finset.card_insert_of_notMem hvr,hrc]; omega⟩, Finset.subset_insert _ _⟩
        have hmiss : insert v r ∈ M := (Finset.mem_filter.mp (hpar hp)).1
        exact (Finset.mem_filter.mp hmiss).2.2 hyes
      · have hchild := hall v (Finset.mem_compl.mpr hvt)
        have hmiss : insert v r ∈ M := (Finset.mem_filter.mp hchild).2
        exact (Finset.mem_filter.mp hmiss).2.2 hyes
    have hpair (v : Fin m) (hv : v ∈ W) (w : Fin m) (hw : w ∈ W) (hne : F v ≠ F w) : {v,w} ∈ P :=
      unlike_forces_pair hn hT hcard hstop (Finset.mem_compl.mp hv) (Finset.mem_compl.mp hw) hne
    have hcost := pattern_cost W F Q P hwne hQ hmin hsmall hnot hpair
    change 3*(m-n) ≤ M.card
    omega
  · obtain ⟨k,hk⟩ := hodd
    have hfive : 5 ≤ A.card := by omega
    have hlarge (w : Fin m) (hw : w ∈ W) : 3 ≤ (F w).card := by have := hcover w hw; omega
    have hsum : 3*W.card ≤ ∑ w ∈ W, (F w).card := by
      simpa [Nat.nsmul_eq_mul,Nat.mul_comm] using Finset.sum_le_sum hlarge
    change 3*(m-n) ≤ M.card
    omega

/-- The complete ridge extension exists when at most three times the outside-vertex
count of a ridge minus one are missing, in every positive dimension. -/
theorem three_dense_extension {m n : ℕ} {X : Finset (Finset (Fin m))}
    (hn : 0 < n) (hX : IsComplex X) (hd : HasDim X n)
    (hv : ∀ v : Fin m, {v} ∈ X) (ha : Acyclic X)
    (hbound : (missing X n).card ≤ 3 * (m - n) - 1) :
    ∃ Y : Finset (Finset (Fin m)), X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Finset (Fin m), s.card = n → s ∈ Y := by
  classical
  by_cases hdim : n = 1
  · subst n
    refine ⟨X, Finset.Subset.rfl, hX, hd, ha, ?_⟩
    intro s hs
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hs
    exact hv v
  have hn2 : 2 ≤ n := by omega
  by_cases hcase : m - n < 2
  · exact W01MO364725.DenseTwice.twice_dense_extension hn hX hd hv ha (by omega)
  have hu : 2 ≤ m - n := by omega
  let S := Finset.univ.filter (fun Y : Finset (Finset (Fin m)) =>
    X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have hinit : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, hinit⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have hstrict (Z : Finset (Finset (Fin m))) (hs : Y ⊂ Z)
      (hc : IsComplex Z) (hz : HasDim Z n) (haZ : Acyclic Z) : False := by
    have hzS : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXY.trans (Finset.ssubset_iff_subset_ne.mp hs).1, hc, hz, haZ⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hzS)
  have hsub : missing Y n ⊆ missing X n := by
    intro t ht
    obtain ⟨hu, hc, hy⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hu, hc, fun hx => hy (hXY hx)⟩
  have hle := (Finset.card_le_card hsub).trans hbound
  have hlower := lower_face_of_maximal_three hn2 hY hyd hya hle hstrict
  have hstop : Stops (missing Y n) := by
    intro s hs v hvs
    obtain ⟨_, hsc, hsm⟩ := Finset.mem_filter.mp hs
    by_contra hno
    have hother (t : Finset (Fin m)) (hts : t ⊆ insert v s) (htc : t.card = n) (hne : t ≠ s) :
        t ∈ Y := by
      by_contra hmiss
      exact hno ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htc, hmiss⟩, hne, hts⟩
    obtain ⟨hss, hc, hzd, hza, _, _⟩ := expand_missing_ridge hY hyd hya hn2 hsc hsm hvs hother
    exact hstrict _ hss hc hzd hza
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro e he
  by_contra hmiss
  obtain ⟨T, hT, hodd⟩ := exists_odd_missing_coface hn2 hya hlower he hmiss
  have hcost := cost_of_odd hn2 hu hya hlower hstop hT hodd
  omega

end W01MO364725.DenseThree
