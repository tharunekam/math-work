import Dense
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace W01MO364725.Stopping

/-- Every one-vertex enlargement of a selected face contains a second selected face. -/
def Stops {m : ℕ} (M : Finset (Finset (Fin m))) : Prop :=
  ∀ s ∈ M, ∀ v : Fin m, v ∉ s → ∃ t ∈ M, t ≠ s ∧ t ⊆ insert v s

/-- There are at most two intermediate faces in a Boolean interval of rank two. -/
theorem at_most_two_between {m n : ℕ} {T r : Finset (Fin m)}
    {A : Finset (Finset (Fin m))} (hT : T.card = n + 1) (hr : r.card + 1 = n)
    (hrt : r ⊆ T) (hA : ∀ s ∈ A, r ⊆ s ∧ s ⊆ T ∧ s.card = n) :
    A.card ≤ 2 := by
  classical
  have hsub : A ⊆ (T \ r).image (fun x => T.erase x) := by
    intro s hs
    obtain ⟨hrs, hst, hsc⟩ := hA s hs
    have hdiff : (T \ s).card = 1 := by rw [Finset.card_sdiff_of_subset hst, hT, hsc]; omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (T \ s).card by omega)
    obtain ⟨hxt, hxs⟩ := Finset.mem_sdiff.mp hx
    refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hxt, fun h => hxs (hrs h)⟩, ?_⟩
    apply Eq.symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact Finset.mem_erase.mpr ⟨fun eq => hxs (eq ▸ hy), hst hy⟩
    · rw [Finset.card_erase_of_mem hxt, hT, hsc]; omega
  have bound := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sdiff_of_subset hrt, hT] at bound
  omega

/-- Three selected facets of a coface force at least two further faces for every
outside vertex when the family is stopped. -/
theorem large_of_three {m n : ℕ} {M : Finset (Finset (Fin m))}
    {T : Finset (Fin m)} (hcard : ∀ t ∈ M, t.card = n)
    (hstop : Stops M) (hT : T.card = n + 1)
    (hthree : 3 ≤ (M.filter (· ⊆ T)).card) :
    3 + 2 * (m - (n + 1)) ≤ M.card := by
  classical
  let A := M.filter (· ⊆ T)
  let V (w : Fin m) := M.filter (fun t => w ∈ t ∧ t ⊆ insert w T)
  have htwo (w : Fin m) (hw : w ∉ T) : 2 ≤ (V w).card := by
    have witness (s : Finset (Fin m)) (hs : s ∈ A) :
        ∃ t ∈ V w, t.erase w ⊆ s := by
      obtain ⟨hsm, hst⟩ := Finset.mem_filter.mp hs
      have hws : w ∉ s := fun h => hw (hst h)
      obtain ⟨t, htm, htne, hts⟩ := hstop s hsm w hws
      have hwt : w ∈ t := by
        by_contra hno
        apply htne
        apply Finset.eq_of_subset_of_card_le _ ((hcard s hsm).trans (hcard t htm).symm).le
        intro x hx
        exact (Finset.mem_insert.mp (hts hx)).resolve_left (fun eq => hno (eq ▸ hx))
      refine ⟨t, Finset.mem_filter.mpr ⟨htm, hwt, hts.trans (Finset.insert_subset_insert w hst)⟩, ?_⟩
      intro x hx
      exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
    by_contra hnot
    have hone : (V w).card ≤ 1 := by omega
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < A.card by change 0 < (M.filter (· ⊆ T)).card; omega)
    obtain ⟨t, ht, _⟩ := witness s hs
    obtain ⟨htm, hwt, hts⟩ := Finset.mem_filter.mp ht
    have hrt : t.erase w ⊆ T := by
      intro x hx
      exact (Finset.mem_insert.mp (hts (Finset.mem_of_mem_erase hx))).resolve_left (Finset.ne_of_mem_erase hx)
    have hpos := Finset.card_pos.mpr (show t.Nonempty from ⟨w, hwt⟩)
    have hrc : (t.erase w).card + 1 = n := by rw [Finset.card_erase_of_mem hwt, ←hcard t htm]; omega
    have hsmall : A.card ≤ 2 := at_most_two_between hT hrc hrt (by
      intro z hz
      obtain ⟨t', ht', hrz⟩ := witness z hz
      have heq := (Finset.card_le_one.mp hone) t ht t' ht'
      obtain ⟨hzm, hzt⟩ := Finset.mem_filter.mp hz
      exact ⟨heq ▸ hrz, hzt, hcard z hzm⟩)
    change 3 ≤ A.card at hthree
    omega
  have hpair : (↑(Tᶜ) : Set (Fin m)).PairwiseDisjoint V := by
    intro v hv w hw hvw
    apply Finset.disjoint_left.mpr
    intro t htv htw
    have hvs := (Finset.mem_filter.mp htv).2.1
    have hsub := (Finset.mem_filter.mp htw).2.2
    exact (Finset.mem_insert.mp (hsub hvs)).elim hvw (Finset.mem_compl.mp hv)
  let B := Tᶜ.biUnion V
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro t hta htb
    obtain ⟨w, hw, ht⟩ := Finset.mem_biUnion.mp htb
    exact Finset.mem_compl.mp hw ((Finset.mem_filter.mp hta).2 (Finset.mem_filter.mp ht).2.1)
  have hun : A ∪ B ⊆ M := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · exact (Finset.mem_filter.mp ht).1
    · obtain ⟨_, _, h⟩ := Finset.mem_biUnion.mp ht
      exact (Finset.mem_filter.mp h).1
  have htally : A.card + B.card ≤ M.card := by
    simpa [Finset.card_union_of_disjoint hdis] using Finset.card_le_card hun
  have hsum : (∑ _w ∈ Tᶜ, (2 : ℕ)) ≤ ∑ w ∈ Tᶜ, (V w).card :=
    Finset.sum_le_sum (fun w hw => htwo w (Finset.mem_compl.mp hw))
  rw [←Finset.card_biUnion hpair] at hsum
  change _ ≤ B.card at hsum
  simp only [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_compl, Fintype.card_fin, hT] at hsum
  change 3 ≤ A.card at hthree
  omega

/-- A sparse stopping family has even incidence at every coface. -/
theorem even_incidence {m n : ℕ} {M : Finset (Finset (Fin m))}
    (hcard : ∀ t ∈ M, t.card = n) (hstop : Stops M)
    (hbound : M.card ≤ 2 * (m - n)) {T : Finset (Fin m)}
    (hT : T.card = n + 1) : ¬ Odd (M.filter (· ⊆ T)).card := by
  classical
  let A := M.filter (· ⊆ T)
  have hle : n + 1 ≤ m := by simpa [hT] using Finset.card_le_univ T
  have htwo : A.card ≤ 2 := by
    by_contra h
    have hlarge := large_of_three hcard hstop hT (show 3 ≤ A.card by omega)
    omega
  rintro ⟨k, hk⟩
  change A.card = _ at hk
  have hone : A.card = 1 := by omega
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hone
  have hem : e ∈ A := he ▸ Finset.mem_singleton_self e
  obtain ⟨heM, heT⟩ := Finset.mem_filter.mp hem
  have hc := hcard e heM
  have hd : (T \ e).card = 1 := by rw [Finset.card_sdiff_of_subset heT, hT, hc]; omega
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (show 0 < (T \ e).card by omega)
  obtain ⟨hvt, hve⟩ := Finset.mem_sdiff.mp hv
  obtain ⟨f, hfM, hfe, hfs⟩ := hstop e heM v hve
  have hfa : f ∈ A := Finset.mem_filter.mpr ⟨hfM, hfs.trans (Finset.insert_subset hvt heT)⟩
  exact hfe (Finset.mem_singleton.mp (he ▸ hfa))

end W01MO364725.Stopping
