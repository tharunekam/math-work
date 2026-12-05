import Mathlib

/-!
# Support of a nonzero binary simplicial coboundary

Every selected ridge inside an enlarged simplex belongs to exactly two of its
facets. An odd facet therefore has another odd neighbor for each outside vertex.
-/

namespace W112

def oddCofaces {m : ℕ} (n : ℕ) (M : Finset (Finset (Fin m))) :
    Finset (Finset (Fin m)) :=
  Finset.univ.filter fun t =>
    t.card = n + 1 ∧ (M.filter (fun s => s ⊆ t)).card % 2 = 1

private theorem cardAsSum {α : Type*} (A : Finset α) (p : α → Prop) [DecidablePred p] :
    (A.filter p).card = ∑ x ∈ A, if p x then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

theorem eraseCofaceIncidences {n m : ℕ} (M : Finset (Finset (Fin m)))
    (hM : ∀ s ∈ M, s.card = n) (U : Finset (Fin m)) (hU : U.card = n + 2) :
    (∑ w ∈ U, (M.filter (fun s => s ⊆ U.erase w)).card) =
      2 * (M.filter (fun s => s ⊆ U)).card := by
  classical
  calc
    _ = ∑ w ∈ U, ∑ s ∈ M, if s ⊆ U.erase w then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro w _
      exact cardAsSum M _
    _ = ∑ s ∈ M, ∑ w ∈ U, if s ⊆ U.erase w then 1 else 0 := Finset.sum_comm
    _ = ∑ s ∈ M, if s ⊆ U then 2 else 0 := by
      apply Finset.sum_congr rfl
      intro s hs
      by_cases hsub : s ⊆ U
      · have hfilter : U.filter (fun w => s ⊆ U.erase w) = U \ s := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro ⟨hw, hi⟩
            exact ⟨hw, fun h => (Finset.mem_erase.mp (hi h)).1 rfl⟩
          · rintro ⟨hw, hws⟩
            refine ⟨hw, ?_⟩
            intro x hx
            refine Finset.mem_erase.mpr ⟨?_, hsub hx⟩
            rintro rfl
            exact hws hx
        rw [← cardAsSum, hfilter, Finset.card_sdiff_of_subset hsub, hU, hM s hs,
          if_pos hsub]; omega
      · rw [if_neg hsub]
        apply Finset.sum_eq_zero
        intro w _
        exact if_neg fun hh => hsub (Finset.Subset.trans hh (Finset.erase_subset w U))
    _ = _ := by
      rw [cardAsSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split <;> simp_all

private theorem oddNeighbor {n m : ℕ} (M : Finset (Finset (Fin m)))
    (hM : ∀ s ∈ M, s.card = n) {t : Finset (Fin m)} (ht : t ∈ oddCofaces n M)
    (w : Fin m) (hw : w ∉ t) :
    ∃ q ∈ oddCofaces n M, w ∈ q ∧ q ⊆ insert w t := by
  classical
  obtain ⟨htc, hto⟩ := (Finset.mem_filter.mp ht).2
  let U := insert w t
  have hwU : w ∈ U := Finset.mem_insert_self _ _
  have hUc : U.card = n + 2 := by simp [U, hw, htc, Nat.add_assoc]
  have heq : U.erase w = t := by simp [U, hw]
  let count := fun v : Fin m => (M.filter (fun s => s ⊆ U.erase v)).card
  have hodd : count w % 2 = 1 := by simpa [count, heq] using hto
  have hex : ∃ v ∈ U.erase w, count v % 2 = 1 := by
    by_contra h
    have hev : 2 ∣ ∑ v ∈ U.erase w, count v := by
      apply Finset.dvd_sum
      intro v hv
      have hne : count v % 2 ≠ 1 := fun h1 => h ⟨v, hv, h1⟩
      omega
    have hsum := Finset.sum_erase_add U count hwU
    have htotal := eraseCofaceIncidences M hM U hUc
    change (∑ v ∈ U, count v) = _ at htotal
    omega
  obtain ⟨v, hv, ho⟩ := hex
  obtain ⟨hvw, hvU⟩ := Finset.mem_erase.mp hv
  refine ⟨U.erase v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ho⟩,
    Finset.mem_erase.mpr ⟨Ne.symm hvw, hwU⟩, Finset.erase_subset _ _⟩
  rw [Finset.card_erase_of_mem hvU, hUc]; omega

theorem oddCofaceCount {n m : ℕ} (M : Finset (Finset (Fin m)))
    (hM : ∀ s ∈ M, s.card = n) (hne : (oddCofaces n M).Nonempty) :
    m - n ≤ (oddCofaces n M).card := by
  classical
  obtain ⟨t, ht⟩ := hne
  have htc := (Finset.mem_filter.mp ht).2.1
  let f (w : Fin m) := if h : w ∉ t then (oddNeighbor M hM ht w h).choose else t
  have hf (w : Fin m) (hw : w ∉ t) :
      f w ∈ oddCofaces n M ∧ w ∈ f w ∧ f w ⊆ insert w t := by
    simpa only [f, dif_pos hw] using (oddNeighbor M hM ht w hw).choose_spec
  have hcard : ((Finset.univ : Finset (Fin m)) \ t).card ≤ ((oddCofaces n M).erase t).card := by
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      have hwt := (Finset.mem_sdiff.mp hw).2
      obtain ⟨h1, h2, _⟩ := hf w hwt
      exact Finset.mem_erase.mpr ⟨fun h => hwt (h ▸ h2), h1⟩
    · intro w hw v hv h
      have hwt := (Finset.mem_sdiff.mp hw).2
      have hvt := (Finset.mem_sdiff.mp hv).2
      have hmem : w ∈ f v := h ▸ (hf w hwt).2.1
      exact (Finset.mem_insert.mp ((hf v hvt).2.2 hmem)).resolve_right hwt
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, htc, Finset.card_erase_of_mem ht] at hcard
  have hpos := Finset.card_pos.mpr ⟨t, ht⟩
  omega

/-- A nonempty odd support outside a prescribed ridge star retains at least
`m - n - 1` top faces. At most one external vertex is lost when coning an
initial odd face to witnesses that avoid the ridge. -/
theorem oddCofaceCountAvoidingRidge {n m : ℕ} (M : Finset (Finset (Fin m)))
    (hM : ∀ s ∈ M, s.card = n) (r : Finset (Fin m))
    (hne : ((oddCofaces n M).filter (fun t => ¬ r ⊆ t)).Nonempty) :
    m - n - 1 ≤ ((oddCofaces n M).filter (fun t => ¬ r ⊆ t)).card := by
  classical
  let good := (oddCofaces n M).filter (fun t => ¬ r ⊆ t)
  obtain ⟨t, ht⟩ := hne
  obtain ⟨htO, hrt⟩ := Finset.mem_filter.mp ht
  obtain ⟨v, hvr, hvt⟩ := Finset.not_subset.mp hrt
  have htc := (Finset.mem_filter.mp htO).2.1
  let f (w : Fin m) := if h : w ∉ t then (oddNeighbor M hM htO w h).choose else t
  have hf (w : Fin m) (hw : w ∉ t) :
      f w ∈ oddCofaces n M ∧ w ∈ f w ∧ f w ⊆ insert w t := by
    simpa only [f, dif_pos hw] using (oddNeighbor M hM htO w hw).choose_spec
  let outside := (Finset.univ : Finset (Fin m)) \ t
  have hvout : v ∈ outside := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvt⟩
  have hcard : (outside.erase v).card ≤ (good.erase t).card := by
    apply Finset.card_le_card_of_injOn f
    · intro w hw
      obtain ⟨hwv, hwout⟩ := Finset.mem_erase.mp hw
      have hwt := (Finset.mem_sdiff.mp hwout).2
      obtain ⟨h1, h2, h3⟩ := hf w hwt
      apply Finset.mem_erase.mpr
      refine ⟨fun h => hwt (h ▸ h2), Finset.mem_filter.mpr ⟨h1, ?_⟩⟩
      intro hsub
      exact hwv ((Finset.mem_insert.mp (h3 (hsub hvr))).resolve_right hvt).symm
    · intro w hw x hx h
      have hwt := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hw).2).2
      have hxt := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hx).2).2
      have hmem : w ∈ f x := h ▸ (hf w hwt).2.1
      exact (Finset.mem_insert.mp ((hf x hxt).2.2 hmem)).resolve_right hwt
  have hoc : outside.card = m - (n + 1) := by
    change ((Finset.univ : Finset (Fin m)) \ t).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, htc]
  have hgood : t ∈ good := ht
  have hpos := Finset.card_pos.mpr ⟨t, hgood⟩
  rw [Finset.card_erase_of_mem hvout, hoc, Finset.card_erase_of_mem hgood] at hcard
  change m - n - 1 ≤ good.card
  omega

/-- An odd coface family of minimum size is the full star of one ridge. -/
theorem oddCofaceMinimumStar {n m : ℕ} (M : Finset (Finset (Fin m)))
    (hM : ∀ s ∈ M, s.card = n) (hk : 2 ≤ m - n)
    (hmin : (oddCofaces n M).card = m - n) :
    ∃ r : Finset (Fin m), r.card = n ∧ oddCofaces n M =
      Finset.univ.filter (fun t => t.card = n + 1 ∧ r ⊆ t) := by
  classical
  have hpos : 0 < (oddCofaces n M).card := by omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
  have htc := (Finset.mem_filter.mp ht).2.1
  have hout : 0 < ((Finset.univ : Finset (Fin m)) \ t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, htc]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hout
  have hwt := (Finset.mem_sdiff.mp hw).2
  obtain ⟨q, hq, hwq, hqsub⟩ := oddNeighbor M hM ht w hwt
  have hqt : q ≠ t := fun h => hwt (h ▸ hwq)
  have hqc := (Finset.mem_filter.mp hq).2.1
  let r := q.erase w
  have hrc : r.card = n := by
    change (q.erase w).card = n
    rw [Finset.card_erase_of_mem hwq, hqc]
    omega
  have hrq : r ⊆ q := Finset.erase_subset _ _
  have hrt : r ⊆ t := by
    intro x hx
    exact (Finset.mem_insert.mp (hqsub (hrq hx))).resolve_left (Finset.mem_erase.mp hx).1
  let O := oddCofaces n M
  let outside := O.filter (fun u => ¬ r ⊆ u)
  have hall (u : Finset (Fin m)) (hu : u ∈ O) : r ⊆ u := by
    by_contra hru
    have hlow := oddCofaceCountAvoidingRidge M hM r
      ⟨u, Finset.mem_filter.mpr ⟨hu, hru⟩⟩
    change m - n - 1 ≤ outside.card at hlow
    have hupper : outside.card ≤ ((O.erase t).erase q).card := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hxo, hrx⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun h => hrx (h.symm ▸ hrq),
        Finset.mem_erase.mpr ⟨fun h => hrx (h.symm ▸ hrt), hxo⟩⟩
    have hq' : q ∈ O.erase t := Finset.mem_erase.mpr ⟨hqt, hq⟩
    rw [Finset.card_erase_of_mem hq', Finset.card_erase_of_mem ht] at hupper
    change (oddCofaces n M).card - 1 - 1 ≥ outside.card at hupper
    omega
  refine ⟨r, hrc, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2.1, hall u hu⟩
  · let extVerts := (Finset.univ : Finset (Fin m)) \ r
    have hsub : Finset.univ.filter (fun t : Finset (Fin m) => t.card = n + 1 ∧ r ⊆ t) ⊆
        extVerts.image (fun v => insert v r) := by
      intro u hu
      obtain ⟨huc, hru⟩ := (Finset.mem_filter.mp hu).2
      have hone : (u \ r).card = 1 := by
        rw [Finset.card_sdiff_of_subset hru, huc, hrc]
        omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hone
      have hvu : v ∈ u \ r := by rw [hv]; exact Finset.mem_singleton_self _
      obtain ⟨hv_u, hv_r⟩ := Finset.mem_sdiff.mp hvu
      apply Finset.mem_image.mpr
      refine ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_r⟩, ?_⟩
      ext x
      constructor
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hxr
        · exact hv_u
        · exact hru hxr
      · intro hxu
        by_cases hxr : x ∈ r
        · exact Finset.mem_insert_of_mem hxr
        · have hxs := Finset.mem_sdiff.mpr ⟨hxu, hxr⟩
          rw [hv, Finset.mem_singleton] at hxs
          exact Finset.mem_insert.mpr (Or.inl hxs)
    calc
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ extVerts.card := Finset.card_image_le
      _ = _ := by
        change ((Finset.univ : Finset (Fin m)) \ r).card = (oddCofaces n M).card
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hrc, hmin]

namespace BoundaryCut

abbrev Family (m : ℕ) := Finset (Finset (Fin m))

/-- The physical ridges that meet an odd number of a selected set of top simplices. -/
def oddRidges {m : ℕ} (d : ℕ) (A : Family m) : Family m :=
  Finset.univ.filter fun r => r.card = d ∧ (A.filter (fun t => r ⊆ t)).card % 2 = 1

private def dual {m : ℕ} (A : Family m) : Family m := A.image (fun s => sᶜ)

@[simp] private theorem mem_dual {m : ℕ} {A : Family m} {s : Finset (Fin m)} :
    s ∈ dual A ↔ sᶜ ∈ A := by
  constructor
  · intro h
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
    simpa using hv
  · intro h
    exact Finset.mem_image.mpr ⟨sᶜ, h, compl_compl _⟩

@[simp] private theorem card_dual {m : ℕ} (A : Family m) : (dual A).card = A.card := by
  exact Finset.card_image_of_injective _ (fun _ _ h => compl_injective h)

private theorem reverse_subset {m : ℕ} (a b : Finset (Fin m)) : aᶜ ⊆ bᶜ ↔ b ⊆ a := by
  constructor
  · intro h x hx
    by_contra hnot
    exact (Finset.mem_compl.mp (h (Finset.mem_compl.mpr hnot))) hx
  · intro h x hx
    exact Finset.mem_compl.mpr (fun hb => (Finset.mem_compl.mp hx) (h hb))

private theorem count_dual {m : ℕ} (A : Family m) (t : Finset (Fin m)) :
    ((dual A).filter (fun s => s ⊆ tᶜ)).card = (A.filter (fun s => t ⊆ s)).card := by
  have e : (dual A).filter (fun s => s ⊆ tᶜ) = dual (A.filter (fun s => t ⊆ s)) := by
    ext s
    simp only [Finset.mem_filter, mem_dual]
    have h := reverse_subset sᶜ t
    simpa only [compl_compl] using and_congr_right (fun _ : sᶜ ∈ A => h)
  rw [e, card_dual]

private theorem cardinal_complement {m : ℕ} (s : Finset (Fin m)) :
    sᶜ.card = m - s.card := by simp [Finset.card_compl]

private theorem dual_boundary {m d n : ℕ} (hm : m = n+d+1) (A : Family m) :
    dual (oddRidges d A) = oddCofaces n (dual A) := by
  ext s
  rw [mem_dual]
  simp only [oddRidges, oddCofaces, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcount := count_dual A sᶜ
  rw [compl_compl] at hcount
  rw [hcount, cardinal_complement]
  have hs := Finset.card_le_card (Finset.subset_univ s)
  simp only [Finset.card_univ, Fintype.card_fin] at hs
  exact and_congr_left (fun _ => by omega)

/-- Any nonempty odd boundary of a homogeneous top-facet family uses at
least as many physical ridges as a single top simplex has vertices. -/
theorem oddRidgeCount {m d : ℕ} (hm : d+1 ≤ m) (A : Family m)
    (hA : ∀ s ∈ A, s.card = d+1) (hn : (oddRidges d A).Nonempty) :
    d+1 ≤ (oddRidges d A).card := by
  let n := m-(d+1)
  have hmn : m = n+d+1 := by dsimp [n]; omega
  have homogeneous (s : Finset (Fin m)) (hs : s ∈ dual A) : s.card = n := by
    have hg := hA sᶜ (mem_dual.mp hs)
    rw [cardinal_complement] at hg
    dsimp [n]
    omega
  have hc : (oddCofaces n (dual A)).card = (oddRidges d A).card := by
    rw [← dual_boundary hmn, card_dual]
  have hpos := Finset.card_pos.mpr hn
  have hex : (oddCofaces n (dual A)).Nonempty := Finset.card_pos.mp (hc ▸ hpos)
  have hbound := oddCofaceCount (dual A) homogeneous hex
  omega

/-- The minimum simplicial cycle support works over every coefficient field.
It uses only a vanishing boundary sum, locality, and nonzero contributions on
each actual facet of every supporting simplex. -/
theorem cycleSupportLowerBound {m d : ℕ} {K : Type*} [AddCommMonoid K]
    (A : Family m) (hd : ∀ r ∈ A, r.card = d) (hn : A.Nonempty)
    (term : Finset (Fin m) → Finset (Fin m) → K)
    (closed : ∀ f, ∑ r ∈ A, term f r = 0)
    (locality : ∀ f r, r ∈ A → term f r ≠ 0 → f ⊆ r)
    (incident : ∀ r ∈ A, ∀ v ∈ r, term (r.erase v) r ≠ 0) :
    d+1 ≤ A.card := by
  classical
  obtain ⟨r, hr⟩ := hn
  have partner (v : Fin m) (hv : v ∈ r) :
      ∃ s ∈ A.erase r, r.erase v ⊆ s ∧ v ∉ s := by
    let f := r.erase v
    have find : ∃ s ∈ A.erase r, term f s ≠ 0 := by
      by_contra h
      have hz : ∑ s ∈ A.erase r, term f s = 0 := by
        apply Finset.sum_eq_zero
        intro s hs
        by_contra hne
        exact h ⟨s, hs, hne⟩
      have heq := Finset.sum_erase_add A (term f) hr
      rw [hz, zero_add, closed f] at heq
      exact incident r hr v hv heq
    obtain ⟨s, hs, hterm⟩ := find
    obtain ⟨hne, hsa⟩ := Finset.mem_erase.mp hs
    have sub := locality f s hsa hterm
    refine ⟨s, hs, sub, ?_⟩
    intro hvs
    have hrs : r ⊆ s := by
      intro w hw
      by_cases h : w = v
      · exact h ▸ hvs
      · exact sub (Finset.mem_erase.mpr ⟨h, hw⟩)
    have he := Finset.eq_of_subset_of_card_le hrs (by rw [hd s hsa, hd r hr])
    exact hne he.symm
  let pick (v : Fin m) := if h : v ∈ r then (partner v h).choose else r
  have hp (v : Fin m) (hv : v ∈ r) :
      pick v ∈ A.erase r ∧ r.erase v ⊆ pick v ∧ v ∉ pick v := by
    simpa only [pick, dif_pos hv] using (partner v hv).choose_spec
  have hcard : r.card ≤ (A.erase r).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro v hv
      exact (hp v hv).1
    · intro v hv w hw heq
      by_contra h
      have hmem : v ∈ pick w := (hp w hw).2.1 (Finset.mem_erase.mpr ⟨h, hv⟩)
      exact (hp v hv).2.2 (heq ▸ hmem)
  rw [hd r hr, Finset.card_erase_of_mem hr] at hcard
  have hpos := Finset.card_pos.mpr ⟨r, hr⟩
  omega

/-- A marked ridge has an individually private top coface as long as the
number of marked ridges is at most the number of vertices outside it. -/
theorem exists_private_coface {m n : ℕ} (R : Family m)
    (degree : ∀ s ∈ R, s.card = n) (budget : R.card ≤ m-n)
    {r : Finset (Fin m)} (hr : r ∈ R) :
    ∃ a : Fin m, a ∉ r ∧ ∀ s ∈ R, s ⊆ insert a r → s = r := by
  classical
  have outside_other (s : ↥(R.erase r)) : ((s : Finset (Fin m)) \ r).Nonempty := by
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp s.property
    have hn : ¬ (s : Finset (Fin m)) ⊆ r := by
      intro sub
      exact hne (Finset.eq_of_subset_of_card_le sub (by rw [degree r hr, degree s hs]))
    obtain ⟨v, hv, hvr⟩ := Finset.not_subset.mp hn
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvr⟩⟩
  let witness (s : ↥(R.erase r)) : Fin m := (outside_other s).choose
  let bad := Finset.univ.image witness
  let outside := (Finset.univ : Finset (Fin m)) \ r
  have hbad : bad.card ≤ (R.erase r).card := by
    calc
      _ ≤ (Finset.univ : Finset ↥(R.erase r)).card := Finset.card_image_le
      _ = _ := by simp
  have hout : outside.card = m-n := by
    rw [show outside = Finset.univ \ r from rfl,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, degree r hr]
  have hnot : ¬ outside ⊆ bad := by
    intro sub
    have le := Finset.card_le_card sub
    have pos := Finset.card_pos.mpr ⟨r, hr⟩
    rw [Finset.card_erase_of_mem hr] at hbad
    omega
  obtain ⟨a, ha, hmiss⟩ := Finset.not_subset.mp hnot
  refine ⟨a, (Finset.mem_sdiff.mp ha).2, ?_⟩
  intro s hs sub
  by_contra hsr
  let t : ↥(R.erase r) := ⟨s, Finset.mem_erase.mpr ⟨hsr, hs⟩⟩
  have hchosen : witness t ∈ (s \ r) := (outside_other t).choose_spec
  obtain ⟨hm, houtside⟩ := Finset.mem_sdiff.mp hchosen
  have eq : witness t = a := (Finset.mem_insert.mp (sub hm)).resolve_right houtside
  exact hmiss (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, eq⟩)

end BoundaryCut

end W112
