import OMAReductions.R_mo_364725_R2

/-!
# A local sufficient condition for integral acyclic completion

A candidate top simplex with at most two missing boundary faces cannot be the
odd coface supplied by R2 in a maximal incomplete extension. Before applying
that parity argument, a missing codimension-two face can itself be added by a
free expansion: two cofaces through it account for the entire local allowance.
-/
namespace W112.LocalCompletion

open OMA.S_mo_364725 OMA.R_mo_364725_R2

abbrev Face (m : ℕ) := Finset (Fin m)
abbrev Family (m : ℕ) := Finset (Face m)

def absent {m : ℕ} (X : Family m) (n : ℕ) (T : Face m) : Family m :=
  (Finset.univ.filter (fun s : Face m => s.card = n ∧ s ∉ X)).filter (· ⊆ T)

theorem mem_absent {m n : ℕ} {X : Family m} {s T : Face m} :
    s ∈ absent X n T ↔ s.card = n ∧ s ∉ X ∧ s ⊆ T := by
  simp [absent, and_assoc]

private theorem erase_ne {m : ℕ} {T : Face m} {u v : Fin m}
    (hu : u ∈ T) (huv : u ≠ v) : T.erase u ≠ T.erase v := by
  intro h
  have hx : u ∈ T.erase v := Finset.mem_erase.mpr ⟨huv, hu⟩
  rw [← h] at hx
  exact Finset.notMem_erase _ _ hx

private theorem third_in {m n : ℕ} {Y : Family m} {T : Face m}
    (hT : T.card = n + 1) (cap : (absent Y n T).card ≤ 2)
    {u v x : Fin m} (hu : u ∈ T) (hv : v ∈ T) (hx : x ∈ T)
    (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
    (hmu : T.erase u ∉ Y) (hmv : T.erase v ∉ Y) : T.erase x ∈ Y := by
  classical
  by_contra hmx
  have member (w : Fin m) (hw : w ∈ T) (hm : T.erase w ∉ Y) : T.erase w ∈ absent Y n T := by
    apply mem_absent.mpr
    refine ⟨?_, hm, Finset.erase_subset _ _⟩
    rw [Finset.card_erase_of_mem hw, hT]
    omega
  have hsub : ({T.erase u, T.erase v, T.erase x} : Family m) ⊆ absent Y n T := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    · exact member _ hu hmu
    · exact member _ hv hmv
    · exact member _ hx hmx
  have hcount := Finset.card_le_card hsub
  have hc : ({T.erase u, T.erase v, T.erase x} : Family m).card = 3 := by
    simp [erase_ne hu huv, erase_ne hu hux, erase_ne hv hvx]
  omega

private theorem lower_complete {m n : ℕ} {Y : Family m} (hn : 2 ≤ n)
    (hY : IsComplex Y) (hd : HasDim Y n) (ha : Acyclic Y)
    (cap : ∀ T : Face m, T.card = n + 1 → (absent Y n T).card ≤ 2)
    (maximal : ∀ Z : Family m, Y ⊂ Z → IsComplex Z → HasDim Z n → Acyclic Z → False)
    (e : Face m) (he : e.card = n - 1) : e ∈ Y := by
  classical
  by_contra hmiss
  obtain ⟨q, _, hq⟩ := hd.1
  have hroom : n + 1 ≤ m := by simpa [hq] using Finset.card_le_univ q
  have hout : 1 < eᶜ.card := by rw [Finset.card_compl, Fintype.card_fin, he]; omega
  obtain ⟨u, hu', v, hv', huv⟩ := Finset.one_lt_card.mp hout
  have hu := Finset.mem_compl.mp hu'
  have hv := Finset.mem_compl.mp hv'
  let T := insert v (insert u e)
  have hvu : v ∉ insert u e := by simp [huv.symm, hv]
  have hT : T.card = n + 1 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem hvu, Finset.card_insert_of_notMem hu, he]
    omega
  have uT : u ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have vT : v ∈ T := Finset.mem_insert_self _ _
  have eT : e ⊆ T := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have ep : e.Nonempty := Finset.card_pos.mp (by omega)
  have missErase (w : Fin m) (hw : w ∉ e) : T.erase w ∉ Y := by
    intro h
    apply hmiss
    apply hY.2 _ h _ ep
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun ey => hw (ey ▸ hy), eT hy⟩
  have hfacets (x : Fin m) (hx : x ∈ e) : (insert u e).erase x ∈ Y := by
    have hux : u ≠ x := fun g => hu (g ▸ hx)
    have hvx : v ≠ x := fun g => hv (g ▸ hx)
    have htop := third_in hT (cap T hT) uT vT (eT hx) huv hux hvx (missErase _ hu) (missErase _ hv)
    apply hY.2 _ htop
    · exact ⟨u, Finset.mem_erase.mpr ⟨hux, Finset.mem_insert_self _ _⟩⟩
    · intro y hy
      obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
      exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_insert_of_mem hy'⟩
  obtain ⟨bigger, _, _, complex, dim, acyc, _⟩ :=
    expand_free_pair hY hd ha ep hmiss hu (by omega) hfacets
  exact maximal _ bigger complex dim acyc

/-- There is an integral acyclic completion whenever each candidate top face
is missing at most two ridges. No hypothesis on the lower skeleton is needed. -/
theorem extend_of_local_two {m n : ℕ} {X : Family m} (hn : 2 ≤ n)
    (hX : IsComplex X) (hd : HasDim X n) (ha : Acyclic X)
    (bound : ∀ T : Face m, T.card = n + 1 → (absent X n T).card ≤ 2) :
    ∃ Y : Family m, X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y ∧
      ∀ s : Face m, s.card = n → s ∈ Y := by
  classical
  let S := Finset.univ.filter (fun Y : Family m => X ⊆ Y ∧ IsComplex Y ∧ HasDim Y n ∧ Acyclic Y)
  have start : X ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl, hX, hd, ha⟩
  obtain ⟨Y, hy, hmax⟩ := Finset.exists_max_image S Finset.card ⟨X, start⟩
  obtain ⟨hXY, hY, hyd, hya⟩ := (Finset.mem_filter.mp hy).2
  have maximal (Z : Family m) (hs : Y ⊂ Z) (cz : IsComplex Z) (dz : HasDim Z n) (az : Acyclic Z) : False := by
    have hz : Z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hXY.trans (Finset.ssubset_iff_subset_ne.mp hs).1, cz, dz, az⟩
    exact (not_le_of_gt (Finset.card_lt_card hs)) (hmax Z hz)
  have cap (T : Face m) (hT : T.card = n + 1) : (absent Y n T).card ≤ 2 := by
    apply le_trans (Finset.card_le_card ?_) (bound T hT)
    intro s hs
    obtain ⟨hc, hm, hst⟩ := mem_absent.mp hs
    exact mem_absent.mpr ⟨hc, fun hx => hm (hXY hx), hst⟩
  have lower := lower_complete hn hY hyd hya cap maximal
  refine ⟨Y, hXY, hY, hyd, hya, ?_⟩
  intro e he
  by_contra hm
  obtain ⟨T, hT, hodd⟩ := exists_odd_missing_coface hn hya lower he hm
  change Odd (absent Y n T).card at hodd
  obtain ⟨k, hk⟩ := hodd
  have hc := cap T hT
  have hone : (absent Y n T).card = 1 := by omega
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hone
  have hsm : s ∈ absent Y n T := hs ▸ Finset.mem_singleton_self s
  obtain ⟨sc, smiss, st⟩ := mem_absent.mp hsm
  have room : 0 < (T \ s).card := by rw [Finset.card_sdiff_of_subset st, hT, sc]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp room
  obtain ⟨wT, ws⟩ := Finset.mem_sdiff.mp hw
  have other (t : Face m) (sub : t ⊆ insert w s) (tc : t.card = n) (ne : t ≠ s) : t ∈ Y := by
    by_contra htm
    have ht : t ∈ absent Y n T := mem_absent.mpr ⟨tc, htm, sub.trans (Finset.insert_subset wT st)⟩
    exact ne (Finset.mem_singleton.mp (hs ▸ ht))
  obtain ⟨bigger, cz, dz, az, _, _⟩ := expand_missing_ridge hY hyd hya hn sc smiss ws other
  exact maximal _ bigger cz dz az

end W112.LocalCompletion
