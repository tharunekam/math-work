import BackwardPadding
import RankLifts

namespace TableauFleet

/-- A grid records an actual permutation of precisely the labels on s. -/
def PackedRanks (s : Finset Cell) (rank : HCGrid) : Prop :=
  ∃ L : Labeling s, paddedRank s L = rank

theorem paddedRank_inj (s : Finset Cell) : Function.Injective (paddedRank s) := by
  intro L K he
  apply Equiv.ext
  intro c
  have ranks : ((L c).val : ℤ) + 1 = ((K c).val : ℤ) + 1 := by
    simpa only [paddedRank, dif_pos c.property] using congrFun he c.val
  have same : ((L c).val : ℤ) = ((K c).val : ℤ) := add_right_cancel ranks
  exact Fin.ext (by exact_mod_cast same)

theorem packed_swap {s : Finset Cell} {rank : HCGrid} (hr : PackedRanks s rank)
    (a b : Cell) (ha : a ∈ s) (hb : b ∈ s) :
    PackedRanks s (swapEntries a b rank) := by
  obtain ⟨L, rfl⟩ := hr
  exact ⟨(Equiv.swap (⟨a,ha⟩ : ↥s) ⟨b,hb⟩).trans L,
    paddedRank_swap s L ⟨a,ha⟩ ⟨b,hb⟩⟩

theorem npsForwardWalk_packed (s : Finset Cell) (fuel : ℕ) (r : HCGrid) (p : Cell)
    (hp : p ∈ s) (hr : PackedRanks s r) : PackedRanks s (npsForwardWalk s fuel r p).1 := by
  induction fuel generalizing r p with
  | zero => exact hr
  | succ fuel ih =>
    obtain ⟨L, rfl⟩ := hr
    let ranks := paddedRank s L
    let fine := scaledRank ranks
    have choice := hcForwardChoice_coarse s p ranks fine
      (by decide : 2*(0:ℤ)+1 < 3) (by decide) (paddedRank_injective s L) (scaledRank_bands ranks)
    change PackedRanks s (npsForwardWalk s (fuel+1) ranks p).1
    rw [npsForwardWalk]
    cases h : npsForwardChoice (ranks p) (hcRead s ranks (hcRight p)) (hcRead s ranks (hcDown p)) with
    | stop => exact ⟨L, rfl⟩
    | right =>
      have hn := forwardChoice_right_mem s fine p (choice.trans h)
      exact ih _ _ hn (packed_swap ⟨L,rfl⟩ _ _ hp hn)
    | down =>
      have hn := forwardChoice_down_mem s fine p (choice.trans h)
      exact ih _ _ hn (packed_swap ⟨L,rfl⟩ _ _ hp hn)

theorem npsInsert_packed (s : Finset Cell) (st : HCGrid × HCGrid) (p : Cell)
    (hp : p ∈ s) (hr : PackedRanks s st.1) : PackedRanks s (npsInsert s st p).1 := by
  have h := npsForwardWalk_packed s (hcFuel s) st.1 p hp hr
  unfold npsInsert
  cases walk : npsForwardWalk s (hcFuel s) st.1 p with
  | mk grid endpoint => simpa only [walk] using h

theorem npsInsert_fold_packed (s : Finset Cell) (pivots : List Cell) (st : HCGrid × HCGrid)
    (hm : ∀ p ∈ pivots, p ∈ s) (hr : PackedRanks s st.1) :
    PackedRanks s (pivots.foldl (npsInsert s) st).1 := by
  induction pivots generalizing st with
  | nil => exact hr
  | cons p ps ih =>
    exact ih _ (fun c hc => hm c (List.mem_cons_of_mem _ hc))
      (npsInsert_packed s st p (hm p (by simp)) hr)

theorem npsForward_packed (s : Finset Cell) (r : HCGrid) (hr : PackedRanks s r) :
    PackedRanks s (npsForward s r).1 :=
  npsInsert_fold_packed s (hcColumnOrder s).reverse (r,fun _ => 0)
    (fun _ hp => hcColumnOrder_mem.mp (List.mem_reverse.mp hp)) hr

theorem npsUndoPath_packed (s : Finset Cell) :
    ∀ (p : List Cell) (r : HCGrid), (∀ c ∈ p, c ∈ s) → PackedRanks s r →
      PackedRanks s (npsUndoPath p r)
  | [], _, _, hr => hr
  | [_], _, _, hr => hr
  | c :: b :: tail, r, h, hr =>
    npsUndoPath_packed s (b :: tail) (swapEntries b c r)
      (fun i hi => h i (List.mem_cons_of_mem _ hi))
      (packed_swap hr b c (h b (by simp)) (h c (by simp)))

theorem npsExtract_packed (s : Finset Cell) (st out : HCGrid × HCGrid) (p : Cell)
    (hr : PackedRanks s st.1) (ok : npsExtract s st p = some out) : PackedRanks s out.1 := by
  cases hp : hcPickPath s (scaledRank st.1) st.2 p with
  | none => simp [npsExtract, hp] at ok
  | some path =>
    cases hh : path.head? with
    | none => simp [npsExtract, hp, hh] at ok
    | some last =>
      simp [npsExtract, hp, hh] at ok
      subst out
      exact npsUndoPath_packed s path st.1 (hcPickPath_supported s _ _ _ _ hp).1 hr

theorem npsExtract_fold_packed (s : Finset Cell) (pivots : List Cell) (st out : HCGrid × HCGrid)
    (hr : PackedRanks s st.1) (ok : pivots.foldlM (npsExtract s) st = some out) :
    PackedRanks s out.1 := by
  induction pivots generalizing st with
  | nil =>
    have he : st = out := Option.some.inj ok
    exact he ▸ hr
  | cons p ps ih =>
    cases h : npsExtract s st p with
    | none => simp [List.foldlM, h] at ok
    | some u =>
      exact ih u (npsExtract_packed s st u p hr h) (by simpa [List.foldlM, h] using ok)

end TableauFleet
