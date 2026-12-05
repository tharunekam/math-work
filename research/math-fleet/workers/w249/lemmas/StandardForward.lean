import StandardBackPaths
import HookContentForwardOrder

namespace TableauFleet

/-- Ordinary insertion records the same hook offset when a slide ends at the
same cell, independently of the values stored in the moving tableau. -/
def npsInsert (s : Finset Cell) (state : HCGrid × HCGrid) (pivot : Cell) :
    HCGrid × HCGrid :=
  let (t, last) := npsForwardWalk s (hcFuel s) state.1 pivot
  (t, fun c => if c.2 = pivot.2 then
       hcRecord pivot.1 last.1 ((last.2 : ℤ) - pivot.2) (fun i => state.2 (i, pivot.2)) c.1
     else state.2 c)

def npsForward (s : Finset Cell) (rank : HCGrid) : HCGrid × HCGrid :=
  (hcColumnOrder s).reverse.foldl (npsInsert s) (rank, fun _ => 0)

theorem npsInsert_bands (s : Finset Cell) (pivot : Cell)
    (rankState fineState : HCGrid × HCGrid) {M D : ℤ}
    (hm : 2 * (D + (hcFuel s : ℕ)) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rankState.1) (hh : rankState.2 = fineState.2)
    (hb : ∀ i, InBand M D (rankState.1 i) (fineState.1 i)) :
    (npsInsert s rankState pivot).2 = (hcInsert s fineState pivot).2 ∧
    Function.Injective (npsInsert s rankState pivot).1 ∧
    ∀ i, InBand M (D + (hcFuel s : ℕ))
      ((npsInsert s rankState pivot).1 i) ((hcInsert s fineState pivot).1 i) := by
  have h := npsForwardWalk_bands s (hcFuel s) pivot rankState.1 fineState.1 hm hd hi hb
  unfold npsInsert hcInsert
  rcases hp : npsForwardWalk s (hcFuel s) rankState.1 pivot with ⟨r, p⟩
  rcases hq : hcForwardWalk s (hcFuel s) fineState.1 pivot with ⟨f, q⟩
  rw [hp, hq] at h
  obtain ⟨he, hinj, hb'⟩ := h
  change q = p at he
  subst q
  exact ⟨by simp only [hh], hinj, hb'⟩

/-- Run an arbitrary list of insertions. The maximal accumulated disturbance
is one per edge and at most the walk fuel per insertion. -/
theorem npsInsert_fold_bands (s : Finset Cell) (pivots : List Cell)
    (rankState fineState : HCGrid × HCGrid) {M D : ℤ}
    (hm : 2 * (D + (hcFuel s : ℤ) * (pivots.length : ℤ)) + 1 < M)
    (hd : 0 ≤ D) (hi : Function.Injective rankState.1) (hh : rankState.2 = fineState.2)
    (hb : ∀ i, InBand M D (rankState.1 i) (fineState.1 i)) :
    (pivots.foldl (npsInsert s) rankState).2 = (pivots.foldl (hcInsert s) fineState).2 ∧
    Function.Injective (pivots.foldl (npsInsert s) rankState).1 ∧
    ∀ i, InBand M (D + (hcFuel s : ℤ) * (pivots.length : ℤ))
      ((pivots.foldl (npsInsert s) rankState).1 i) ((pivots.foldl (hcInsert s) fineState).1 i) := by
  induction pivots generalizing rankState fineState D with
  | nil => simpa using And.intro hh (And.intro hi hb)
  | cons p ps ih =>
    have hstep : 2 * (D + (hcFuel s : ℤ)) + 1 < M := by
      have hz : 0 ≤ (hcFuel s : ℤ) * (ps.length : ℤ) := by positivity
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one] at hm
      omega
    obtain ⟨hooks, inj, bands⟩ := npsInsert_bands s p rankState fineState hstep hd hi hh hb
    have step :
        D + (hcFuel s : ℤ) * ((p :: ps).length : ℤ) =
        (D + (hcFuel s : ℤ)) + (hcFuel s : ℤ) * (ps.length : ℤ) := by
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      ring
    rw [step] at hm ⊢
    exact ih (npsInsert s rankState p) (hcInsert s fineState p)
      (D := D + (hcFuel s : ℤ)) hm (by positivity) inj hooks bands

theorem hcColumnOrder_length (s : Finset Cell) : (hcColumnOrder s).length = s.card := by
  have nd : (hcColumnOrder s).Nodup := (hcColumnOrder_pairwise s).imp (by
    intro a b h eq
    subst b
    exact (hcBefore_asymm h) h)
  have elems : (hcColumnOrder s).toFinset = s := by
    ext c
    simpa only [List.mem_toFinset] using (hcColumnOrder_mem (s := s) (c := c))
  rw [← List.toFinset_card_of_nodup nd, elems]

/-- The whole bounded forward algorithm produces exactly the ordinary hook
record and moves every entry by at most the number of cells times the walk fuel. -/
theorem npsForward_bands (s : Finset Cell) (rank fine : HCGrid) {M D : ℤ}
    (hm : 2 * (D + (hcFuel s : ℤ) * s.card) + 1 < M) (hd : 0 ≤ D)
    (hi : Function.Injective rank) (hb : ∀ i, InBand M D (rank i) (fine i)) :
    (npsForward s rank).2 = (hcForward s fine).2 ∧
    Function.Injective (npsForward s rank).1 ∧
    ∀ i, InBand M (D + (hcFuel s : ℤ) * s.card)
      ((npsForward s rank).1 i) ((hcForward s fine).1 i) := by
  have hm' :
      2 * (D + (hcFuel s : ℤ) * ((hcColumnOrder s).reverse.length : ℤ)) + 1 < M := by
    simpa [hcColumnOrder_length] using hm
  simpa [npsForward, hcForward, hcColumnOrder_length] using
    npsInsert_fold_bands s (hcColumnOrder s).reverse (rank, fun _ => 0) (fine, fun _ => 0)
      hm' hd hi rfl hb

end TableauFleet
