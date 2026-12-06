import DualPrismMask

/-! Empty square faces in a four-dimensional coordinate facet. Finite axes and
vertices are labelled in the order of the two-slab five-cube certificate. -/

namespace MathFleet.W58.FourFacetGeometry

open DualPrismCertificate DualPrismGraph DualPrismMask

def star (v : Fin 24 → Bool) (u : Fin 8) : Finset (Fin 24) :=
  Finset.univ.filter fun f => meets u.val (dual f) = true ∧ v f = true

def corner (v : Fin 24 → Bool) (x : Fin 16) : Finset (Fin 24) :=
  Finset.univ.filter fun f =>
    (fixedAt x.val (dual f).1 && fixedAt x.val (dual f).2) = true ∧ v f = true

def onBoundary (f : Fin 24) (e : Fin 32) : Bool :=
  let z := DualPrismMask.base e
  fixedAt z.1 (dual f).1 && fixedAt z.1 (dual f).2 && movesIn z.2 (dual f)

/-- The three restrictions obeyed by any actual family of empty faces in the
0/1/3-square setting with at most two empty faces through each vertex. -/
structure Valid (v : Fin 24 → Bool) : Prop where
  evenStar : ∀ u : Fin 8, Even (star v u).card
  cornerCap : ∀ x : Fin 16, (corner v x).card ≤ 2
  boundaryClosed : ∀ f : Fin 24, (∀ e : Fin 32, onBoundary f e = true →
    ∃ g : Fin 24, v g = true ∧ onBoundary g e = true) → v f = true

private def flag (w : Nat) (f : Fin 24) : Bool := w.testBit f.val

private def Fits (v : Fin 24 → Bool) (n w : Nat) : Prop :=
  ∀ f : Fin 24, flag w f = (decide (f.val < n) && v f)

private def nextWord (n w : Nat) (b : Bool) : Nat := if b then w ||| 2^n else w

private theorem fits_next {v : Fin 24 → Bool} {n w : Nat}
    (hn : n < 24) (hw : Fits v n w) :
    Fits v (n+1) (nextWord n w (v ⟨n, hn⟩)) := by
  intro f
  have old := hw f
  change w.testBit f.val = _ at old
  by_cases he : n = f.val
  · have hf : (⟨n, hn⟩ : Fin 24) = f := Fin.ext he
    have hlt : ¬ f.val < n := by omega
    have hnext : f.val < n+1 := by omega
    cases hb : v f <;> simp [flag, nextWord, hf, hb, old, hlt, hnext, Nat.testBit_two_pow, he]
  · have same : (f.val < n+1) ↔ f.val < n := by omega
    cases hb : v ⟨n,hn⟩ <;> simp [flag, nextWord, hb, old, Nat.testBit_two_pow, he, same]

private def guard (n w : Nat) : Bool :=
  decide ((∀ x : Fin 16, (corner (flag w) x).card ≤ 2) ∧
    ∀ u : Fin 8, (∀ f : Fin 24, meets u.val (dual f) = true → f.val < n) →
      Even (star (flag w) u).card)

private theorem guard_valid {v : Fin 24 → Bool} (hv : Valid v) {n w : Nat}
    (hw : Fits v n w) : guard n w = true := by
  apply decide_eq_true
  constructor
  · intro x
    apply (Finset.card_le_card ?_).trans (hv.cornerCap x)
    intro f hf
    obtain ⟨hc, hmark⟩ := (Finset.mem_filter.mp hf).2
    have hm : v f = true := (Bool.and_eq_true_iff.mp ((hw f).symm.trans hmark)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hm⟩
  · intro u hk
    have eqStar : star (flag w) u = star v u := by
      ext f
      by_cases hm : meets u.val (dual f) = true
      · have he : flag w f = v f := by simpa [hk f hm] using hw f
        simp [star, hm, he]
      · simp [star, hm]
    rw [eqStar]
    exact hv.evenStar u

private def terminal (w : Nat) : Bool :=
  decide ((∀ f : Fin 24, (∀ e : Fin 32, onBoundary f e = true →
    ∃ g : Fin 24, flag w g = true ∧ onBoundary g e = true) → flag w f = true) ∧
    ¬ ∃ i : Fin 4, ∀ f : Fin 24, flag w f = true → movesIn i.val (dual f) = true)

private def search : Nat → Nat → Nat → Bool
  | 0, n, w => guard n w && terminal w
  | k+1, n, w => guard n w &&
      (search k (n+1) w || search k (n+1) (w ||| 2^n))

private theorem search_of_counterexample {v : Fin 24 → Bool} (hv : Valid v)
    (hbad : ¬ ∃ i : Fin 4, ∀ f : Fin 24, v f = true → movesIn i.val (dual f) = true)
    (k n w : Nat) (hd : n+k=24) (hw : Fits v n w) :
    search k n w = true := by
  induction k generalizing n w with
  | zero =>
    have hn : n = 24 := by omega
    have he : flag w = v := by
      funext f
      have hf : f.val < n := by omega
      simpa [hf] using hw f
    rw [search, guard_valid hv hw, Bool.true_and]
    unfold terminal
    rw [he]
    exact decide_eq_true ⟨hv.boundaryClosed, hbad⟩
  | succ k ih =>
    have hn : n < 24 := by omega
    have hk := fits_next hn hw
    rw [search, guard_valid hv hw, Bool.true_and]
    cases hb : v ⟨n,hn⟩ with
    | false =>
      have ha : Fits v (n+1) w := by simpa [nextWord, hb] using hk
      exact Bool.or_eq_true_iff.mpr (Or.inl (ih (n+1) w (by omega) ha))
    | true =>
      have ha : Fits v (n+1) (w ||| 2^n) := by simpa [nextWord, hb] using hk
      exact Bool.or_eq_true_iff.mpr (Or.inr (ih (n+1) (w ||| 2^n) (by omega) ha))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem finite_exclusion : search 24 0 0 = false := by decide +kernel

theorem common_axis (v : Fin 24 → Bool) (hv : Valid v) :
    ∃ i : Fin 4, ∀ f : Fin 24, v f = true → movesIn i.val (dual f) = true := by
  by_contra h
  have hw : Fits v 0 0 := by intro f; simp [flag]
  have ht := search_of_counterexample hv h 24 0 0 (by decide) hw
  rw [finite_exclusion] at ht
  contradiction

#print axioms common_axis

end MathFleet.W58.FourFacetGeometry
