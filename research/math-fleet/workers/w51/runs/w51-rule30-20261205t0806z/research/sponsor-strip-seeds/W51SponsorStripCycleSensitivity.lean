import W51SponsorStripSeedTest

/-! The sponsor's iterated strip certificate read on a deterministic causal
cone. An eventually repeating singleton-center word must retain dependence
on the initial right strip after arbitrarily many complete periods. -/
namespace W51.SponsorStripCycleSensitivity

open Ruliology.CellularAutomata
open Rule30StripCertificates Rule30RunEnvelopes Rule30LongRunTails
open W51.SponsorStripSeedTest

def copies (w : List Bool) : Nat → List Bool
  | 0 => []
  | m+1 => w ++ copies w m

private theorem apply_copies (K : Nat) (w : List Bool) (m A : Nat) :
    applyWord K (copies w m) A = iterW K w m A := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih => simpa only [copies, apply_append, iterW] using ih (applyWord K w A)

private theorem iter_mono (K : Nat) (w : List Bool) (m : Nat) {A B : Nat}
    (sub : Sub A B) : Sub (iterW K w m A) (iterW K w m B) := by
  induction m generalizing A B with
  | zero => exact sub
  | succ m ih => exact ih (word_mono K sub w)

private theorem iter_commutes (K : Nat) (w : List Bool) (m A : Nat) :
    applyWord K w (iterW K w m A) = iterW K w m (applyWord K w A) := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih => exact ih (applyWord K w A)

/-- Starting at the full strip set makes the containment part of the
published certificate automatic for every number of complete warmup cycles. -/
theorem cycle_subset (K : Nat) (w : List Bool) (m : Nat) :
    Sub (applyWord K w (iterW K w m (fullSet K))) (iterW K w m (fullSet K)) := by
  rw [iter_commutes]
  exact iter_mono K w m (word_full K w)

private def Checks (K A : Nat) (w : List Bool) :=
  ∀ i, i < w.length →
    (w.getD i false || colConst K (applyWord K (w.take i) A) false ||
      colConst K (applyWord K (w.take i) A) true) = true

private theorem phases_iff (K A : Nat) (w : List Bool) :
    tailOK K A w = true ↔ Checks K A w := by
  induction w generalizing A with
  | nil => simp [tailOK,Checks]
  | cons a w ih =>
    rw [tailOK, Bool.and_eq_true]
    constructor
    · rintro ⟨first,rest⟩ i hi
      cases i with
      | zero => simpa [applyWord] using first
      | succ i =>
        have bound : i < w.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
        have test := (ih (image K a A)).mp rest i bound
        simpa [List.take_succ_cons,applyWord] using test
    · intro all
      refine ⟨?_, (ih (image K a A)).mpr ?_⟩
      · simpa [applyWord] using all 0 (by simp)
      · intro i hi
        have next := all (i+1) (by simpa using hi)
        simpa [List.take_succ_cons,applyWord] using next

/-- Equivalent Boolean forms of the two sponsor certificates. -/
theorem stripCert_iff_cycle_tail (K m : Nat) (w : List Bool) :
    stripCert w K m = true ↔ tailOK K (iterW K w m (fullSet K)) w = true := by
  rw [phases_iff]
  simp only [stripCert, subsetB_of_sub (cycle_subset K w m), Bool.true_and,
    List.all_eq_true, List.mem_range, Checks]

def horizon (m : Nat) (w : List Bool) := max 1 ((copies w m).length+w.length)

/-- At the explicit causal horizon, a published cyclic strip certificate
exists precisely when every initial strip gives the zero reference response. -/
theorem cycle_iff (m : Nat) (w : List Bool) :
    let K := horizon m w
    stripCert w K m = true ↔ ∀ s, s < 2^K →
      response K w (evolve K (copies w m) s) = response K w (evolve K (copies w m) 0) := by
  dsimp only
  rw [stripCert_iff_cycle_tail, ← apply_copies]
  exact word_horizon_iff _ _ _ (Nat.le_max_right _ _)

/-- Any eventual singleton-center period has a single-seed
discrepancy after every number of warmup periods. -/
theorem eventual_word_keeps_seed_sensitivity (w : List Bool) (hw : 0 < w.length)
    (eventual : EventuallyWord w) (m : Nat) :
    let K := horizon m w
    ∃ s, s < 2^K ∧
      response K w (evolve K (copies w m) s) ≠ response K w (evolve K (copies w m) 0) := by
  classical
  dsimp only
  apply Classical.byContradiction
  intro none
  apply not_eventually_word_strip w (horizon m w) m (Nat.le_max_left _ _) hw ?_ eventual
  apply (cycle_iff m w).mpr
  intro s hs
  apply Classical.byContradiction
  intro different
  exact none ⟨s,hs,different⟩

#print axioms cycle_subset
#print axioms stripCert_iff_cycle_tail
#print axioms cycle_iff
#print axioms eventual_word_keeps_seed_sensitivity
end W51.SponsorStripCycleSensitivity
