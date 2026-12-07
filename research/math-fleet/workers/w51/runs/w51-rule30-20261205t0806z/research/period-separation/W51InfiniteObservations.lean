import W51ForcedPrefixes

namespace W51.InfiniteObservations
open W51.ForcedHalf (simulate simulate_evolves first_observation first_of_mismatch First)
open W51.ForcedPrefixes (prefix_local)

abbrev Drive := Nat → Nat → Bool

def read (d : Drive) (u : Nat → Bool) (i : Nat) := simulate (d i) u i 0

private def flip (u : Nat → Bool) (n j : Nat) := if j=n then !u j else u j

/-- Correct the reading at age n by toggling only initial site n. -/
def build (d : Drive) (b : Nat → Bool) : Nat → (Nat → Bool)
  | 0 => fun _ => false
  | n+1 => let u := build d b n
           if read d u n=b n then u else flip u n

private theorem before (d : Drive) (b : Nat → Bool) (n j : Nat) (hj : j<n) :
    build d b (n+1) j=build d b n j := by
  rw [build]
  split
  · rfl
  · simp only [flip,if_neg (show j≠n by omega)]

private theorem stable (d : Drive) (b : Nat → Bool) (n m j : Nat) (le : n≤m) (hj : j<n) :
    build d b m j=build d b n j := by
  induction m with
  | zero => have eq : n=0 := by omega; subst n; rfl
  | succ m ih =>
    by_cases whole : n=m+1
    · rw [whole]
    · exact (before d b m j (by omega)).trans (ih (by omega))

private theorem corrected (d : Drive) (b : Nat → Bool) (n : Nat) :
    read d (build d b (n+1)) n=b n := by
  let u := build d b n
  by_cases observed : read d u n=b n
  · simpa only [build,show read d (build d b n) n=b n from observed,if_true] using observed
  · have diff : First (flip u n) u n := by
      constructor
      · intro j hj
        simp only [flip,if_neg (show j≠n by omega)]
      · change (if n=n then !u n else u n)≠u n
        rw [if_pos rfl]
        cases u n <;> decide
    have visible := (first_observation (simulate_evolves (d n) (flip u n))
      (simulate_evolves (d n) u) n 0 diff).2
    have ne : read d (flip u n) n≠read d u n := by simpa only [Nat.zero_add] using visible
    have desired : read d (flip u n) n=b n := by
      cases x : read d (flip u n) n <;> cases y : read d u n <;> cases z : b n <;> simp_all
    change read d (if read d u n=b n then u else flip u n) n=b n
    rw [if_neg observed]
    exact desired

def initial (d : Drive) (b : Nat → Bool) (j : Nat) := build d b (j+1) j

/-- Run a possibly different physical western forcing experiment at each age.
All these experiments start on the same explicitly computable infinite row. -/
theorem measured (d : Drive) (b : Nat → Bool) (t : Nat) :
    read d (initial d b) t=b t := by
  have eq := prefix_local (simulate_evolves (d t) (initial d b))
    (simulate_evolves (d t) (build d b (t+1))) (t+1) (by
      intro j hj
      exact (stable d b (j+1) (t+1) j (by omega) (Nat.lt_succ_self _)).symm)
    t 0 (by omega)
  exact eq.trans (corrected d b t)

/-- Every infinite sequence of requested observations determines exactly one
infinite western initial row, including among all noncomputable competitors. -/
theorem unique_initial (d : Drive) (b : Nat → Bool) :
    ∃ u : Nat → Bool, (∀ t,read d u t=b t) ∧
      ∀ v : Nat → Bool, (∀ t,read d v t=b t) → v=u := by
  refine ⟨initial d b,measured d b,?_⟩
  intro v other
  funext j
  apply Classical.byContradiction
  intro differs
  obtain ⟨a,_,first⟩ := first_of_mismatch v (initial d b) j differs
  have distinct := (first_observation (simulate_evolves (d a) v)
    (simulate_evolves (d a) (initial d b)) a 0 first).2
  exact distinct (by simpa only [Nat.zero_add] using (other a).trans (measured d b a).symm)

#print axioms measured
#print axioms unique_initial
end W51.InfiniteObservations
