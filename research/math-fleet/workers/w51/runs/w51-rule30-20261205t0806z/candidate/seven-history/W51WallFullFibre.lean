import W51WallCascadePhysical
import W51WallReverse

/-! A synchronizing spatial word makes k-step predecessor availability
independent of all k observed boundary bits and of the k forcing bits.
The statement quantifies over every k and every finite starting row. -/
namespace W51.WallFullFibre

open W51.WallCascade W51.WallCascadePhysical W51.WallReverse W51.ForcedHalf

def lift (w b : Nat → Bool) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0,y => y
  | k+1,y => lift w b k (preimage y (w k) (b k))

/-- The exact recovered row realizes the chosen boundary history and
reaches the terminal row after k applications of its specified driver. -/
theorem lift_spec (w b : Nat → Bool) (k : Nat) (y : Nat → Bool) :
    simulate w (lift w b k y) k=y ∧
    ∀ t, t<k → simulate w (lift w b k y) t 0=b t := by
  induction k generalizing y with
  | zero => exact ⟨rfl,fun t ht => by omega⟩
  | succ k ih =>
    let u := preimage y (w k) (b k)
    obtain ⟨last,obs⟩ := ih u
    constructor
    · change step (w k) (simulate w (lift w b k u) k)=y
      rw [last]
      exact preimage_step _ _ _
    · intro t ht
      change simulate w (lift w b k u) t 0=b t
      by_cases here : t=k
      · subst t
        rw [last] <;> rfl
      · exact obs t (by omega)

/-- A single finite k-step predecessor and an occurrence of the
universal reset word imply a finite predecessor for every forcing and
every boundary observation history. Its tail agrees with the original
finite predecessor beyond the end of the observed word. -/
theorem all_histories_of_reset {w X} (ex : Evolves w X) (k d L : Nat) (wordBits : List Bool)
    (closes : ∀ s t : List Pair, s.length=k → t.length=k → run wordBits s=run wordBits t) (positive : 0<k)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false)
    (word : read (X k) d (L)=wordBits) (v b : Nat → Bool) :
    let u := lift v b k (X k)
    (∃ K, ∀ j, K≤j → u j=false) ∧
      simulate v u k=X k ∧ (∀ t, t<k → simulate v u t 0=b t) ∧
      ∀ j, d+L≤j → u j=X 0 j := by
  dsimp only
  let u := lift v b k (X k)
  let Y := simulate v u
  have ey := simulate_evolves v u
  have spec := lift_spec v b k (X k)
  have same (j : Nat) (_ : d≤j) : X (0+k) j=Y (0+k) j := by
    rw [Nat.zero_add]
    exact (congrFun spec.1 j).symm
  have observed : read (X (0+k)) d (L)=wordBits := by simpa only [Nat.zero_add] using word
  have tail (j : Nat) (hj : d+L≤j) : u j=X 0 j := by
    have agreement := row_agreement_of_reset ex ey 0 0 k d L wordBits closes observed same (j-(d+L)) 0 positive
    rw [show d+L+(j-(d+L))=j by omega] at agreement
    exact agreement.symm
  obtain ⟨K,bound⟩ := finite
  refine ⟨⟨K+d+L,?_⟩,spec.1,spec.2,tail⟩
  intro j hj
  exact (tail j (by omega)).trans (bound j (by omega))

theorem all_histories {w X} (ex : Evolves w X) (k d : Nat) (positive : 0<k)
    (finite : ∃ K, ∀ j, K≤j → X 0 j=false)
    (word : read (X k) d (5*k)=reset k) (v b : Nat → Bool) :
    let u := lift v b k (X k)
    (∃ K, ∀ j, K≤j → u j=false) ∧
      simulate v u k=X k ∧ (∀ t, t<k → simulate v u t 0=b t) ∧
      ∀ j, d+5*k≤j → u j=X 0 j :=
  all_histories_of_reset ex k d (5*k) (reset k) (synchronizes k) positive finite word v b

/-- Distinct boundary histories give distinct finite rows. -/
theorem distinct (v b c : Nat → Bool) (k : Nat) (y : Nat → Bool) (i : Nat) (hi : i<k)
    (ne : b i≠c i) : lift v b k y≠lift v c k y := by
  intro equal
  have x := (lift_spec v b k y).2 i hi
  rw [equal,(lift_spec v c k y).2 i hi] at x
  exact ne x.symm

#print axioms lift_spec
#print axioms all_histories_of_reset
#print axioms all_histories
#print axioms distinct
end W51.WallFullFibre
