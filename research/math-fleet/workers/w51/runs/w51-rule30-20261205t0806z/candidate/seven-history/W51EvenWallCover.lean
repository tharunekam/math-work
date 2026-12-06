import W51EvenWallSound
import W51SevenHistory

/-! Every finite physical initial condition satisfying the first W
even-time observations is represented by its odd-time observations.
Splitting these observations between the lane and the chunk gives a
uniform physical bound from a complete finite table. -/
namespace W51.EvenWallCover

open W51.EvenWallCheck W51.EvenWallSound W51.ForcedHalf

private theorem at_getD (v : List Nat) (i : Nat) : cell v i=v.getD i 0 := by
  induction v generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ]; exact ih i

private theorem at_range (f : Nat → Nat) (i m : Nat) (h : i<m) :
    ((List.range m).map f).getD i 0=f i := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h] <;> rfl

private theorem white_padding (n i : Nat) : cell (List.replicate n 0) i=0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem at_pad (v : List Nat) (n i : Nat) :
    cell (v++List.replicate n 0) i=cell v i := by
  induction v generalizing i with
  | nil => exact white_padding n i
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

private theorem missing (v : List Nat) (i : Nat) (h : v.length≤i) : cell v i=0 := by
  induction v generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp at h
    | succ i => exact ih i (by change xs.length+1≤i+1 at h; omega)

private def oddWord (X : Nat → Nat → Bool) (i : Nat) := X (2*i+1) 0

def lane (n : Nat) (X : Nat → Nat → Bool) := W51.SevenHistory.pack (oddWord X) n 0
def chunk (W n : Nat) (X : Nat → Nat → Bool) := W51.SevenHistory.pack (oddWord X) (W/2-n) n

theorem chunk_bound (W n : Nat) (X : Nat → Nat → Bool) : chunk W n X<2^(W/2-n) :=
  W51.SevenHistory.packed_bound _ _ _

private theorem trace_bit (W n : Nat) (X : Nat → Nat → Bool)
    (black : ∀ i, i<W → i%2=0 → X i 0=true) (i : Nat) (hi : i<W) :
    (cell (initialTrace W n (chunk W n X)) i).testBit (lane n X)=X i 0 := by
  have small : lane n X<2^n := W51.SevenHistory.packed_bound _ _ _
  rw [at_getD,initialTrace,at_range _ _ _ hi]
  by_cases even : i%2=0
  · rw [if_pos even,W51.BitParallel.mask_value _ _ small,black i hi even]
  · rw [if_neg even]
    by_cases low : i/2<n
    · rw [if_pos low,at_range _ _ _ low,W51.BitParallel.variable_value _ _ _ small,
        lane,W51.SevenHistory.packed_value _ _ _ _ low]
      unfold oddWord
      rw [show 2*(0+i/2)+1=i by omega]
    · rw [if_neg low]
      have index : i/2-n<W/2-n := by omega
      have high : (chunk W n X).testBit (i/2-n)=X i 0 := by
        rw [chunk,W51.SevenHistory.packed_value _ _ _ _ index]
        unfold oddWord
        rw [show 2*(n+(i/2-n))+1=i by omega]
      rw [high]
      cases X i 0 with
      | false => simp only [Bool.false_eq_true,if_false,Nat.zero_testBit]
      | true => simpa only [if_true] using W51.BitParallel.mask_value n (lane n X) small

/-- The actual initial physical row agrees at every site with its
reconstructed finite-width row, including the zero tail. -/
theorem row_covers {X} (e : Evolves (fun _ => false) X) (W K n : Nat)
    (finite : ∀ j, W≤j → X 0 j=false)
    (black : ∀ t, t<W → t%2=0 → X t 0=true) (j : Nat) :
    (cell (initialRow W K n (chunk W n X)) j).testBit (lane n X)=X 0 j := by
  rw [initialRow,at_pad]
  by_cases low : j<W
  · have proof := reconstructed e W 0 (lane n X) [] (initialTrace W n (chunk W n X))
        (by simp [initialTrace]) (fun t _ => by simp [cell,inner]) (trace_bit W n X black) j low
    simpa only [Nat.zero_add] using proof
  · rw [missing _ j (by rw [reconstructed_length]; omega),Nat.zero_testBit,finite j (by omega)]

/-- A complete ground check excludes all width-W nonterminating
starts by the first K observations for any zero-wall evolution. -/
theorem finite_deadline {X} (e : Evolves (fun _ => false) X) (W K n : Nat) (wk : W≤K)
    (finite : ∀ j, W≤j → X 0 j=false)
    (table : ∀ c, c<2^(W/2-n) → check W K n c=true) :
    ∃ t, t<K ∧ t%2=0 ∧ X t 0=false := by
  apply Classical.byContradiction
  intro no
  have black (t : Nat) (ht : t<K) (he : t%2=0) : X t 0=true := by
    cases observed : X t 0 with
    | false => exact False.elim (no ⟨t,ht,he,observed⟩)
    | true => rfl
  let c := chunk W n X
  let i := lane n X
  have ready : (W51.BitParallel.mask n).testBit i=true :=
    W51.BitParallel.mask_value _ _ (W51.SevenHistory.packed_bound _ _ _)
  have yes := survives e K 0 i (W51.BitParallel.mask n) (initialRow W K n c)
    (by simp only [initialRow,List.length_append,reconstructed_length,List.length_replicate]; omega) ready
    (fun j _ => row_covers e W K n finite (fun t ht => black t (by omega)) j)
    (fun t ht he => by simpa only [Nat.zero_add] using black t ht (by simpa only [Nat.zero_add] using he))
  have zero : lastMask K 0 (initialRow W K n c) (W51.BitParallel.mask n)=0 :=
    of_decide_eq_true (table c (chunk_bound _ _ _))
  rw [zero,Nat.zero_testBit] at yes
  contradiction

#print axioms chunk_bound
#print axioms row_covers
#print axioms finite_deadline
end W51.EvenWallCover
