module
public import CoverageCore
public import CoverageRows
public section

namespace Erdos132.Coverage

/-- The ambient labelling for a recorded parent and one of its row numbers. -/
@[expose] def rooted (n parent row : Nat) : Fin (n+1) → Fin (n+1) → Fin 4 :=
  let r : Fin n → Fin 4 := fun i => digit row i.val
  fun i j => Fin.lastCases (Fin.lastCases 0 r j)
    (fun a => Fin.lastCases (r a) (fun b => packed n parent (lower a b) (upper a b)) j) i

/-- This checks a word directly against its parent and row index. The right graph
is reconstructed in Lean; no ambient graph encoding is supplied by a generator. -/
@[expose] def RootValid (m n parent row small word : Nat) : Prop :=
  let f : Fin m → Fin (n+1) := site (Nat.zero_lt_succ n) word
  (∀ i j, f i = f j → i = j) ∧
  (∀ i j : Fin 4, colour word i = colour word j → i = j) ∧
  (∀ i j : Fin m, i ≠ j →
    rooted n parent row (lower (f i) (f j)) (upper (f i) (f j)) =
    colour word (packed m small (lower i j) (upper i j)))

instance (m n parent row small word : Nat) : Decidable (RootValid m n parent row small word) := by
  unfold RootValid
  infer_instance

/- Model indices are taken from a finite catalogue, and the selected model's
site count and packed edge colours are read from the catalogue itself. -/
namespace Batch

@[expose] def pick {k : Nat} (hk : 0 < k) (word : Nat) : Fin k :=
  ⟨(word % 65536) % k, Nat.mod_lt _ hk⟩

@[expose] def run {k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat) (eligible : Fin k → Bool)
    (n parent start : Nat) : List Nat → Bool
  | [] => true
  | w :: ws => (eligible (pick hk w) && decide (RootValid (sites (pick hk w)) n parent start (codes (pick hk w)) w)) &&
      run hk sites codes eligible n parent (start+1) ws

@[expose] def Match {k : Nat} (sites codes : Fin k → Nat) (eligible : Fin k → Bool) (n parent row : Nat) : Prop :=
  ∃ id : Fin k, eligible id = true ∧ ∃ word : Nat, RootValid (sites id) n parent row (codes id) word

theorem sound {k : Nat} (hk : 0 < k) (sites codes : Fin k → Nat) (eligible : Fin k → Bool) (n parent : Nat)
    (ws : List Nat) (start : Nat) (h : run hk sites codes eligible n parent start ws = true) :
    ∀ i, i < ws.length → Match sites codes eligible n parent (start+i) := by
  induction ws generalizing start with
  | nil => intro i hi; exact (Nat.not_lt_zero i hi).elim
  | cons w ws ih =>
    have parts := Bool.and_eq_true_iff.mp h
    intro i hi
    cases i with
    | zero =>
      obtain ⟨allowed, good⟩ := Bool.and_eq_true_iff.mp parts.1
      exact ⟨pick hk w, allowed, w, of_decide_eq_true good⟩
    | succ j =>
      have t := ih (start+1) parts.2 j (Nat.lt_of_succ_lt_succ hi)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using t

@[expose] def Range {k : Nat} (sites codes : Fin k → Nat) (eligible : Fin k → Bool) (n parent start size : Nat) :=
  ∀ i, i < size → Match sites codes eligible n parent (start+i)

theorem join {k : Nat} {sites codes : Fin k → Nat} {eligible : Fin k → Bool} {n parent a b c : Nat}
    (hl : Range sites codes eligible n parent a b) (hr : Range sites codes eligible n parent (a+b) c) :
    Range sites codes eligible n parent a (b+c) := by
  intro i hi
  by_cases small : i < b
  · exact hl i small
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    have t := hr j (Nat.lt_of_add_lt_add_left hi)
    simpa only [Nat.add_assoc] using t

end Batch
end Erdos132.Coverage

#print axioms Erdos132.Coverage.Batch.sound
#print axioms Erdos132.Coverage.Batch.join
