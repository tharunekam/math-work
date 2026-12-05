import VerticalCost

namespace MO515077.MeetInMiddle

open OppositeParity

variable {V : Type} {E : V → V → Prop} {a b c : V} {i j : Nat}

theorem join (first : Word E a b i) (second : Word E b c j) : Word E a c (i+j) := by
  induction second with
  | empty => simpa only [Nat.add_zero] using first
  | extend prev edge ih =>
    simpa only [Nat.add_assoc] using Word.extend ih edge

theorem reverse (symm : ∀ {v w}, E v w → E w v) (p : Word E a b i) : Word E b a i := by
  induction p with
  | empty => exact Word.empty
  | extend prev edge ih =>
    have e := Word.extend (Word.empty (E := E)) (symm edge)
    simpa only [Nat.zero_add,Nat.one_add] using join e ih

theorem split_at (p : Word E a b i) (k : Nat) (hk : k ≤ i) :
    ∃ v, Word E a v k ∧ Word E v b (i-k) := by
  induction p generalizing k with
  | empty =>
    have eq : k = 0 := by omega
    subst k
    exact ⟨_,Word.empty,Word.empty⟩
  | @extend y z m prev edge ih =>
    by_cases full : k = m+1
    · subst k
      exact ⟨_,Word.extend prev edge,by simpa only [Nat.sub_self] using (Word.empty (E := E) (root := z))⟩
    · obtain ⟨v, front, back⟩ := ih k (by omega)
      have eq : m+1-k = (m-k)+1 := by omega
      exact ⟨v, front, by rw [eq]; exact Word.extend back edge⟩

variable [BEq V] [LawfulBEq V]

def ball (nbr : V → List V) (s : V) : Nat → List V
  | 0 => [s]
  | k+1 =>
    let old := ball nbr s k
    (old ++ old.flatMap nbr).eraseDups

theorem ball_mono (nbr : V → List V) (s v : V) {k l : Nat}
    (m : v ∈ ball nbr s k) (h : k ≤ l) : v ∈ ball nbr s l := by
  induction h with
  | refl => exact m
  | step _ ih => exact List.mem_eraseDups.mpr (List.mem_append.mpr (Or.inl ih))

theorem mem_ball (nbr : V → List V) {s v : V} {k : Nat}
    (p : Word (fun a b => b ∈ nbr a) s v k) : v ∈ ball nbr s k := by
  induction p with
  | empty => simp [ball]
  | extend _ edge ih =>
    exact List.mem_eraseDups.mpr (List.mem_append.mpr
      (Or.inr (List.mem_flatMap.mpr ⟨_,ih,edge⟩)))

/-- A finite boolean test certifies every word of length at most the sum of
the two search radii is excluded. -/
def disjointBalls (nbr : V → List V) (r t : Nat) (s v : V) : Bool :=
  let other := ball nbr v t
  (ball nbr s r).all (fun x => !(other.contains x))

theorem exclude (nbr : V → List V) (symm : ∀ {v w}, w ∈ nbr v → v ∈ nbr w)
    {a b : V} {r t d : Nat} (test : disjointBalls nbr r t a b = true) (le : d ≤ r+t) :
    ¬ Word (fun v w => w ∈ nbr v) a b d := by
  intro path
  obtain ⟨x,front,back⟩ := split_at path (min d r) (Nat.min_le_left _ _)
  have left := ball_mono nbr a x (mem_ball nbr front) (Nat.min_le_right _ _)
  have right := ball_mono nbr b x (mem_ball nbr (reverse symm back)) (show d - min d r ≤ t by omega)
  have no := List.all_eq_true.mp test x left
  have yes := List.contains_iff_mem.mpr right
  simp [yes] at no

#print axioms split_at
#print axioms exclude

end MO515077.MeetInMiddle
