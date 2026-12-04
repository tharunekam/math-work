/- SPDX-License-Identifier: Apache-2.0
The one-based physical cursor visits exactly the purchased shared index
sequence. This connects the numeric output of an actual shared Script
header with the tape interpreter, including arbitrarily many plain slots.
-/
import W19RealRowTape
namespace W19HeaderReadback
open W19PredictedHeader W19RealRowTape

abbrev Item := HeaderReader × ℕ

def atSlot (xs : List Item) := marks (headerIndices false xs) (headerIndices true xs)

private theorem absent (b : Bool) (xs : List Item) (s : ℕ) (h : ∀ p∈xs, s≠p.2) :
    s∉headerIndices b xs := by
  intro hm
  obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
  exact h p (List.mem_filter.mp hp).1 he.symm

private theorem none_slot (xs : List Item) (s : ℕ) (h : ∀ p∈xs,s≠p.2) :
    atSlot xs s=none := by simp [atSlot,marks,absent false xs s h,absent true xs s h,role]

private theorem cons_indices (b : Bool) (r : HeaderReader) (i : ℕ) (xs : List Item) :
    headerIndices b ((r,i)::xs)=if r.reads b then i::headerIndices b xs else headerIndices b xs := by
  cases h : r.reads b <;> simp [headerIndices,h]

private theorem head_slot (p : Item) (xs : List Item) (h : ∀ a∈xs,p.2≠a.2) :
    atSlot (p::xs) p.2=some p.1 := by
  rcases p with ⟨i,s⟩
  have ha := absent false xs s h
  have hb := absent true xs s h
  cases i <;> simp [atSlot,marks,cons_indices,HeaderReader.reads,ha,hb,role]

private theorem ignore (p : Item) (xs : List Item) (s : ℕ) (h : s≠p.2) :
    atSlot (p::xs) s=atSlot xs s := by
  rcases p with ⟨i,j⟩
  cases i <;> simp [atSlot,marks,cons_indices,HeaderReader.reads,h]

theorem range_congr (r t : ℕ → Option HeaderReader) (n s : ℕ) (tail : List HeaderReader)
    (h : ∀ i, s≤i → i<s+n → r i=t i) :
    rangeTags r n s tail=rangeTags t n s tail := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change (r s).toList++_= (t s).toList++_
    rw [h s le_rfl (by omega)]
    exact congrArg (_++·) (ih (s+1) (fun i hi hj => h i (by omega) (by omega)))

/-- All retained tags visited in this physical half-open interval exactly,
for a sorted list of retained indices inside it. -/
theorem readback (n s : ℕ) (xs : List Item) (tail : List HeaderReader)
    (ord : xs.Pairwise (fun p q => p.2<q.2))
    (bounds : ∀ p∈xs,s≤p.2 ∧ p.2<s+n) :
    rangeTags (atSlot xs) n s tail=xs.map Prod.fst++tail := by
  induction n generalizing s xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons p xs => have hp := bounds p List.mem_cons_self; omega
  | succ n ih =>
    change (atSlot xs s).toList++rangeTags (atSlot xs) n (s+1) tail=_
    cases xs with
    | nil => exact ih (s+1) [] .nil (by simp)
    | cons p xs =>
      have ho := List.pairwise_cons.mp ord
      have hp := bounds p List.mem_cons_self
      by_cases eq : p.2=s
      · have key : atSlot (p::xs) s=some p.1 := eq ▸ head_slot p xs (fun q hq => (ho.1 q hq).ne)
        rw [key]
        change p.1::_=p.1::_
        apply congrArg (p.1::·)
        calc
          _=rangeTags (atSlot xs) n (s+1) tail :=
            range_congr _ _ _ _ _ (fun i hi _ => ignore p xs i (by omega))
          _=_ := ih (s+1) xs ho.2 (fun q hq => by
            have lt := ho.1 q hq
            have ub := (bounds q (List.mem_cons_of_mem _ hq)).2
            exact ⟨by omega,by omega⟩)
      · have late (q : Item) (hq : q∈p::xs) : s<q.2 := by
          rcases List.mem_cons.mp hq with rfl | hq
          · omega
          · have lt := ho.1 q hq; omega
        rw [none_slot (p::xs) s (fun q hq => (late q hq).ne)]
        exact ih (s+1) (p::xs) ord (fun q hq => by
          have lo := late q hq
          have ub := (bounds q hq).2
          exact ⟨by omega, by omega⟩)

/-- Marks belonging to a previously consumed prefix physically precede
the current index. Their presence in the original stored header does not
change any remaining slot. -/
theorem past_slot (past xs : List Item) (s : ℕ) (h : ∀ p∈past,p.2<s) :
    atSlot (past++xs) s=atSlot xs s := by
  induction past with
  | nil => rfl
  | cons p ps ih =>
    change atSlot (p::(ps++xs)) s=_
    exact (ignore p _ s (h p List.mem_cons_self).ne').trans
      (ih (fun q hq => h q (List.mem_cons_of_mem _ hq)))

theorem suffix_readback (n s : ℕ) (past xs : List Item) (tail : List HeaderReader)
    (hp : ∀ p∈past,p.2<s) (ord : xs.Pairwise (fun p q => p.2<q.2))
    (bounds : ∀ p∈xs,s≤p.2 ∧ p.2<s+n) :
    rangeTags (atSlot (past++xs)) n s tail=xs.map Prod.fst++tail := by
  exact (range_congr _ _ n s tail (fun i hi _ =>
    past_slot past xs i (fun p h => (hp p h).trans_le hi))).trans (readback n s xs tail ord bounds)

end W19HeaderReadback
