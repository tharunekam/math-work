import RectangleBound

namespace Erdos28.Rectangle

/-- The canonical list of first summands of s. It counts ordered pairs, including
one diagonal representation when s is even and s/2 belongs to the set. -/
noncomputable def leftSummands (A : Nat → Prop) (s : Nat) : List Nat := by
  classical
  exact (List.range (s+1)).filter fun x => decide (A x ∧ A (s-x))

noncomputable def repCount (A : Nat → Prop) (s : Nat) : Nat := (leftSummands A s).length

theorem mem_leftSummands {A : Nat → Prop} {s x : Nat} :
    x ∈ leftSummands A s ↔ x ≤ s ∧ A x ∧ A (s-x) := by
  classical
  simp [leftSummands, Nat.lt_succ_iff]

private theorem injects_into_list (l : List Nat) (n : Nat) (f : Nat → Nat)
    (into : ∀ i < n, f i ∈ l)
    (inj : ∀ i j, i < n → j < n → f i = f j → i = j) : n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have last := into n (by omega)
    have old (i : Nat) (hi : i < n) : f i ∈ l.erase (f n) := by
      apply (List.mem_erase_of_ne (fun eq => ?_)).2 (into i (by omega))
      have bad := inj i n (by omega) (by omega) eq
      omega
    have small := ih (l.erase (f n)) old (fun i j hi hj eq => inj i j (by omega) (by omega) eq)
    rw [List.length_erase_of_mem last] at small
    have := List.length_pos_of_mem last
    omega

theorem bounded_iff_repCount (A : Nat → Prop) (M : Nat) :
    Bounded A M ↔ ∀ s, repCount A s ≤ M := by
  constructor
  · intro cap s
    let l := leftSummands A s
    let f (i : Nat) := l[i]?.getD 0
    have entry (i : Nat) (hi : i < l.length) : f i = l[i] := by
      simp only [f, List.getElem?_eq_getElem (l:=l) hi, Option.getD_some]
    have nd : l.Nodup := by
      classical
      exact (List.nodup_range (n := s+1)).filter _
    apply cap l.length s f (fun i => s-f i)
    · intro i hi
      have hm : f i ∈ l := by rw [entry i hi]; exact List.getElem_mem hi
      obtain ⟨le, hf, hg⟩ := mem_leftSummands.mp hm
      exact ⟨hf,hg,by omega⟩
    · intro i j hi hj eq
      rw [entry i hi, entry j hj] at eq
      by_cases h : i=j
      · exact h
      · rcases Nat.lt_or_gt_of_ne h with lt | gt
        · exact ((List.pairwise_iff_getElem.mp nd i j hi hj lt) eq).elim
        · exact ((List.pairwise_iff_getElem.mp nd j i hj hi gt) eq.symm).elim
  · intro cap n s f g maps inj
    apply Nat.le_trans (injects_into_list (leftSummands A s) n f _ inj) (cap s)
    intro i hi
    obtain ⟨hf,hg,eq⟩ := maps i hi
    exact mem_leftSummands.mpr ⟨by omega, hf, by simpa only [show s-f i=g i by omega] using hg⟩

#print axioms bounded_iff_repCount
end Erdos28.Rectangle
