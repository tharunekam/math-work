import DistinctDivisors
import DiscardedPrefixes

namespace Fleet687.Rosser

variable {ι : Type*}

theorem retained_sublist (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (ps : List ι) (parity : Bool) (cost : Nat) {term : List ι}
    (member : term ∈ retained stop gate charge ps parity cost) : term.Sublist ps := by
  induction ps generalizing term parity cost with
  | nil =>
    have eq : term=[] := by simpa [retained] using member
    simpa [eq] using List.Sublist.refl ([] : List ι)
  | cons p rest ih =>
    rw [retained,List.mem_append] at member
    rcases member with skipped | taken
    · exact (ih parity cost skipped).cons p
    · by_cases cut : (!parity == stop && gate (cost+charge p) (charge p)) = true
      · simp [cut] at taken
      · simp only [if_neg cut,List.mem_map] at taken
        obtain ⟨tail,found,rfl⟩ := taken
        exact (ih (!parity) (cost+charge p) found).cons_cons p

theorem cut_sublist (stop : Bool) (gate : Gate) (charge : ι → Nat)
    (ps : List ι) (parity : Bool) (cost : Nat) {t : Cut ι}
    (member : t ∈ cuts stop gate charge ps parity cost) : t.1.Sublist ps := by
  induction ps generalizing t parity cost with
  | nil => simp [cuts] at member
  | cons p rest ih =>
    rw [cuts,List.mem_append] at member
    rcases member with skipped | taken
    · exact (ih parity cost skipped).cons p
    · by_cases cut : (!parity == stop && gate (cost+charge p) (charge p)) = true
      · have eq : t=([p],rest) := by simpa [cut] using taken
        subst t
        exact (List.nil_sublist rest).cons_cons p
      · simp only [if_neg cut,List.mem_map] at taken
        obtain ⟨old,found,rfl⟩ := taken
        exact (ih (!parity) (cost+charge p) found).cons_cons p

/-- A subset of a distinct prime list has a unique increasing-order representation. -/
theorem ordered_subset_ext {ps a b : List ι} (distinct : ps.Nodup)
    (ha : a.Sublist ps) (hb : b.Sublist ps) (same : ∀ p, p∈a ↔ p∈b) : a=b := by
  induction ps generalizing a b with
  | nil =>
    have ea : a=[] := by simpa using ha
    have eb : b=[] := by simpa using hb
    exact ea.trans eb.symm
  | cons p rest ih =>
    rcases List.nodup_cons.mp distinct with ⟨fresh,unique⟩
    rcases List.sublist_cons_iff.mp ha with hs | ⟨ta,rfl,hsa⟩
    · rcases List.sublist_cons_iff.mp hb with ht | ⟨tb,rfl,htb⟩
      · exact ih unique hs ht same
      · exact False.elim (fresh (hs.subset ((same p).mpr (List.mem_cons_self ..))))
    · rcases List.sublist_cons_iff.mp hb with ht | ⟨tb,rfl,htb⟩
      · exact False.elim (fresh (ht.subset ((same p).mp (List.mem_cons_self ..))))
      · apply congrArg (p :: ·)
        apply ih unique hsa htb
        intro q
        by_cases e : q=p
        · subst q
          have na : p∉ta := fun h => fresh (hsa.subset h)
          have nb : p∉tb := fun h => fresh (htb.subset h)
          simp [na,nb]
        · simpa [List.mem_cons,e] using same q

/-- No squarefree prime subset occurs twice in the retained polynomial. -/
theorem retained_set_unique [DecidableEq ι] (stop : Bool) (gate : Gate)
    (charge : ι → Nat) (ps : List ι) (distinct : ps.Nodup) (parity : Bool) (cost : Nat) :
    ((retained stop gate charge ps parity cost).map List.toFinset).Nodup := by
  apply (retained_unique stop gate charge ps distinct parity cost).map_on
  intro a ha b hb equal
  apply ordered_subset_ext distinct (retained_sublist stop gate charge ps parity cost ha)
    (retained_sublist stop gate charge ps parity cost hb)
  intro p
  simpa using (Finset.ext_iff.mp equal p)

end Fleet687.Rosser

#print axioms Fleet687.Rosser.retained_sublist
#print axioms Fleet687.Rosser.cut_sublist
#print axioms Fleet687.Rosser.ordered_subset_ext
#print axioms Fleet687.Rosser.retained_set_unique
