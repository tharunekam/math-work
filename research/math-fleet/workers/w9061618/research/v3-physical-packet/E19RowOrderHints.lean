import E19ProceduralCensus

namespace E19RowOrderHints
open E19ProceduralCensus E19CensusInduction E19CensusAdvance E19LayerWitness
open E19Unordered E19PaletteTransport E19PrunedTail

/-- Interpret the mixed-radix index of a permutation. Its mathematical
correctness is independently checked by the existing layer witness. -/
def unrank : Nat → Family → Nat → Family
  | 0,_,_ => []
  | fuel+1,pool,key =>
    let n := pool.length
    let x := (pool[key % n]?).getD 0
    x :: unrank fuel (pool.erase x) (key / n)

def children (parent : Family) (radix : Nat) : List Nat → Nat → Pool
  | [],_ => []
  | x :: xs,word =>
    let order := fun rows : Family => unrank rows.length rows (word % radix)
    child order parent x :: children parent radix xs (word / radix)

theorem includes_child (p : Family) (radix word : Nat) {xs : List Nat} {x : Nat}
    (h : x ∈ xs) : ∃ q ∈ children p radix xs word, Equivalent 12 (x :: p) q := by
  induction xs generalizing word with
  | nil => simp at h
  | cons a rest ih =>
    rcases List.mem_cons.mp h with rfl | he
    · refine ⟨_,List.mem_cons_self ..,?_⟩
      apply child_equivalent
    · obtain ⟨q,hq,eq⟩ := ih (word / radix) he
      exact ⟨q,List.mem_cons_of_mem _ hq,eq⟩

def choices (p : Family) : List Nat :=
  ((candidates p).mergeSort (fun a b => decide (a ≤ b))).eraseDups

private theorem keeps_choice {p : Family} {x : Nat} (mem : x ∈ candidates p) :
    x ∈ choices p := by
  unfold choices
  have sorted := (List.mergeSort_perm (candidates p) (fun a b => decide (a ≤ b))).mem_iff.mpr mem
  exact List.mem_eraseDups.mpr sorted

def emit (radix : Nat) : Pool → List Nat → Pool
  | [],_ => []
  | p :: rest,hints => children p radix (choices p) (hints.headD 0) ++ emit radix rest hints.tail

theorem covers_edge (radix : Nat) {parents : Pool} (hints : List Nat) {p : Family} {x : Nat}
    (hp : p ∈ parents) (candidate : x ∈ candidates p) :
    ∃ q ∈ emit radix parents hints, Equivalent 12 (x :: p) q := by
  induction parents generalizing hints with
  | nil => simp at hp
  | cons head tail ih =>
    rcases List.mem_cons.mp hp with rfl | rest
    · obtain ⟨q,hq,eq⟩ := includes_child _ radix (hints.headD 0) (keeps_choice candidate)
      exact ⟨q,List.mem_append_left _ hq,eq⟩
    · obtain ⟨q,hq,eq⟩ := ih hints.tail rest
      exact ⟨q,List.mem_append_right _ hq,eq⟩

def bank (radix : Nat → Nat) (hints : Nat → List Nat) : Nat → Pool
  | 0 => [[]]
  | n+1 => dedup (emit (radix n) (bank radix hints n) (hints n))

theorem represented (radix : Nat → Nat) (hints : Nat → List Nat) {k : Nat}
    (good : ∀ j < k, ∀ p ∈ bank radix hints j, regular p = true)
    (rows : Family) (legal : Legal rows) (distinct : rows.Nodup) (size : rows.length = k) :
    ∃ p ∈ bank radix hints k, Equivalent 12 rows p := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact ⟨[],by simp [bank],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m old => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have oldND := (List.nodup_cons.mp distinct).2
      have shorter : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      obtain ⟨p,member,iso⟩ := ih (fun j hj => good j (Nat.lt_succ_of_lt hj)) old before oldND shorter
      obtain ⟨x,hx,matched⟩ := visit iso oldND legal (good k (Nat.lt_succ_self k) p member)
      obtain ⟨q,hq,eq⟩ := covers_edge (radix k) (hints k) member hx
      exact ⟨q,kept hq,E19Unordered.trans matched eq⟩

end E19RowOrderHints
#print axioms E19RowOrderHints.includes_child
#print axioms E19RowOrderHints.covers_edge
#print axioms E19RowOrderHints.represented
