import E19PrunedTail
import Init.Data.List.Sort.Lemmas

namespace E19ProceduralCensus
open E19CensusInduction E19LayerWitness E19CensusAdvance E19PrunedTail E19Unordered
open E19PaletteTransport E19SurvivorRouter E19SurvivorSafety

abbrev Family := List Nat
abbrev Pool := List Family

def lexLE : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys => if a = b then lexLE xs ys else decide (a < b)

private def skipSame (last : Family) : Pool → Pool
  | [] => []
  | next :: rest =>
    if next = last then skipSame next rest else next :: skipSame next rest

private theorem kept_after {q : Family} (xs : Pool) (last : Family) (member : q ∈ xs) :
    q = last ∨ q ∈ skipSame last xs := by
  induction xs generalizing last with
  | nil => simp at member
  | cons head tail ih =>
    by_cases same : head = last
    · rcases List.mem_cons.mp member with equal | other
      · exact Or.inl (equal.trans same)
      · rcases ih head other with equal | kept
        · exact Or.inl (equal.trans same)
        · exact Or.inr (by simpa only [skipSame,if_pos same] using kept)
    · apply Or.inr
      simp only [skipSame,if_neg same,List.mem_cons]
      rcases List.mem_cons.mp member with equal | other
      · exact Or.inl equal
      · exact ih head other

private def compress : Pool → Pool
  | [] => []
  | first :: rest => first :: skipSame first rest

private theorem kept_compress {q : Family} {xs : Pool} (member : q ∈ xs) : q ∈ compress xs := by
  cases xs with
  | nil => simp at member
  | cons head tail =>
    change q ∈ head :: skipSame head tail
    apply List.mem_cons.mpr
    rcases List.mem_cons.mp member with equal | more
    · exact Or.inl equal
    · exact kept_after tail head more

/-- Counting or canonical ordering is unnecessary to justify deduplication.
Every member of the original list occurs in the compact generated pool. -/
def dedup (xs : Pool) : Pool := compress (xs.mergeSort lexLE)

theorem kept {p : Family} {xs : Pool} (h : p ∈ xs) : p ∈ dedup xs :=
  kept_compress ((List.mergeSort_perm xs lexLE).mem_iff.mpr h)

/-- If the proposed permutation ever fails an executable incidence check,
the original representative is retained. Hence orbit coverage has no
assumption about the implementation of the ordering heuristic. -/
def child (order : Family → Family) (parent : Family) (x : Nat) : Family :=
  let keys := order (x :: parent)
  let target := reconstruct keys
  if valid parent [target] ⟨x,keys⟩ then target else x :: parent

theorem child_equivalent (order : Family → Family) (p : Family) (x : Nat) :
    Equivalent 12 (x :: p) (child order p x) := by
  unfold child
  dsimp only
  split
  · rename_i ok
    exact (edge_sound ok).2
  · exact equivalent_of_perm (List.Perm.refl _)

def cut (hint : Family → Nat × Nat) (p : Family) : Bool := allowsCut p (hint p).1 (hint p).2

def children (order : Family → Family) (hint : Family → Nat × Nat) (p : Family) : Pool :=
  if cut hint p then [] else (candidates p).map (child order p)

def step (order : Family → Family) (hint : Family → Nat × Nat) (source : Pool) : Pool :=
  dedup (source.flatMap (children order hint))

def Alternative (source : Pool) (old : Family) : Prop :=
  SafePrefix old ∨ ∃ p ∈ source, Equivalent 12 old p

theorem advance {order : Family → Family} {hint : Family → Nat × Nat} {source : Pool}
    (regularity : ∀ p ∈ source, regular p = true) {old : Family} {m : Nat}
    (known : Alternative source old) (legal : Legal (m :: old)) (nd : (m :: old).Nodup) :
    Alternative (step order hint source) (m :: old) := by
  rcases known with safe | ⟨p,hp,iso⟩
  · exact Or.inl (safe_cons safe m)
  · have oldND := (List.nodup_cons.mp nd).2
    by_cases prune : cut hint p = true
    · have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      exact Or.inl (safe_cons (cut_is_safe before oldND iso prune) m)
    · obtain ⟨x,inside,transferred⟩ := visit iso oldND legal (regularity p hp)
      have membership : child order p x ∈ children order hint p := by
        simp only [children,if_neg prune]
        exact List.mem_map.mpr ⟨x,inside,rfl⟩
      exact Or.inr ⟨child order p x,kept (List.mem_flatMap.mpr ⟨p,hp,membership⟩),
        E19Unordered.trans transferred (child_equivalent order p x)⟩

def pool (order : Family → Family) (hint : Family → Nat × Nat) : Nat → Pool
  | 0 => [[]]
  | k+1 => step order hint (pool order hint k)

theorem original {order : Family → Family} {hint : Family → Nat × Nat} {k : Nat}
    (regularity : ∀ j < k, ∀ p ∈ pool order hint j, regular p = true)
    (rows : Family) (legal : Legal rows) (nd : rows.Nodup) (size : rows.length = k) :
    Alternative (pool order hint k) rows := by
  induction k generalizing rows with
  | zero =>
    cases rows with
    | nil => exact Or.inr ⟨[],by simp [pool],equivalent_of_perm (List.Perm.refl _)⟩
    | cons m tail => simp at size
  | succ k ih =>
    cases rows with
    | nil => simp at size
    | cons m old =>
      have before : Legal old := by cases legal with | extend h _ _ _ _ _ => exact h
      have smaller : old.length = k := by simpa only [List.length_cons,Nat.succ.injEq] using size
      exact advance (regularity k (Nat.lt_succ_self k))
        (ih (fun j hj => regularity j (Nat.lt_succ_of_lt hj)) old before (List.nodup_cons.mp nd).2 smaller) legal nd

end E19ProceduralCensus
#print axioms E19ProceduralCensus.kept
#print axioms E19ProceduralCensus.child_equivalent
#print axioms E19ProceduralCensus.advance
#print axioms E19ProceduralCensus.original
