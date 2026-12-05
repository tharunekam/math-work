import FleetHelpers.SinkOrder
import Mathlib.Data.Finset.Max

namespace FleetHelpers.MultipartiteOrder
open Finset
variable {I B : Type*} [DecidableEq I]

/-- In a complete tripartite orientation the forbidden induced directed square
alternates between two blocks. -/
def SquareFree (c : I → B) (r : I → I → Prop) : Prop :=
  ∀ i j k z,c i=c k → c j=c z → r i j → r j k → r k z → r z i → False

def AtMostTwo (c : I → B) (s : Finset I) : Prop :=
  ∀ i∈s,∀ j∈s,∀ k∈s,c i≠c j → c k≠c j → c i=c k

omit [DecidableEq I] in
theorem two_parts (c : I → B) (p q : B) (s : Finset I)
    (inside : ∀ i∈s,c i=p ∨ c i=q) : AtMostTwo c s := by
  intro i hi j hj k hk ij kj
  rcases inside i hi with ei|ei <;> rcases inside j hj with ej|ej <;>
    rcases inside k hk with ek|ek <;> grind

omit [DecidableEq I] in
/-- In any induced two-part subgraph a vertex of minimum outdegree either
is a sink, or each of its outgoing neighbors is a sink. -/
theorem sink (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : SquareFree c r)
    (s : Finset I) (ne : s.Nonempty) (colors : AtMostTwo c s) :
    ∃ i∈s,∀ j∈s,¬r i j := by
  classical
  let N : I → Finset I := fun i=>s.filter (r i)
  obtain ⟨i,hi,least⟩ := exists_min_image s (fun i=>(N i).card) ne
  by_cases stop : ∀ j∈s,¬r i j
  · exact ⟨i,hi,stop⟩
  push Not at stop
  obtain ⟨j,hj,ij⟩ := stop
  refine ⟨j,hj,?_⟩
  intro k hk jk
  have dif {a b : I} (e : r a b) : c a≠c b := fun h=>inside h e
  have ik := colors i hi j hj k hk (dif ij) (Ne.symm (dif jk))
  have sub : N k ⊆ N i := by
    intro z hz
    obtain ⟨hs,kz⟩ := mem_filter.mp hz
    have jz := colors j hj k hk z hs (dif jk) (Ne.symm (dif kz))
    apply mem_filter.mpr
    refine ⟨hs,?_⟩
    rcases across (by rw [← jz]; exact dif ij : c i≠c z) with iz|zi
    · exact iz
    · exact (free i j k z ik jz ij jk kz zi).elim
  have jt : j∈N i := mem_filter.mpr ⟨hj,ij⟩
  have jn : j∉N k := fun h=>asym jk (mem_filter.mp h).2
  have proper : N k ⊂ N i := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    intro eq
    rw [eq] at jn
    exact jn jt
  exact (Nat.not_lt_of_ge (least k hk)) (card_lt_card proper)

theorem order_on (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : SquareFree c r)
    (s : Finset I) : AtMostTwo c s →
    ∃ l : List I,l.Nodup ∧ SinkOrder.Reverse r l ∧ ∀ i,i∈l ↔ i∈s := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro colors
    by_cases existsPoint : s.Nonempty
    · obtain ⟨i,hi,stop⟩ := sink c r asym inside across free s existsPoint colors
      obtain ⟨l,uniq,ord,mem⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj k hk z hz => colors j (mem_of_mem_erase hj) k (mem_of_mem_erase hk) z (mem_of_mem_erase hz))
      refine ⟨i::l,List.nodup_cons.mpr ⟨?_,uniq⟩,⟨?_,ord⟩,?_⟩
      · intro h
        exact notMem_erase i s ((mem i).mp h)
      · intro j hj
        exact stop j (mem_of_mem_erase ((mem j).mp hj))
      · intro j
        simp only [List.mem_cons,mem j,mem_erase]
        by_cases eq : j=i
        · subst j
          simp [hi]
        · simp [eq]
    · have empty := not_nonempty_iff_eq_empty.mp existsPoint
      subst s
      exact ⟨[],by simp,(by trivial : SinkOrder.Reverse r []),by simp⟩


#print axioms sink
#print axioms order_on
end FleetHelpers.MultipartiteOrder
