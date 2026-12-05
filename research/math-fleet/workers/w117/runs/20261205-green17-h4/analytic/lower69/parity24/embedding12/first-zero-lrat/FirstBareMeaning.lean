import FirstBareRaw
import FirstZeroMeaning

namespace Green17FirstZero

theorem unrestricted_adjacent_lower {g : Nat → Bool} (numeric : sourceBare.Unsat)
    (red : Free g 2 true) (blue : Free g 16 false)
    (left : g 0=true) (next : g 1=true) : 13≤population g 139 := by
  by_contra bad
  have lo : ¬13≤population g 139 := bad
  have zero : read g (address .bot)=false := rfl
  have one : read g (address .top)=true := rfl
  have ctx : ∀c∈context 1, c≠[neg (.cell 138)] → meets g c := by
    intro c member ne
    simp [context] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact False.elim (ne rfl) | simp [meets,pos,neg,zero,one,read_cell,read_count,lo,left,next]
  have all : ∀ c∈bareClauses, meets g c := by
    intro c hc
    obtain ⟨member,kept⟩ := List.mem_filter.mp hc
    have ne : c≠[neg (.cell 138)] := by simpa using kept
    simp [symbolic] at member
    rcases member with h|h|h|h
    · exact geometry_meets (by simpa using red) h
    · exact geometry_meets (by simpa using blue) h
    · exact all_transitions g h
    · exact ctx _ h ne
  have ok : sourceBare.eval (read g)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c member
    change c∈((bareClauses.map encode).filter keep).toArray at member
    have inside : c∈(bareClauses.map encode).filter keep := by simpa using member
    obtain ⟨row,rem,rfl⟩ := List.mem_map.mp (List.mem_filter.mp inside).1
    simpa [encode,meets,List.any_map,Function.comp_def] using all row rem
  exact Bool.noConfusion ((numeric _).symm.trans ok)

#print axioms unrestricted_adjacent_lower
end Green17FirstZero
