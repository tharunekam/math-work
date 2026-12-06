import BoundaryRaw
import FirstZeroCatalogue

/-! A sparse half that hits both original boundary progressions is forced to have one exact shape. -/
namespace Green17FirstZero.Boundary
open Green17Embed12.Catalogue

private theorem band_meets (g : Nat → Bool) (s w : Nat) (fit : s+w≤139)
    (h : ∃j : Nat,j<w ∧ g (s+j)=true) : meets g (band s w) := by
  obtain ⟨j,bound,red⟩:=h
  exact List.any_eq_true.mpr ⟨pos (.cell (s+j)),List.mem_map.mpr ⟨j,List.mem_range.mpr bound,rfl⟩,
    by simp [pos,read_cell g (show s+j<139 by omega),red]⟩

theorem corner_shape (closed : source.Unsat)
    (g : Nat → Bool) (loc : Local g) (size : Green17FirstZero.population g 139=12)
    (front : ∃i : Nat,i<9 ∧ g i=true)
    (back : ∃i : Nat,131≤i ∧ i<139 ∧ g i=true) : Identifies g points := by
  classical
  by_contra other
  have bounded : ∀i∈points,i<139 := by
    intro i hi
    simp [points] at hi
    omega
  have red_block : ¬∀i∈points,g i=true := fun allRed =>
    other (identify (by omega) (by decide) (by decide) bounded allRed)
  have lo : meets g (band 0 9) :=
    band_meets g 0 9 (by decide) (by simpa using front)
  have hi : meets g (band 131 8) := by
    obtain ⟨i,il,ir,red⟩:=back
    apply band_meets g 131 8 (by decide)
    exact ⟨i-131,by omega,by simpa only [show 131+(i-131)=i by omega] using red⟩
  have all : ∀c∈physical,meets g c := by
    intro c hc
    simp only [physical,List.mem_append] at hc
    rcases hc with red|blue|steps|windows|rest
    · exact geometry_meets (by simpa using free_red loc) red
    · exact geometry_meets (by simpa using free_blue loc) blue
    · exact all_transitions g steps
    · exact windows_real loc (by omega) windows
    · simp only [context,List.mem_cons,List.not_mem_nil,or_false] at rest
      have bot : read g (address .bot)=false := rfl
      have top : read g (address .top)=true := rfl
      rcases rest with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · simp [meets,pos,top]
      · simp [meets,neg,bot]
      · simp [meets,neg,read_count,size]
      · simp [meets,pos,read_count,size]
      · exact lo
      · exact hi
      · exact block_real bounded red_block
  have ok : source.eval (read g)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hc
    change c∈((physical.map encode).filter keep).toArray at hc
    have h : c∈(physical.map encode).filter keep := by simpa using hc
    obtain ⟨row,mem,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
    simpa [Std.Sat.CNF.Clause.eval,encode,meets,List.any_map,Function.comp_def] using all row mem
  exact Bool.noConfusion ((closed _).symm.trans ok)

#print axioms corner_shape
end Green17FirstZero.Boundary
