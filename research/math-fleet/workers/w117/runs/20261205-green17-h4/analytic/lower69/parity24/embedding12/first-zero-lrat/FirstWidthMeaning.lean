import FirstZeroMeaning
import FirstWidthRaw

namespace Green17FirstZero

def FreeAt (width : Nat) (g : Nat → Bool) (m : Nat) (color : Bool) : Prop :=
  ∀ a d : Nat, 0<d → a+m*d<width → ¬∀j : Fin (m+1),g (a+j.val*d)=color

theorem restrict_free {width upper m : Nat} {g : Nat → Bool} {p : Bool}
    (fit : width≤upper) (free : FreeAt upper g m p) : FreeAt width g m p :=
  fun a d dp room => free a d dp (Nat.lt_of_lt_of_le room fit)

theorem monotone_population (g : Nat → Bool) : Monotone (population g) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [population]
  omega

theorem geometricAt_meets {width m : Nat} {p : Bool} {g : Nat → Bool} (size : width≤139)
    (free : FreeAt width g m (!p)) {c : Clause} (hc : c∈geometricAt width m p) : meets g c := by
  obtain ⟨q,_,row⟩:=List.mem_flatMap.mp hc
  obtain ⟨a,am,rfl⟩:=List.mem_map.mp row
  have lim:=List.mem_range.mp am
  obtain ⟨j,jh⟩:=Classical.not_forall.mp (free a (q+1) (by omega) (by omega))
  have hit : g (a+j.val*(q+1))=p := by cases p <;> cases e : g (a+j.val*(q+1)) <;> simp_all
  have bound : j.val*(q+1)≤m*(q+1) := Nat.mul_le_mul_right _ (by have := j.isLt;omega)
  exact List.any_eq_true.mpr ⟨(.cell (a+j.val*(q+1)),p),List.mem_map.mpr
    ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩,by simp [read_cell g (by omega : a+j.val*(q+1)<139),hit]⟩

theorem width_lower {width : Nat} {g : Nat → Bool} (within : width≤139)
    (numeric : (sourceAt width).Unsat)
    (red : FreeAt width g 2 true) (blue : FreeAt width g 16 false)
    (first : g 0=true) (second : g 1=true) : 13≤population g width := by
  by_contra bad
  have lo : ¬13≤population g width := bad
  have zero : read g (address .bot)=false := rfl
  have one : read g (address .top)=true := rfl
  have ctx : ∀c∈endsAt width, meets g c := by
    intro c h
    simp [endsAt] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;>
      simp [meets,pos,neg,zero,one,read_cell,read_count,within,lo,first,second]
  have all : ∀ c∈rowsAt width, meets g c := by
    intro c hc
    simp [rowsAt] at hc
    rcases hc with a|b|t|e
    · exact geometricAt_meets within (by simpa using red) a
    · exact geometricAt_meets within (by simpa using blue) b
    · obtain ⟨i,im,cls⟩ := List.mem_flatMap.mp t
      obtain ⟨k,km,row⟩ := List.mem_flatMap.mp cls
      have il:=List.mem_range.mp im
      have kl:=List.mem_range.mp km
      exact transition_meets g (by omega) (by omega) (by omega) (by omega) row
    · exact ctx _ e
  have value : (sourceAt width).eval (read g)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c hm
    change c∈(((rowsAt width).map encode).filter keep).toArray at hm
    have h : c∈((rowsAt width).map encode).filter keep := by simpa using hm
    obtain ⟨row,m,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
    simpa [Std.Sat.CNF.Clause.eval,encode,meets,List.any_map,Function.comp_def] using all row m
  exact Bool.noConfusion ((numeric _).symm.trans value)

#print axioms width_lower
end Green17FirstZero
