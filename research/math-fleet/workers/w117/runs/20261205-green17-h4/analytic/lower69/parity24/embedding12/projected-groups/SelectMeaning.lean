import SelectRaw
import Embed12Rules

/-! Interpret the exact selected signed cube on the original 278-point coloring. -/
namespace Green17Projected

def Matches (f : Nat → Bool) (c : List Int) := ∀l∈c,f (cell l)=required l
def Physical (c : List Int) := ∀l∈c,cell l<278
def val (f : Nat → Bool) (j v : Nat) := if v<278 then f v else decide (v=278+j)
def satRow (f : Nat → Bool) (c : Clause) := c.any (fun q=>f q.1==q.2)=true

private theorem red_geom {g : Nat → Bool} (m : Green17Embed12.Coloring g) :
    ∀ a d : Nat,0<d → a+2*d<278 → ¬∀j : Fin 3,g (a+j.val*d)=true := by
  intro a d dp room all
  exact m.free a d dp room (by simpa using all 0) (by simpa using all 1) (by simpa using all 2)

private theorem blue_geom {g : Nat → Bool} (m : Green17Embed12.Coloring g) :
    ∀ a d : Nat,0<d → a+16*d<278 → ¬∀j : Fin 17,g (a+j.val*d)=false := by
  intro a d dp room all
  obtain ⟨j,jb,h⟩:=m.hit a d dp room
  exact Bool.noConfusion (h.symm.trans (all ⟨j,jb⟩))

private theorem geometry_satisfied {f : Nat → Bool} {m : Nat} {p : Bool} (j : Nat)
    (free : ∀a d : Nat,0<d → a+m*d<278 → ¬∀t : Fin (m+1),f (a+t.val*d)=(!p))
    {c : Clause} (hc : c∈geometry m p) : satRow (val f j) c := by
  obtain ⟨d,_,h⟩:=List.mem_flatMap.mp hc
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp h
  have hb:=List.mem_range.mp ha
  obtain ⟨t,hh⟩:=Classical.not_forall.mp (free a (d+1) (by omega) (by omega))
  have bit : f (a+t.val*(d+1))=p := by cases p <;> cases e:f (a+t.val*(d+1)) <;> simp_all
  have le:=Nat.mul_le_mul_right (d+1) (show t.val≤m by omega)
  exact List.any_eq_true.mpr ⟨(a+t.val*(d+1),p),List.mem_map.mpr
    ⟨t.val,List.mem_range.mpr t.isLt,rfl⟩,by simp [val,show a+t.val*(d+1)<278 by omega,bit]⟩

theorem original_exclusions (xs : List (List Int)) (closed : (source xs).Unsat)
    (f : Nat → Bool) (m : Green17Embed12.Coloring f) (j : Nat) (fit : j<xs.length)
    (legal : Physical (xs[j]?.getD [])) : ¬Matches f (xs[j]?.getD []) := by
  intro hm
  have every : ∀c∈rows xs,satRow (val f j) c := by
    intro c hc
    simp only [rows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hc
    rcases hc with h|single|rest
    · rcases List.mem_append.mp h with h|h
      · exact geometry_satisfied j (by simpa using red_geom m) h
      · exact geometry_satisfied j (by simpa using blue_geom m) h
    · subst c
      exact List.any_eq_true.mpr ⟨(278+j,true),List.mem_map.mpr
        ⟨j,List.mem_range.mpr fit,rfl⟩,by simp [val]⟩
    · obtain ⟨i,_,group⟩:=List.mem_flatMap.mp rest
      obtain ⟨l,mem,rfl⟩:=List.mem_map.mp group
      by_cases eqn : i=j
      · subst i
        simp [satRow,val,legal l mem,hm l mem]
      · simp [satRow,val,eqn]
  have yes : (source xs).eval (val f j)=true := by
    apply Array.all_eq_true_iff_forall_mem.mpr
    intro c member
    change c∈(rows xs).toArray at member
    simpa [satRow,Std.Sat.CNF.Clause.eval] using every c (by simpa using member)
  exact Bool.noConfusion ((closed _).symm.trans yes)

#print axioms original_exclusions
end Green17Projected
