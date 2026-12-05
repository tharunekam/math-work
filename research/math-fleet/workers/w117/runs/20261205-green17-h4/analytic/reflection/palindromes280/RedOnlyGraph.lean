import CanonicalMirror280

/-! Original 17-term progressions impose an edge condition on the positions that are red only on one side of the reflection. -/
namespace Green17Mirror280
open Green17Dyadic

def RedOnly (r : Fin 278 → Bool) (x : Nat) : Prop :=
  x<278 ∧ bit r x=true ∧ bit r (277-x)=false

def Edge (u v : Nat) : Prop :=
  ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧
    ∃ i j : Fin 17, i≠j ∧ u=a+i.val*d ∧ 277-v=a+j.val*d

theorem graph_obstruction (hu : reflected.Unsat) (r : Fin 278 → Bool)
    (hr : RedFree r) (hb : BlueFree r) (bad : ¬Conclusion r) :
    ∃ u v : Nat, RedOnly r u ∧ RedOnly r v ∧ Edge u v := by
  obtain ⟨a,d,hd,fit,_,i,j,ne,ir,ib,jb,jr⟩ := oriented_gap hu r hr hb bad
  have il : i.val*d≤16*d := Nat.mul_le_mul_right d (by have := i.isLt;omega)
  have jl : j.val*d≤16*d := Nat.mul_le_mul_right d (by have := j.isLt;omega)
  have rev : 277-(277-(a+j.val*d))=a+j.val*d := by omega
  exact ⟨a+i.val*d,277-(a+j.val*d),⟨by omega,ir,ib⟩,
    ⟨by omega,jr,by rwa [rev]⟩,a,d,hd,fit,i,j,ne,rfl,rev⟩

theorem endpoint_of_independent_red_only (hu : reflected.Unsat) (r : Fin 278 → Bool)
    (hr : RedFree r) (hb : BlueFree r)
    (independent : ∀ u v, RedOnly r u → RedOnly r v → ¬Edge u v) : Conclusion r := by
  by_contra bad
  obtain ⟨u,v,lhs,rhs,edge⟩ := graph_obstruction hu r hr hb bad
  exact independent u v lhs rhs edge

#print axioms graph_obstruction
#print axioms endpoint_of_independent_red_only
end Green17Mirror280
