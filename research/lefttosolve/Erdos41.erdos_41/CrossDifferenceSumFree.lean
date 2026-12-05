module

prelude
public import PrefixTransplant
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.CrossDifferenceSumFree
open PrefixTransplant

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    Supported P [a,b,c] := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

/-- For any two disjoint colors of a B₃ set, the signed differences of an
element of the upper color and an element of the lower color form a
sum-free set, even when either summand is repeated. -/
theorem no_triangle {P : Nat → Prop} (unique : B3 P) (tag : Nat → Bool)
    (a b c x y z : Nat) (ha : P a) (hb : P b) (hc : P c)
    (hx : P x) (hy : P y) (hz : P z)
    (la : tag a=false) (lb : tag b=false) (lc : tag c=false)
    (tx : tag x=true) (ty : tag y=true) (tz : tag z=true) :
    (x:Int)-a+((y:Int)-b) ≠ (z:Int)-c := by
  intro eq
  have perm : [x,y,c].Perm [a,b,z] :=
    unique _ _ (supported hx hy hc) (supported ha hb hz) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have count := List.Perm.countP_eq tag perm
  simp [List.countP_eq_length_filter,la,lb,lc,tx,ty,tz] at count

/-- A signed displacement between disjoint colors determines both ends. -/
theorem unique_edge {P : Nat → Prop} (unique : B3 P) (tag : Nat → Bool)
    (a b x y : Nat) (ha : P a) (hb : P b) (hx : P x) (hy : P y)
    (la : tag a=false) (tx : tag x=true)
    (same : (x:Int)-a=(y:Int)-b) : x=y ∧ a=b := by
  have perm : [x,b,a].Perm [y,a,a] :=
    unique _ _ (supported hx hb ha) (supported hy ha ha) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have member := perm.mem_iff.mp (show x∈[x,b,a] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at member
  have ne : x≠a := by
    intro eq
    rw [eq,la] at tx
    contradiction
  have exy : x=y := member.resolve_right ne
  exact ⟨exy,by omega⟩

/-- If a whole modular base is present in the low color, the positive
quotients of any chosen lifts in the high color contain no Schur triple. -/
theorem quotients {P : Nat → Prop} (unique : B3 P) (tag : Nat → Bool)
    (v : Nat) (old lift q : Nat → Nat) (idx : List Nat)
    (present : ∀i∈idx,P (old i) ∧ P (lift i))
    (colors : ∀i∈idx,tag (old i)=false ∧ tag (lift i)=true)
    (relation : ∀i∈idx,lift i=old i+v*q i) :
    ∀i∈idx,∀j∈idx,∀k∈idx,q i+q j≠q k := by
  intro i hi j hj k hk equal
  have disjoint := no_triangle unique tag (old i) (old j) (old k) (lift i) (lift j) (lift k)
    (present i hi).1 (present j hj).1 (present k hk).1
    (present i hi).2 (present j hj).2 (present k hk).2
    (colors i hi).1 (colors j hj).1 (colors k hk).1
    (colors i hi).2 (colors j hj).2 (colors k hk).2
  have scaled : v*q i+v*q j=v*q k := by rw [←Nat.mul_add,equal]
  have ei := relation i hi
  have ej := relation j hj
  have ek := relation k hk
  apply disjoint
  omega

/-- Three distinct positive quotients under the successive (2,3,4)
bounds must already contain a Schur triple. -/
theorem three_tiers (a b c : Nat) (ap : 0<a) (bp : 0<b) (cp : 0<c)
    (aa : a≤2) (bb : b≤3) (cc : c≤4) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    ∃i∈[a,b,c],∃j∈[a,b,c],∃k∈[a,b,c],i+j=k := by
  by_cases haab : a+a=b
  · exact ⟨a,by simp,a,by simp,b,by simp,haab⟩
  by_cases haac : a+a=c
  · exact ⟨a,by simp,a,by simp,c,by simp,haac⟩
  by_cases habc : a+b=c
  · exact ⟨a,by simp,b,by simp,c,by simp,habc⟩
  by_cases hacb : a+c=b
  · exact ⟨a,by simp,c,by simp,b,by simp,hacb⟩
  by_cases hbba : b+b=a
  · exact ⟨b,by simp,b,by simp,a,by simp,hbba⟩
  by_cases hbbc : b+b=c
  · exact ⟨b,by simp,b,by simp,c,by simp,hbbc⟩
  by_cases hbca : b+c=a
  · exact ⟨b,by simp,c,by simp,a,by simp,hbca⟩
  by_cases hcca : c+c=a
  · exact ⟨c,by simp,c,by simp,a,by simp,hcca⟩
  by_cases hccb : c+c=b
  · exact ⟨c,by simp,c,by simp,b,by simp,hccb⟩
  omega

end Erdos41.CrossDifferenceSumFree
#print axioms Erdos41.CrossDifferenceSumFree.no_triangle
#print axioms Erdos41.CrossDifferenceSumFree.unique_edge
#print axioms Erdos41.CrossDifferenceSumFree.quotients
#print axioms Erdos41.CrossDifferenceSumFree.three_tiers
