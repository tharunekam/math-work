module
prelude
public import DifferenceGraph
public import FullPairWindows
public import Init.Omega

@[expose] public section
namespace Erdos41.FourTermShiftMatching
open DifferenceGraph

/-- Past the reflected copy, the intersection of the two entire translated
difference sets reads the original integer set exactly. -/
theorem tail_readout (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {a b : Nat} {z : Int} (ha : P a) (hb : P b) (ne : a≠b)
    (late : (a:Int)+b<z) :
    (Difference P (z-a) ∧ Difference P (z-b)) ↔
      ∃ n : Nat, P n ∧ z=n := by
  constructor
  · intro ⟨da,db⟩
    rcases common_neighbor P hP hb ha (fun e => ne e.symm)
        (x:=(a:Int)) (y:=(b:Int)) (z:=z) rfl da db with ⟨u,hu,ez⟩ | ⟨v,_,ez⟩
    · exact ⟨u,hu,by omega⟩
    · omega
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,a,hu,ha,rfl⟩,⟨u,b,hu,hb,rfl⟩⟩

/-- Three distinct old translates of the entire difference set recover P
at every integer, including the initial segment and negative integers. -/
theorem three_readout (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {a b c : Nat} {z : Int} (ha : P a) (hb : P b) (hc : P c)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (Difference P (z-a) ∧ Difference P (z-b) ∧ Difference P (z-c)) ↔
      ∃ n : Nat, P n ∧ z=n := by
  constructor
  · rintro ⟨⟨u,v,hu,hv,e⟩,⟨p,q,hp,hq,f⟩,⟨r,s,hr,hs,g⟩⟩
    apply Classical.byContradiction
    intro absent
    have av : a≠v := fun eq => absent ⟨u,hu,by omega⟩
    have uv : u≠v := fun eq => absent ⟨a,ha,by omega⟩
    have one := FullPairWindows.signed_fiber P hP ha hu hv hb hp hq av uv (by omega)
    have two := FullPairWindows.signed_fiber P hP ha hu hv hc hr hs av uv (by omega)
    omega
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,a,hu,ha,rfl⟩,⟨u,b,hu,hb,rfl⟩,⟨u,c,hu,hc,rfl⟩⟩

private theorem support (P : Nat → Prop) {x u v : Nat} (hx : P x) (hu : P u)
    (hv : P v) : ∀ n, n∈[x,u,v] → P n := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl <;> assumption

/-- Outside A-A even a single common positive occurrence recovers the
whole two-versus-two row (with the negative pair sorted). -/
theorem common_positive (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {a b c d u v w : Nat} {t : Int}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hu : P u) (hv : P v) (hw : P w)
    (cd : c≤d) (vw : v≤w) (outside : ¬Difference P t)
    (h : (a:Int)+b-c-d=t) (other : (a:Int)+u-v-w=t) :
    b=u ∧ c=v ∧ d=w := by
  have bc : b≠c := fun eq => outside ⟨a,d,ha,hd,by omega⟩
  have bd : b≠d := fun eq => outside ⟨a,c,ha,hc,by omega⟩
  have same := hP [b,v,w] [u,c,d] (support _ hb hv hw) (support _ hu hc hd) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have bm := same.mem_iff.mp (show b∈[b,v,w] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  have bu : b=u := by omega
  subst u
  have tail := same.cons_inv
  have vm := tail.mem_iff.mp (show v∈[v,w] by simp)
  have cm := tail.mem_iff.mpr (show c∈[c,d] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vm cm
  exact ⟨rfl,by omega,by omega⟩

/-- Shared negative occurrences have the same rigidity by sign reversal. -/
theorem common_negative (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {a b c d u v w : Nat} {t : Int}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (hu : P u) (hv : P v) (hw : P w)
    (ab : a≤b) (uv : u≤v) (outside : ¬Difference P t)
    (h : (a:Int)+b-c-d=t) (other : (u:Int)+v-c-w=t) :
    d=w ∧ a=u ∧ b=v := by
  have negative : ¬Difference P (-t) := by
    rintro ⟨p,q,hp,hq,eq⟩
    exact outside ⟨q,p,hq,hp,by omega⟩
  exact common_positive P hP hc hd ha hb hw hu hv ab uv negative (by omega) (by omega)

end Erdos41.FourTermShiftMatching
#print axioms Erdos41.FourTermShiftMatching.tail_readout
#print axioms Erdos41.FourTermShiftMatching.three_readout
#print axioms Erdos41.FourTermShiftMatching.common_positive
#print axioms Erdos41.FourTermShiftMatching.common_negative
