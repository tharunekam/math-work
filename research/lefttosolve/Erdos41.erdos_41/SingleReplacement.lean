module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.SingleReplacement
open ListTripleBridge

def Extension (P : Nat → Prop) (x a : Nat) := P a ∨ a=x
def NewSite (P : Nat → Prop) (x z : Nat) :=
  ∃ a, Extension P x a ∧ z=x+a

private theorem members {P : Nat → Prop} {x y z : Nat} (hx : P x) (hy : P y) (hz : P z) :
    ∀ a, a∈[x,y,z] → P a := by
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl <;> assumption

private theorem pair_read {P : Nat → Prop} (uq : Unique P) {a b c d : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (eq : a+d=b+c) :
    a=b ∨ a=c := by
  have perm := uq [a,a,d] [a,b,c] (members ha ha hd) (members ha hb hc) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have pair : [a,d].Perm [b,c] := perm.cons_inv
  simpa only [List.mem_cons,List.not_mem_nil,or_false] using
    pair.mem_iff.mp (show a∈[a,d] from .head _)

private theorem triple_read {P : Nat → Prop} (uq : Unique P) {x b c : Nat}
    (hx : P x) (hb : P b) (hc : P c) (eq : x+x+x=b+b+c) :
    x=b ∨ x=c := by
  have perm := uq [x,x,x] [b,b,c] (members hx hx hx) (members hb hb hc) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have m := perm.mem_iff.mp (show x∈[x,x,x] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with h|h|h
  · exact Or.inl h
  · exact Or.inl h
  · exact Or.inr h

/-- In a single-vertex replacement the two sets of pair sums incident to
the changed vertices have at most one common site, including doubled sums. -/
theorem at_most_one {P : Nat → Prop} {x y r s : Nat} (xy : x≠y)
    (ux : Unique (Extension P x)) (uy : Unique (Extension P y))
    (rx : NewSite P x r) (ry : NewSite P y r)
    (sx : NewSite P x s) (sy : NewSite P y s) : r=s := by
  obtain ⟨a,ha,ea⟩ := rx
  obtain ⟨b,hb,eb⟩ := ry
  obtain ⟨c,hc,ec⟩ := sx
  obtain ⟨d,hd,ed⟩ := sy
  rcases Classical.em (r=s) with eq|ne
  · exact eq
  · exfalso
    have left : a=x ∨ c=x := by
      rcases ha with pa|ax
      · rcases hc with pc|cx
        · have h := pair_read uy hb (Or.inl pa) hd (Or.inl pc) (by omega)
          omega
        · exact Or.inr cx
      · exact Or.inl ax
    have right : b=y ∨ d=y := by
      rcases hb with pb|by_
      · rcases hd with pd|dy
        · have h := pair_read ux ha (Or.inl pb) hc (Or.inl pd) (by omega)
          omega
        · exact Or.inr dy
      · exact Or.inl by_
    rcases left with ax|cx <;> rcases right with by_|dy
    · omega
    · have pb : P b := by rcases hb with pb|by_; exact pb; omega
      have h := triple_read ux (Or.inr rfl) (Or.inl pb) hc (by omega)
      omega
    · have pd : P d := by rcases hd with pd|dy; exact pd; omega
      have h := triple_read ux (Or.inr rfl) (Or.inl pd) ha (by omega)
      omega
    · omega

end Erdos41.SingleReplacement
#print axioms Erdos41.SingleReplacement.at_most_one
