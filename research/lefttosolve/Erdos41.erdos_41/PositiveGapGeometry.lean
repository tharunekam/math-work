module
prelude
public import ListTripleBridge

@[expose] public section
namespace Erdos41.PositiveGapGeometry

private theorem support {P : Nat → Prop} {a b c : Nat}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x, x ∈ [a,b,c] → P x := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> assumption

private theorem heads {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d e f : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f) (hs : a+b+c=d+e+f) :
    (a=d ∨ a=e ∨ a=f) ∧ (b=d ∨ b=e ∨ b=f) ∧ (c=d ∨ c=e ∨ c=f) := by
  have perm : ([a,b,c] : List Nat).Perm [d,e,f] :=
    hP _ _ (support ha hb hc) (support hd he hf) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have atA := perm.mem_iff.mp (show a ∈ [a,b,c] from .head _)
  have atB := perm.mem_iff.mp (show b ∈ [a,b,c] from .tail _ (.head _))
  have atC := perm.mem_iff.mp (show c ∈ [a,b,c] from .tail _ (.tail _ (.head _)))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at atA atB atC
  exact ⟨atA,atB,atC⟩

/-- An equality of nonzero directed gaps pins both endpoints. -/
theorem gap_unique {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (different : a ≠ b) (hs : a+d=c+b) : a=c ∧ b=d := by
  have perm : ([a,a,d] : List Nat).Perm [a,c,b] :=
    hP _ _ (support ha ha hd) (support ha hc hb) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have ha' := perm.cons_inv.mem_iff.mp (show a ∈ [a,d] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha'
  omega

/-- All positive old-gap Schur triples consist of the two successive arcs of
one ascending three-vertex path, in either order, and its outside arc. -/
theorem schur_chain {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d e f : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f) (hab : a<b) (hcd : c<d) (hef : e<f)
    (hs : b+d+e=a+c+f) :
    (e=a ∧ b=c ∧ d=f) ∨ (e=c ∧ d=a ∧ b=f) := by
  have h := heads hP hb hd he ha hc hf hs
  omega

theorem no_double_gap {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {x y k : Nat} (hk : 0<k) (hx : P x) (hxk : P (x+k))
    (hy : P y) (hyk : P (y+2*k)) : False := by
  have h := schur_chain hP hx hxk hx hxk hy hyk (by omega) (by omega) (by omega) (by omega)
  omega

/-- Two distinct directed gaps separated by an old shift share a positive
endpoint or share a negative endpoint. -/
theorem old_adjacent {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d p q : Nat} (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (hp : P p) (hq : P q) (hab : a≠b) (hcd : c≠d) (hpq : p≠q)
    (hs : c+b+q=d+a+p) : a=c ∨ b=d := by
  have h := heads hP hc hb hq hd ha hp hs
  omega

/-- Transfer one nonzero old shift from one directed gap to its companion.
For two pairs with disjoint positive/negative supports, the only possible
results exchange the two negative endpoints or the two positive endpoints. -/
theorem transfer_rectangle {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d a' b' c' d' p q : Nat}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (ha' : P a') (hb' : P b') (hc' : P c') (hd' : P d') (hp : P p) (hq : P q)
    (hab : a≠b) (had : a≠d) (hcb : c≠b) (hcd : c≠d)
    (hab' : a'≠b') (hcd' : c'≠d') (hpq : p≠q)
    (hl : a'+b+q=b'+a+p) (hr : c+d'+q=d+c'+p) :
    (a'=a ∧ b'=d ∧ c'=c ∧ d'=b) ∨ (a'=c ∧ b'=b ∧ c'=a ∧ d'=d) := by
  have left := old_adjacent hP ha hb ha' hb' hp hq hab hab' hpq hl
  have right := old_adjacent hP hc' hd' hc hd hp hq hcd' hcd hpq hr
  rcases left with l | l <;> rcases right with r | r
  · have pin := gap_unique hP hb hb' hd' hd (by omega) (by omega)
    omega
  · have pin := gap_unique hP hb hb' hc hc' (by omega) (by omega)
    omega
  · have pin := gap_unique hP ha' ha hd' hd (by omega) (by omega)
    omega
  · have pin := gap_unique hP ha' ha hc hc' (by omega) (by omega)
    omega

end Erdos41.PositiveGapGeometry

#print axioms Erdos41.PositiveGapGeometry.gap_unique
#print axioms Erdos41.PositiveGapGeometry.schur_chain
#print axioms Erdos41.PositiveGapGeometry.no_double_gap
#print axioms Erdos41.PositiveGapGeometry.old_adjacent
#print axioms Erdos41.PositiveGapGeometry.transfer_rectangle
