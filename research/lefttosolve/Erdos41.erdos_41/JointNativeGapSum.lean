module
prelude
public import CrossPairProgressions
public import SignedFullGapSlices

@[expose] public section
namespace Erdos41.JointNativeGapSum
open ListTripleBridge CrossPairProgressions SignedFullGapSlices

/-- Each positive native shift of the full pair-sum set has its prescribed translate. -/
def Slice (P : Nat → Prop) : Prop :=
  ∀ {a b n : Nat},P a → P b → b<a → InTwo P n → InTwo P (n+(a-b)) →
    ∃ z,P z ∧ n=b+z

theorem slice_of_unique {P : Nat → Prop} (B : Unique P) : Slice P := by
  intro a b n ha hb pos first second
  obtain ⟨z,hz,eq,_⟩ := adjacency B hb ha (Nat.ne_of_lt pos) first second (by omega)
  exact ⟨z,hz,eq⟩

private theorem support {P : Nat → Prop} {i j k : Nat} (hi : P i) (hj : P j) (hk : P k) :
    ∀ v∈[i,j,k],P v := by
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl <;> assumption

/-- Exact mixed slice at a true old pair sum. Either old site can serve as the low endpoint. -/
theorem mixed {P : Nat → Prop} (B : Unique P) {a b n : Nat}
    (ha : P a) (hb : P b) (pos : 0<n) :
    Gap P n ∧ InTwo P (n+a+b) ↔ P (n+a) ∨ P (n+b) := by
  constructor
  · rintro ⟨⟨_,l,hl,hg⟩,r,s,hr,hs,eq⟩
    have perm := B [l+n,a,b] [l,r,s] (support hg ha hb) (support hl hr hs)
      rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
    have mem := perm.mem_iff.mpr (show l∈[l,r,s] from .head _)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    have alt : l=a ∨ l=b := by omega
    rcases alt with left | right
    · exact Or.inl ((show l+n=n+a by omega) ▸ hg)
    · exact Or.inr ((show l+n=n+b by omega) ▸ hg)
  · rintro (hit | hit)
    · exact ⟨⟨pos,a,ha,(show n+a=a+n by omega) ▸ hit⟩,n+a,b,hit,hb,rfl⟩
    · exact ⟨⟨pos,b,hb,(show n+b=b+n by omega) ▸ hit⟩,n+b,a,hit,ha,by omega⟩

private theorem minimum {P : Nat → Prop} (u : Nat) :
    P u → ∃ m,P m ∧ ∀ x,P x → m≤x := by
  apply Nat.strongRecOn (motive := fun n => P n → ∃ m,P m ∧ ∀ x,P x → m≤x) u
  intro n ih hn
  by_cases small : ∃ j,j<n ∧ P j
  · obtain ⟨j,lt,hj⟩ := small
    exact ih j lt hj
  · exact ⟨n,hn,fun j hj => by
      by_cases lt : j<n
      · exact False.elim (small ⟨j,lt,hj⟩)
      · omega⟩

private theorem low_le {P : Nat → Prop} (law : Slice P) {m a b c d : Nat}
    (hm : P m) (least : ∀ x,P x → m≤x) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (ba : b<a) (dc : d<c) (same : a-b=c-d) : d≤b := by
  have left : InTwo P (b+m) := ⟨b,m,hb,hm,rfl⟩
  have right : InTwo P (b+m+(c-d)) := ⟨a,m,ha,hm,by omega⟩
  obtain ⟨z,hz,eq⟩ := law hc hd dc left right
  have := least z hz
  omega

private theorem same_low {P : Nat → Prop} (law : Slice P) {m a b c d : Nat}
    (hm : P m) (least : ∀ x,P x → m≤x) (ha : P a) (hb : P b) (hc : P c) (hd : P d)
    (ba : b<a) (dc : d<c) (same : a-b=c-d) : b=d :=
  Nat.le_antisymm (low_le law hm least hc hd ha hb dc ba same.symm)
    (low_le law hm least ha hb hc hd ba dc same)

private theorem two {P : Nat → Prop} (law : Slice P) {m x y z w : Nat}
    (hm : P m) (least : ∀ a,P a → m≤a) (hx : P x) (hy : P y) (hz : P z) (hw : P w)
    (eq : x+y=z+w) : ([x,y] : List Nat).Perm [z,w] := by
  by_cases same : x=z
  · have yy : y=w := by omega
    subst z
    subst w
    exact .refl _
  · have xy : x=w := by
      by_cases lt : x<z
      · exact same_low law hm least hz hx hy hw lt (by omega) (by omega)
      · have zy := same_low law hm least hx hz hw hy (by omega) (by omega) (by omega)
        omega
    have yz : y=z := by omega
    subst w
    subst z
    exact .swap _ _ []

private theorem oriented {P : Nat → Prop} (law : Slice P) {m a b c d e f : Nat}
    (hm : P m) (least : ∀ u,P u → m≤u) (ha : P a) (hb : P b) (hc : P c)
    (hd : P d) (he : P e) (hf : P f) (lt : d<a) (eq : a+b+c=d+e+f) :
    ([a,b,c] : List Nat).Perm [d,e,f] := by
  have p : InTwo P (b+c) := ⟨b,c,hb,hc,rfl⟩
  have q : InTwo P (b+c+(a-d)) := ⟨e,f,he,hf,by omega⟩
  obtain ⟨z,hz,bz⟩ := law ha hd lt p q
  have left := two law hm least hb hc hd hz bz
  have right := two law hm least he hf ha hz (by omega)
  exact (List.Perm.cons a left).trans ((List.Perm.swap _ _ _).trans (List.Perm.cons d right).symm)

private theorem as_three : ∀ l : List Nat,l.length=3 → ∃ a b c,l=[a,b,c]
  | [], h => by simp at h
  | [_], h => by simp at h
  | [_,_], h => by simp at h
  | [a,b,c], _ => ⟨a,b,c,rfl⟩
  | _::_::_::_::_, h => by simp only [List.length_cons] at h; omega

/-- The pair-sum slice alone characterizes B₃ on naturals, with no finiteness or prior Sidon assumption. -/
theorem iff_slice (P : Nat → Prop) : Unique P ↔ Slice P := by
  refine ⟨slice_of_unique,?_⟩
  intro law ls rs oldL oldR lenL lenR eq
  obtain ⟨a,b,c,rfl⟩ := as_three ls lenL
  obtain ⟨d,e,f,rfl⟩ := as_three rs lenR
  have ha := oldL a (.head _)
  have hb := oldL b (.tail _ (.head _))
  have hc := oldL c (.tail _ (.tail _ (.head _)))
  have hd := oldR d (.head _)
  have he := oldR e (.tail _ (.head _))
  have hf := oldR f (.tail _ (.tail _ (.head _)))
  obtain ⟨m,hm,least⟩ := minimum a ha
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero] at eq
  by_cases same : a=d
  · subst d
    exact List.Perm.cons a (two law hm least hb hc he hf (by omega))
  · by_cases lt : d<a
    · exact oriented law hm least ha hb hc hd he hf lt (by omega)
    · exact (oriented law hm least hd he hf ha hb hc (by omega) (by omega)).symm

end Erdos41.JointNativeGapSum
#print axioms Erdos41.JointNativeGapSum.slice_of_unique
#print axioms Erdos41.JointNativeGapSum.mixed
#print axioms Erdos41.JointNativeGapSum.iff_slice
