module
prelude
public import ListTripleBridge
public import Init.Data.List.Pairwise
public import Init.Data.List.Erase
public import Init.Data.List.Nat.Range
public import Init.Data.List.Range
public import Init.Omega
public import Init.Grind
public import Init.GrindInstances.Ring.Int

@[expose] public section
namespace Erdos41.FullPairWindows

private theorem support (P : Nat → Prop) {x u v : Nat} (hx : P x) (hu : P u)
    (hv : P v) : ∀ n, n∈[x,u,v] → P n := by
  intro n hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl <;> assumption

/-- At an ordinary output the two positive roles can only be interchanged. -/
theorem signed_fiber (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    {x u v y p q : Nat} (hx : P x) (hu : P u) (hv : P v)
    (hy : P y) (hp : P p) (hq : P q) (hxv : x≠v) (huv : u≠v)
    (he : (x:Int)+u-v=(y:Int)+p-q) :
    v=q ∧ ((x=y ∧ u=p) ∨ (x=p ∧ u=y)) := by
  have hm := hP [x,u,q] [y,p,v] (support _ hx hu hq) (support _ hy hp hv) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have vm := hm.mem_iff.mpr (show v∈[y,p,v] by simp)
  have xm := hm.mem_iff.mp (show x∈[x,u,q] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at vm xm
  omega

/-- No separation is assumed between the old block and the pair endpoints.
The pair endpoints can be arbitrarily large and both signs are allowed. -/
theorem difference_window (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (old : List Nat) (pairs : List (Nat × Nat)) (L W H : Nat) (D : Int)
    (od : old.Nodup) (pd : pairs.Nodup)
    (os : ∀ x ∈ old, P x ∧ L≤x ∧ x≤L+W)
    (ps : ∀ r ∈ pairs, P r.1 ∧ P r.2 ∧ r.1≠r.2 ∧
      D≤(r.1:Int)-r.2 ∧ (r.1:Int)-r.2≤D+H) :
    (old.length-1)*pairs.length ≤ 2*(W+H+1) := by
  let tag (x u : Nat) : Nat := if x≤u then 0 else 1
  let offset (x : Nat) (r : Nat × Nat) := ((x:Int)+r.1-r.2-L-D).toNat
  let code (r : Nat × Nat) (x : Nat) := 2*offset x r+tag x r.1
  let codes (r : Nat × Nat) := (old.erase r.2).map (code r)
  have key {r s : Nat × Nat} {x y : Nat} (hr : r∈pairs) (hs : s∈pairs)
      (hx : x∈old.erase r.2) (hy : y∈old.erase s.2) (h : code r x=code s y) :
      r=s ∧ x=y := by
    obtain ⟨u,v⟩ := r
    obtain ⟨p,q⟩ := s
    obtain ⟨px,xl,xh⟩ := os _ (List.mem_of_mem_erase hx)
    obtain ⟨py,yl,yh⟩ := os _ (List.mem_of_mem_erase hy)
    obtain ⟨pu,pv,nu,lo,hi⟩ := ps _ hr
    obtain ⟨pp,pq,_,lo',hi'⟩ := ps _ hs
    change u≠v at nu
    change D≤(u:Int)-v at lo
    change D≤(p:Int)-q at lo'
    have nx : x≠v := fun eq => od.not_mem_erase (eq ▸ hx)
    have align : (x:Int)+u-v=(y:Int)+p-q ∧ (x≤u ↔ y≤p) := by
      change 2*((x:Int)+u-v-L-D).toNat+(if x≤u then 0 else 1)=
             2*((y:Int)+p-q-L-D).toNat+(if y≤p then 0 else 1) at h
      split at h <;> split at h <;> omega
    obtain ⟨vq,poss⟩ := signed_fiber P hP px pu pv py pp pq nx nu align.1
    have o := align.2
    have xu : x=y ∧ u=p := by omega
    obtain ⟨xy,up⟩ := xu
    exact ⟨Prod.ext up vq,xy⟩
  have nd : (pairs.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro r hr
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ (List.Nodup.erase r.2 od)
      intro x y hx hy ne he
      exact ne (key hr hr hx hy he).2
    · apply List.Pairwise.imp_of_mem _ pd
      intro r s hr hs ne a ha b hb he
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
      exact ne (key hr hs hx hy he).1
  have cover : pairs.flatMap codes ⊆ List.range (2*(W+H+1)) := by
    intro n hn
    obtain ⟨r,hr,hn'⟩ := List.mem_flatMap.mp hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn'
    have xs := os _ (List.mem_of_mem_erase hx)
    have rs := ps _ hr
    apply List.mem_range.mpr
    change 2*((x:Int)+r.1-r.2-L-D).toNat+(if x≤r.1 then 0 else 1)<2*(W+H+1)
    split <;> omega
  have size (rs : List (Nat × Nat)) : (old.length-1)*rs.length≤(rs.flatMap codes).length := by
    induction rs with
    | nil => simp
    | cons r tail ih =>
      have cost := List.le_length_erase (a:=r.2) (l:=old)
      simp only [List.flatMap_cons,List.length_append,codes,List.length_map,
        List.length_cons,Nat.mul_succ] at ih ⊢
      omega
  exact Nat.le_trans (size _) (by simpa only [List.length_range] using nd.length_le_of_subset cover)

private def rankOf (x u v : Nat) : Nat := if x≤u then 0 else if x≤v then 1 else 2

private theorem rank_spec (x u v : Nat) (_h : u≤v) :
    (rankOf x u v=0 ∧ x≤u) ∨ (rankOf x u v=1 ∧ u<x ∧ x≤v) ∨
    (rankOf x u v=2 ∧ v<x) := by
  rcases Classical.em (x≤u) with hu | hu
  · exact Or.inl ⟨by simp [rankOf, hu], hu⟩
  · rcases Classical.em (x≤v) with hv | hv
    · exact Or.inr (Or.inl ⟨by simp [rankOf, hu, hv], by omega, hv⟩)
    · exact Or.inr (Or.inr ⟨by simp [rankOf, hu, hv], by omega⟩)

/-- Each distinct pair sum has at most three choices of distinguished old
summand. Its two component values may coincide with each other or that summand. -/
theorem sum_window (P : Nat → Prop) (hP : ListTripleBridge.Unique P)
    (old : List Nat) (pairs : List (Nat × Nat)) (L W H : Nat) (D : Int)
    (od : old.Nodup) (pd : pairs.Nodup)
    (os : ∀ x ∈ old, P x ∧ L≤x ∧ x≤L+W)
    (ps : ∀ r ∈ pairs, P r.1 ∧ P r.2 ∧ r.1≤r.2 ∧
      D≤(r.1:Int)+r.2 ∧ (r.1:Int)+r.2≤D+H) :
    old.length*pairs.length ≤ 3*(W+H+1) := by
  let code (x : Nat) (r : Nat × Nat) :=
    3*((x:Int)+r.1+r.2-L-D).toNat+rankOf x r.1 r.2
  let codes (x : Nat) := pairs.map (code x)
  have key {x y : Nat} {r s : Nat × Nat} (hx : x∈old) (hy : y∈old)
      (hr : r∈pairs) (hs : s∈pairs) (he : code x r=code y s) : x=y ∧ r=s := by
    obtain ⟨u,v⟩ := r
    obtain ⟨p,q⟩ := s
    obtain ⟨px,xl,xh⟩ := os _ hx
    obtain ⟨py,yl,yh⟩ := os _ hy
    obtain ⟨pu,pv,huv,lo,hi⟩ := ps _ hr
    obtain ⟨pp,pq,hpq,lo',hi'⟩ := ps _ hs
    change u≤v at huv
    change p≤q at hpq
    change D≤(u:Int)+v at lo
    change D≤(p:Int)+q at lo'
    have rankX := rank_spec x u v huv
    have rankY := rank_spec y p q hpq
    change 3*((x:Int)+u+v-L-D).toNat+rankOf x u v=
           3*((y:Int)+p+q-L-D).toNat+rankOf y p q at he
    have align : x+(u+v)=y+(p+q) ∧ rankOf x u v=rankOf y p q := by omega
    have same := hP [x,u,v] [y,p,q] (support _ px pu pv) (support _ py pp pq) rfl rfl
      (by simpa only [List.sum_cons,List.sum_nil,Nat.add_zero] using align.1)
    have xm := same.mem_iff.mp (show x∈[x,u,v] by simp)
    have ym := same.mem_iff.mpr (show y∈[y,p,q] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at xm ym
    have xy : x=y := by omega
    subst y
    have tail := same.cons_inv
    have um := tail.mem_iff.mp (show u∈[u,v] by simp)
    have pm := tail.mem_iff.mpr (show p∈[p,q] by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at um pm
    exact ⟨rfl,Prod.ext (by omega) (by omega)⟩
  have nd : (old.flatMap codes).Nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro x hx
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp_of_mem _ pd
      intro r s hr hs ne he
      exact ne (key hx hx hr hs he).2
    · apply List.Pairwise.imp_of_mem _ od
      intro x y hx hy ne a ha b hb he
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hb
      exact ne (key hx hy hr hs he).1
  have cover : old.flatMap codes ⊆ List.range (3*(W+H+1)) := by
    intro n hn
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have xs := os _ hx
    have rs := ps _ hr
    have bound := rank_spec x r.1 r.2 rs.2.2.1
    apply List.mem_range.mpr
    change 3*((x:Int)+r.1+r.2-L-D).toNat+rankOf x r.1 r.2<3*(W+H+1)
    omega
  have size (xs : List Nat) : (xs.flatMap codes).length=xs.length*pairs.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.flatMap_cons,List.length_append,codes,List.length_map,
        List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  simpa only [size,List.length_range] using nd.length_le_of_subset cover

/-- The sharp Hilbert-space coefficient is the top eigenvalue of [[1,1],[1,3]].
This square identity checks the discriminant inequality without radicals. -/
theorem mixed_norm_discriminant (a b : Int) :
    2*(a^2+b^2)^2-(-a^2+2*a*b+b^2)^2=(a^2+2*a*b-b^2)^2 := by
  grind

end Erdos41.FullPairWindows
#print axioms Erdos41.FullPairWindows.signed_fiber
#print axioms Erdos41.FullPairWindows.difference_window
#print axioms Erdos41.FullPairWindows.sum_window
#print axioms Erdos41.FullPairWindows.mixed_norm_discriminant
