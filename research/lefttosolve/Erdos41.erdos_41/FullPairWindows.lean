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

/-- The sharp Hilbert-space coefficient is the top eigenvalue of [[1,1],[1,3]].
This square identity checks the discriminant inequality without radicals. -/
theorem mixed_norm_discriminant (a b : Int) :
    2*(a^2+b^2)^2-(-a^2+2*a*b+b^2)^2=(a^2+2*a*b-b^2)^2 := by
  grind

end Erdos41.FullPairWindows
#print axioms Erdos41.FullPairWindows.signed_fiber
#print axioms Erdos41.FullPairWindows.difference_window
#print axioms Erdos41.FullPairWindows.mixed_norm_discriminant
