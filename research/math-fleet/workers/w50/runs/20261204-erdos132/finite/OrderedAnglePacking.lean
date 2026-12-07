import OrderedAngleRanks

namespace Erdos132.OrderedAngleRanks

open Finset
open scoped Classical

/-- Two translated strictly increasing coordinate chains occupy a rank grid.
A common pair of consecutive increments comes from at most two indices.
The bound is uniform in the number of translates. -/
theorem packing (X Y V : Finset ℝ) (x y : ℕ → ℝ) (g M H : ℕ)
    (xm : X.card≤M) (ym : Y.card≤M) (pos : 0<H) (cutoff : 4*M≤g*H)
    (rounding : H*g≤5*M)
    (xmem : ∀ v∈V, ∀ i, i≤g → x i+v∈X) (ymem : ∀ v∈V, ∀ i, i≤g → y i+v∈Y)
    (xinc : ∀ i, i<g → x i<x (i+1)) (yinc : ∀ i, i<g → y i<y (i+1))
    (gaps : ∀ h k : ℝ, ((range g).filter (fun i =>
      x (i+1)-x i=h ∧ y (i+1)-y i=k)).card≤2) :
    g^3*V.card^2≤100*M^4 := by
  classical
  let T := V ×ˢ V
  let I := range g
  let Xr (t : ℝ×ℝ) (i : ℕ) := rank X (x i+t.1)
  let Yr (t : ℝ×ℝ) (i : ℕ) := rank Y (y i+t.2)
  let dx (t : ℝ×ℝ) (i : ℕ) := Xr t (i+1)-Xr t i
  let dy (t : ℝ×ℝ) (i : ℕ) := Yr t (i+1)-Yr t i
  let a (i : ℕ) : ℝ×ℝ := (x i,y i)
  let b (i : ℕ) : ℝ×ℝ := (x (i+1),y (i+1))
  let code (e : (ℝ×ℝ)×ℕ) := pairCode X Y (a e.2+e.1) (b e.2+e.1)
  let K := (range M ×ˢ range M) ×ˢ (range H ×ˢ range H)
  have inside (t : ℝ×ℝ) (ht : t∈T) (i : ℕ) (hi : i≤g) : a i+t∈X ×ˢ Y :=
    mem_product.mpr ⟨xmem _ (mem_product.mp ht).1 _ hi,ymem _ (mem_product.mp ht).2 _ hi⟩
  have inc (t : ℝ×ℝ) (i : ℕ) (hi : i<g) :
      (a i+t).1<(b i+t).1 ∧ (a i+t).2<(b i+t).2 :=
    ⟨add_lt_add_right (xinc i hi) _,add_lt_add_right (yinc i hi) _⟩
  have sumx (t : ℝ×ℝ) (ht : t∈T) : (∑ i ∈ I, dx t i)≤M :=
    (sum_increments X (fun i => x i+t.1) g (xmem _ (mem_product.mp ht).1)
      (fun i hi => add_lt_add_right (xinc i hi) _)).trans xm
  have sumy (t : ℝ×ℝ) (ht : t∈T) : (∑ i ∈ I, dy t i)≤M :=
    (sum_increments Y (fun i => y i+t.2) g (ymem _ (mem_product.mp ht).2)
      (fun i hi => add_lt_add_right (yinc i hi) _)).trans ym
  have codes (t : ℝ×ℝ) (ht : t∈T) (i : ℕ) (hi : i∈I) (hx : dx t i≤H) (hy : dy t i≤H) :
      code (t,i)∈K := by
    have ii : i<g := mem_range.mp hi
    have inS := inside t ht i ii.le
    have rx := (rank_lt_card (mem_product.mp inS).1).trans_le xm
    have ry := (rank_lt_card (mem_product.mp inS).2).trans_le ym
    change ((Xr t i,Yr t i),(dx t i-1,dy t i-1))∈K
    exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr rx,mem_range.mpr ry⟩,
      mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩
  have fibers (key : (ℕ×ℕ)×(ℕ×ℕ)) (_hk : key∈K) :
      ((T ×ˢ I).filter (fun p => dx p.1 p.2≤H ∧ dy p.1 p.2≤H ∧ code p=key)).card≤2 := by
    let F := (T ×ˢ I).filter (fun p => dx p.1 p.2≤H ∧ dy p.1 p.2≤H ∧ code p=key)
    change F.card≤2
    by_cases existsPoint : F.Nonempty
    · obtain ⟨p,hp⟩ := existsPoint
      obtain ⟨pp,_,_,pcode⟩ := mem_filter.mp hp
      obtain ⟨pt,pi⟩ := mem_product.mp pp
      have pi' : p.2<g := mem_range.mp pi
      apply le_trans (card_le_card ?_) (Erdos132.PrincipalGapMultiplicity.translated_fiber
        I T a b gaps (a p.2+p.1) (b p.2+p.1))
      intro q hq
      obtain ⟨qq,_,_,qcode⟩ := mem_filter.mp hq
      obtain ⟨qt,qi⟩ := mem_product.mp qq
      have qi' : q.2<g := mem_range.mp qi
      have same := code_injective X Y (inside _ qt _ qi'.le) (inside _ qt _ (Nat.succ_le_of_lt qi'))
        (inside _ pt _ pi'.le) (inside _ pt _ (Nat.succ_le_of_lt pi'))
        (inc _ _ qi') (inc _ _ pi') (qcode.trans pcode.symm)
      exact mem_filter.mpr ⟨qq,same⟩
    · simp [not_nonempty_iff_eq_empty.mp existsPoint]
  have count := Erdos132.ConsecutiveGridPacking.translated T I dx dy H M pos
    (by simpa [I] using cutoff) sumx sumy K code codes fibers
  apply Erdos132.ConsecutiveGridPacking.cubic g V.card M H _ rounding
  simpa [T,I,K,pow_two,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using count

end Erdos132.OrderedAngleRanks
#print axioms Erdos132.OrderedAngleRanks.packing
