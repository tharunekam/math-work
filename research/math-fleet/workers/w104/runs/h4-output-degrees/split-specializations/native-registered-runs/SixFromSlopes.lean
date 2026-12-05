module
public import FoldedMersenne
public import Init.Data.List.Pairwise

@[expose] public section
namespace A401119.FoldedMersenne
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

private theorem tag_shift (x : K) : tag (x+1)=tag x := by unfold tag; grind
private theorem tag_sum (x y : K) : tag (x+y)=tag x+tag y := by unfold tag; grind

private theorem derivative_shift (t : Nat) (x : K) :
    derivative t (x+1)=derivative t x := by
  have e : x+1+1=x := by grind
  simp only [derivative,e]
  grind

private theorem tagged_value (t : Nat) (x b : K) (hn : tag x ≠ 0)
    (he : partialTrace (tag x) t = b * tag x) : derivative t x=b := by
  have e := folded_identity t x
  have h : tag x * (derivative t x-b)=0 := by grind
  rcases Field.of_mul_eq_zero h with bad | z
  · exact False.elim (hn bad)
  · grind

/-- Any two distinct nonzero liftable tags of equal trace slope give six
distinct original field inputs, all with a common direction-one output. -/
theorem six_from_slopes (t : Nat) (u v b : K) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : partialTrace u t=b*u) (ev : partialTrace v t=b*v)
    (lu : ∃ x, tag x=u) (lv : ∃ y, tag y=v) :
    ∃ pts : List K, pts.length=6 ∧ pts.Nodup ∧ ∀ x∈pts, derivative t x=b := by
  obtain ⟨x,hx⟩ := lu
  obtain ⟨y,hy⟩ := lv
  have hxy : tag (x+y) = u+v := by rw [tag_sum,hx,hy]
  have h1 : derivative t x=b := tagged_value t x b (by rw [hx]; exact hu) (by simpa only [hx] using eu)
  have h2 : derivative t y=b := tagged_value t y b (by rw [hy]; exact hv) (by simpa only [hy] using ev)
  have h3 : derivative t (x+y)=b := third_input t x y b h1 h2 (by rw [hxy]; grind)
  have hx' : tag (x+1)=u := (tag_shift x).trans hx
  have hy' : tag (y+1)=v := (tag_shift y).trans hy
  have hxy' : tag (x+y+1)=u+v := (tag_shift (x+y)).trans hxy
  refine ⟨[x,x+1,y,y+1,x+y,x+y+1],rfl,?_,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,or_false,_root_.not_or,and_true]
    repeat' apply And.intro
    all_goals grind
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    · exact h1
    · exact (derivative_shift t x).trans h1
    · exact h2
    · exact (derivative_shift t y).trans h2
    · exact h3
    · exact (derivative_shift t (x+y)).trans h3

theorem indexed_six_from_slopes (t : Nat) (u v b : K) (hu : u ≠ 0) (hv : v ≠ 0) (hd : u ≠ v)
    (eu : partialTrace u t=b*u) (ev : partialTrace v t=b*v)
    (lu : ∃ x, tag x=u) (lv : ∃ y, tag y=v) :
    ∃ f : Fin 6 → K, Function.Injective f ∧ ∀ i, derivative t (f i)=b := by
  obtain ⟨pts,hlen,hnod,hval⟩ := six_from_slopes t u v b hu hv hd eu ev lu lv
  have bound (i : Fin 6) : i.val < pts.length := by rw [hlen]; exact i.isLt
  refine ⟨fun i => pts[i.val]'(bound i), ?_, ?_⟩
  · intro i j eq
    exact Fin.ext ((List.getElem_inj hnod).mp eq)
  · intro i
    exact hval _ (List.getElem_mem (by exact bound i))

#print axioms six_from_slopes
#print axioms indexed_six_from_slopes
end A401119.FoldedMersenne
