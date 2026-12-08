import ShallowStrip

namespace PentominoShallow

def lowTest (a b : Nat) : Bool :=
  decide ((a &&& b = 0 ∧ (a ||| b) &&& 31 = 31) →
    b = (31 ^^^ (a &&& 31)) ||| ((b/32) <<< 5))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 100000000 in
theorem all_seam_masks : (List.range 128).all
    (fun a => (List.range 128).all (lowTest a)) = true := by
  decide +kernel

theorem aligned {a b : Nat} (ha : a<128) (hb : b<128) (disjoint : a &&& b=0)
    (covered : (a ||| b) &&& 31 = 31) :
    b = (31 ^^^ (a &&& 31)) ||| ((b/32) <<< 5) := by
  have row := List.all_eq_true.mp all_seam_masks a (List.mem_range.mpr ha)
  have entry := List.all_eq_true.mp row b (List.mem_range.mpr hb)
  exact (of_decide_eq_true entry) ⟨disjoint,covered⟩

/-- Every real pair of disjoint seam profiles covering both five-cell columns
is among the explicit four-by-four optional-row tests of the join. -/
theorem seam_included (left right : List Nat) {a b x y : Nat}
    (ha : a<128) (hb : b<128) (hx : x<128) (hy : y<128)
    (hl : 128*a+b ∈ left) (hr : 128*x+y ∈ right)
    (dx : b &&& x=0) (dy : a &&& y=0)
    (cx : (b ||| x) &&& 31=31) (cy : (a ||| y) &&& 31=31) :
    joins left right = true := by
  apply List.any_eq_true.mpr
  refine ⟨128*a+b,hl,?_⟩
  have ha' : (128*a+b)/128=a := by omega
  have hb' : (128*a+b)%128=b := by omega
  dsimp only
  rw [ha',hb']
  apply List.any_eq_true.mpr
  refine ⟨x/32,List.mem_range.mpr (by omega),?_⟩
  apply List.any_eq_true.mpr
  refine ⟨y/32,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [← aligned hb hx dx cx,← aligned ha hy dy cy]
  have key : x*128+y ∈ right := by simpa only [Nat.mul_comm x 128] using hr
  simp [dx,dy,key]

end PentominoShallow

#print axioms PentominoShallow.seam_included
