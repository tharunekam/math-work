import ThreeSpokeSixSites

namespace Erdos132.ThreeSpokeSixSlots
open Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles

noncomputable def unitLevel (q : Bool) (k : Fin 3) : ℝ :=
  if q then
    if k=0 then (2-Real.sqrt 3)/2 else if k=1 then 1/2 else (2+Real.sqrt 3)/2
  else
    if k=0 then 1/4 else if k=1 then 3/4 else 7/4
noncomputable def levels (q : Bool) : List ℝ := [unitLevel q 0,unitLevel q 1,unitLevel q 2]

theorem unit_eval (q : Bool) (k : Fin 3) :
    (scale q:ℝ)*unitLevel q k=ev (colour q k) := by
  cases q <;> fin_cases k <;> norm_num [scale,colour,unitLevel,ev_low,ev_high] <;> ring

private theorem index_level {q : Bool} {e : ℝ} (mem : e∈levels q) :
    ∃k : Fin 3,e=unitLevel q k := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h
  exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩]

/-- In either of the two forced palettes, any three-pin child of the
indicated shape supports at most six pairwise compatible external sites. -/
theorem normalized_card_le_six (S : Finset Plane) (h : Shape) (q : Bool) (o a b : Plane)
    (frame : ShapeAt h o a b)
    (spokes : ∀x∈S,∀v∈([o,a,b]:List Plane),sqDist x v∈levels q)
    (pairs : ∀x∈S,∀y∈S,x≠y→sqDist x y∈(1::3::levels q)) : S.card≤6 := by
  have F : Pins (scale q:ℝ) h q o a b := by
    constructor
    · simp only [lengthSq,frame.first,side,map_mul,map_natCast,map_intCast]
    · simp only [lengthSq,frame.second,Shape.s,side,map_mul,map_natCast,map_intCast]
    · simp only [lengthSq,frame.third,endSide,map_mul,map_natCast,map_intCast]
  apply card_le_six S F
  · intro x hx
    obtain ⟨i,e₁⟩ := index_level (spokes x hx o (by simp))
    obtain ⟨j,e₂⟩ := index_level (spokes x hx a (by simp))
    obtain ⟨k,e₃⟩ := index_level (spokes x hx b (by simp))
    refine ⟨(i,j,k),⟨?_,?_,?_⟩⟩
    · exact (congrArg (fun w=>(scale q:ℝ)*w) e₁).trans (unit_eval q i)
    · exact (congrArg (fun w=>(scale q:ℝ)*w) e₂).trans (unit_eval q j)
    · exact (congrArg (fun w=>(scale q:ℝ)*w) e₃).trans (unit_eval q k)
  · intro x hx y hy ne
    have mem := pairs x hx y hy ne
    rcases List.mem_cons.mp mem with inner|rest
    · refine ⟨(scale q:K),by simp [five],?_⟩
      simp only [lengthSq,inner,mul_one,map_natCast]
    rcases List.mem_cons.mp rest with inner|across
    · refine ⟨3*(scale q:K),by simp [five],?_⟩
      simp [lengthSq,inner,mul_comm]
    obtain ⟨k,eq⟩ := index_level across
    refine ⟨colour q k,?_,(congrArg (fun w=>(scale q:ℝ)*w) eq).trans (unit_eval q k)⟩
    fin_cases k <;> simp [five]

#print axioms unit_eval
#print axioms normalized_card_le_six
end Erdos132.ThreeSpokeSixSlots
