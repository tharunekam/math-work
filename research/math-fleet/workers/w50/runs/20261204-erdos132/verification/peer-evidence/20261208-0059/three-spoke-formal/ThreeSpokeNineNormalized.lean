import ThreeSpokeNineActual
import ThreeSpokeSixNormalized

namespace Erdos132.ThreeSpokeSixSlots
open Finset Erdos132.PlanarGram Erdos132.QuadraticPalette Erdos132.ThreeSpokeProfiles
open OMA.S_erdos_132 (pairMultiplicity)

private theorem level_pos (q : Bool) (i : Fin 3) : 0<unitLevel q i := by
  have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have root := Real.sqrt_nonneg (3:ℝ)
  cases q <;> fin_cases i <;> norm_num [unitLevel] <;> nlinarith [sq_nonneg (Real.sqrt 3-2)]

private theorem pick {d : ℝ} {q : Bool} (mem : d∈levels q) :
    ∃i : Fin 3,d=unitLevel q i := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with h|h|h
  exacts [⟨0,h⟩,⟨1,h⟩,⟨2,h⟩]

/-- On unscaled real squared distances, the five canonical unordered
multiplicities come from the four listed rows. Pin distinctness and the
absence of pins in the six outsiders are consequences of the assumed lengths. -/
theorem normalized_nine_histogram (Y : Finset Plane) (six : Y.card=6) (pin : Fin 3→Plane)
    (h : Shape) (q : Bool) (frame : ShapeAt h (pin 0) (pin 1) (pin 2))
    (spokes : ∀x∈Y,∀i:Fin 3,sqDist x (pin i)∈levels q)
    (pairs : ∀x∈Y,∀y∈Y,x≠y→sqDist x y∈(1::3::levels q)) :
    ((levels q++[1,3]).map (fun z=>pairMultiplicity (((univ : Finset (Fin 3)).image pin)∪Y)
      (Real.sqrt z)))∈publishedRows q := by
  have ij : pin 0≠pin 1 := by
    intro eq
    have f := frame.first
    rw [eq] at f
    cases h <;> norm_num [Shape.r,sqDist] at f
  have ik : pin 0≠pin 2 := by
    intro eq
    have f := frame.second
    rw [eq] at f
    cases h <;> norm_num [Shape.s,Shape.r,sqDist] at f
  have jk : pin 1≠pin 2 := by
    intro eq
    have f := frame.third
    rw [eq] at f
    cases h <;> norm_num [Shape.third,sqDist] at f
  have pi : Function.Injective pin := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> first | rfl | exact (ij eq).elim | exact (ij eq.symm).elim |
      exact (ik eq).elim | exact (ik eq.symm).elim | exact (jk eq).elim | exact (jk eq.symm).elim
  have absent (i : Fin 3) : pin i∉Y := by
    intro mem
    obtain ⟨k,eq⟩ := pick (spokes _ mem i)
    exact (level_pos q k).ne (by simpa only [sqDist,dist_self,zero_pow (by decide : 2≠0)] using eq)
  have F : Pins (scale q:ℝ) h q (pin 0) (pin 1) (pin 2) := by
    constructor
    · simp only [lengthSq,frame.first,side,map_mul,map_natCast,map_intCast]
    · simp only [lengthSq,frame.second,Shape.s,side,map_mul,map_natCast,map_intCast]
    · simp only [lengthSq,frame.third,endSide,map_mul,map_natCast,map_intCast]
  have raw (x : Plane) (hx : x∈Y) :
      ∃p:Code,Spoke (scale q:ℝ) q (pin 0) (pin 1) (pin 2) x p := by
    obtain ⟨i,ei⟩ := pick (spokes x hx 0)
    obtain ⟨j,ej⟩ := pick (spokes x hx 1)
    obtain ⟨k,ek⟩ := pick (spokes x hx 2)
    exact ⟨(i,j,k),⟨(congrArg (fun z=>(scale q:ℝ)*z) ei).trans (unit_eval q i),
      (congrArg (fun z=>(scale q:ℝ)*z) ej).trans (unit_eval q j),
      (congrArg (fun z=>(scale q:ℝ)*z) ek).trans (unit_eval q k)⟩⟩
  have within (x : Plane) (hx : x∈Y) (y : Plane) (hy : y∈Y) (ne : x≠y) :
      ∃d∈five q,lengthSq (scale q:ℝ) x y=ev d := by
    rcases List.mem_cons.mp (pairs x hx y hy ne) with a|b
    · exact ⟨(scale q:K),by simp [five],by simp [lengthSq,a]⟩
    rcases List.mem_cons.mp b with a|b
    · exact ⟨3*(scale q:K),by simp [five],by simp [lengthSq,a,mul_comm]⟩
    obtain ⟨k,e⟩ := pick b
    refine ⟨colour q k,?_,(congrArg (fun z=>(scale q:ℝ)*z) e).trans (unit_eval q k)⟩
    fin_cases k <;> simp [five]
  have p : 0<(scale q:ℝ) := by cases q <;> norm_num [scale]
  have res := canonical_physical_histogram Y six pin pi absent p F raw within
  have values : (five q).map (fun d=>ev d/(scale q:ℝ))=levels q++[1,3] := by
    cases q <;> norm_num [scale,levels,unitLevel,five,colour,ev_low,ev_high]
  rw [←values,List.map_map]
  exact res

#print axioms normalized_nine_histogram
end Erdos132.ThreeSpokeSixSlots
