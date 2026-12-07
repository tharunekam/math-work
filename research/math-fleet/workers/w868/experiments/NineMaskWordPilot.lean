module
prelude
public import W868Draft.NineMaskWordLeaves

@[expose] public section
namespace W868.NineMasks.WordPilot

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024

open W868.NineMasks W868.NineMasks.Words W868.CoverSearch W868.PositiveCover

private def triangles : List Triple := [(0,5,6),(0,5,7),(1,2,6),(1,2,7),(1,2,8),(1,4,6),(1,4,8),(2,3,7),(2,3,8),(3,4,5),(3,4,8),(3,5,7),(4,5,6)]

private theorem triangles_valid : ∀ t ∈ triangles, Triangle 8421893796 t := by
  intro t ht
  simp only [triangles,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem proper0 : Proper 8421893796 194832 := by decide
private theorem proper1 : Proper 8421893796 243216 := by decide
private theorem proper2 : Proper 8421893796 255108 := by decide

private theorem gate : legalWord triangles = 65559151732721973611412535656562716198056709178691872494381113863683314656731077967390541741145428993809052015938132350884434948129924970774003711 := by decide
private theorem blocker1 : blockWord 243216 = 13404329899167587668570601544449363029354504105506795693583642295085395633568284071817837449782849035893946794139023019998715806942453783388674381691486208 := by decide
private theorem blocker2 : blockWord 255108 = 13407803917871359486413140012661394670779186821248347490699127527424347935352576169487276965627757363174439134237453460130064888941514839421031915408326656 := by decide

private theorem initial : Task 8421893796 triangles [] 6 0 :=
  zero_count 194832 ⟨proper0,fun _ h => False.elim (List.not_mem_nil h)⟩

private def entries : List WordLeaves.Entry := [(243216,1,13404329899167587668570601544449363029354504105506795693583642295085395633568284071817837449782849035893946794139023019998715806942453783388674381691486208),(255108,1,13407803917871359486413140012661394670779186821248347490699127527424347935352576169487276965627757363174439134237453460130064888941514839421031915408326656)]

private theorem weighted : Task 8421893796 triangles [] 6 1 := by
  refine WordLeaves.weighted entries 65559151732721973611412535656562716198056709178691872494381113863683314656731077967390541741145428993809052015938132350884434948129924970774003711 ?_ ?_ gate 0 1 (by decide) ?_ (by decide)
  · intro p hp
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact blocker1
    · exact blocker2
  · intro p hp
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨proper1,fun _ h => False.elim (List.not_mem_nil h)⟩
    · exact ⟨proper2,fun _ h => False.elim (List.not_mem_nil h)⟩
  · have rows : ∀ s : Mask, (65559151732721973611412535656562716198056709178691872494381113863683314656731077967390541741145428993809052015938132350884434948129924970774003711 : Nat).testBit s.val = true →
        4 ≤ fastCost s → fastCost s + 4*(1-1) ≤ 6 →
        (charge WordLeaves.wordBlocks s (WordLeaves.codes entries) : Int) ≤
          0 * (fastCost s : Int) + 1 := by decide
    exact rows

theorem checked : Result 8421893796 (28-edgeCount 8421893796) := by
  have count : edgeCount 8421893796 = 22 := by decide
  rw [count]
  apply finish triangles triangles_valid
  intro m hm
  match m with
  | 0 => exact initial
  | 1 => exact weighted
  | k+2 => omega

end W868.NineMasks.WordPilot

#print axioms W868.NineMasks.WordPilot.checked
