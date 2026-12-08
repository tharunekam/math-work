import CatalogueKernel
import ThreePrime316853C12

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example316853
open A154258.ThreeOriginals A154258.ThreePrime316853

def root : ℕ := 316853

def ps3 : List ℕ := [100395823519,100395819977,100395815081,100395802643,100395769289,100395308227,100395288647,100394849299,100394105243,100389146323,100388632327,100374818273,100356363343,100350058379,100349226347,100293468721,100276008607,100275980039,100275494467,100251850879,100082143481,100082141507,99962328019,99842514259,99260920417,99260920001,95542531411,94767072979,94767072377,94766876569,92616709463,87809554523,85659552217,80030812529,80030812097,80030670409,80013331777,79985047313,61815788707,61650212747,46959717523,14128252331,14128110211]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,23,2,2,19,2,2,5,2,2,3,2,2,55967,2,2,5,2,2,5,2,2,3,2,2,17,0,0,0,0,0,0,316853,2,223,5,2,17,17,2,5,13,2,19,547,2,79,13,2,2659,5,2,43,19,2,5,17,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,0,0,0,0,0,0,2,2683,2,2,17,2,2,63781,2,2,7,2,2,13,2,2,113,2,2,113,2,2,17,2,2,13,0,0,0,0,0,0,2683,2,5,29,2,5,2203,2,107,71,2,5,5,2,5,5,2,29,0,2,113,5,2,0,5,2,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,15787,2,2,3,2,2,5,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,7,2,3,61,2,7,3,2,7,107,2,0,7,2,3,7,2,17,3,2,7,7,2,7,7,2,0,0,0,0,0,0,2,61,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,647,2,2,3,2,2,61,0,0,0,0,0,0,2,0,2,2,479,2,2,1069,2,2,7,2,2,37,2,2,53,2,2,0,2,2,43,2,2,71,0,0,0,0,0,0,3,2,479,3,2,3,47,2,3,3,2,3,3,2,0,3,2,3,31,2,3,3,2,3,3,2,0,0,0,0,0,0,2,5,2,2,5,2,2,255083,2,2,0,2,2,269,2,2,0,2,2,20929,2,2,5,2,2,5,0,0,0,0,0,0,2,11,2,2,7,2,2,7,2,2,7757,2,2,5,2,2,7,2,2,37,2,2,31,2,2,11,0,0,0,0,0,0,607,2,3,19,2,331,3,2,0,0,2,19,2137,2,3,199,2,104659,3,2,0,19,2,0,37483,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,53,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,2,83,2,2,19,2,2,89,2,2,3,2,2,5,2,2,23,2,2,25679,2,2,3,2,2,59023,0,0,0,0,0,0,17,2,3,131,2,89,3,2,13,853,2,29,37,2,3,17,2,17,3,2,0,17971,2,1201,29,2,0,0,0,0,0,0,2,113,2,2,19,2,2,5,2,2,5,2,2,3697,2,2,5,2,2,5,2,2,19,2,2,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,0,0,0,0,0,0,5,2,7,19,2,55633,5,2,67391,5,2,19,37,2,227,13043,2,5,7,2,5,19,2,821,0,2,0,0,0,0,0,0,2,17,2,2,137,2,2,5,2,2,5,2,2,13,2,2,5,2,2,5,2,2,103,2,2,13,0,0,0,0,0,0,2,71,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,0,2,2,3,2,2,13,0,0,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,37,2,3,3,2,3,3,2,0,0,0,0,0,0,2,13,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,73,2,2,3,2,2,113,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,397,2,2,3,2,2,5,0,0,0,0,0,0,17,2,5,25673,2,5,509,2,89,1913,2,5,5,2,5,5,2,17,7,2,101,5,2,0,5,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,26833,2,2,3,0,0,0,0,0,0,2,79,2,2,77191,2,2,0,2,2,0,2,2,17539,2,2,0,2,2,0,2,2,60793,2,2,37,0,0,0,0,0,0,7,2,17,25919,2,7,31,2,7,131,2,17539,7,2,5119,7,2,41,0,2,7,7,2,7,7,2,0,0,0,0,0,0,2,13,2,2,17,2,2,106699,2,2,3,2,2,0,2,2,23,2,2,227,2,2,3,2,2,271,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,13,2,3,19,2,5,3,2,17,17,2,5,5,2,3,5,2,0,3,2,67,5,2,17,5,2,0,0,0,0,0,0,2,11,2,2,1693,2,2,29,2,2,3,2,2,5,2,2,115471,2,2,73,2,2,3,2,2,11,0,0,0,0,0,0,2,191,2,2,19,2,2,17,2,2,19,2,2,53,2,2,17,2,2,67211,2,2,19,2,2,17,0,0,0,0,0,0,3,2,130409,3,2,3,41,2,3,3,2,3,3,2,17,3,2,3,5,2,3,3,2,3,3,2,0,0,0,0,0,0,2,331,2,2,19,2,2,17,2,2,7,2,2,5,2,2,17,2,2,0,2,2,19,2,2,17,0,0,0,0,0,0,2,113,2,2,19,2,2,17,2,2,19,2,2,0,2,2,17,2,2,167,2,2,19,2,2,17,0,0,0,0,0,0,5,2,3,19,2,7,3,2,7,5,2,19,7,2,3,7,2,5,3,2,5,7,2,7,7,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,2,571,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,0,0,0,0,0,0,0,5,2,3,1181,2,7,3,2,7,5,2,160423,7,2,3,7,2,5,3,2,5,7,2,7,7,2,0,0,0,0,0,0,2,2819,2,2,569,2,2,0,2,2,7,2,2,5,2,2,1187,2,2,0,2,2,23,2,2,947,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1381,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,0,0,0,0,0,0,17,2,409,0,2,2767,0,2,167,787,2,101,41,2,17,17,2,17,17,2,5813,6553,2,15809,41,2,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,29,2,2,7,2,2,7,2,2,6553,2,2,5,2,2,5,0,0,0,0,0,0,2,5,2,2,5,2,2,131,2,2,3,2,2,20249,2,2,125597,2,2,23,2,2,3,2,2,5,0,0,0,0,0,0,3,2,71,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,0,2,3,3,2,3,3,2,0,0,0,0,0,0,2,23,2,2,149,2,2,277,2,2,3,2,2,0,2,2,59,2,2,23,2,2,3,2,2,23,0,0,0,0,0,0,2,23,2,2,0,2,2,53,2,2,3,2,2,13,2,2,2671,2,2,23,2,2,3,2,2,13,0,0,0,0,0,0,13,2,0,19,2,43,0,2,331,113,2,13,0,2,13,199,2,0,0,2,4057,19,2,61,13,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,31,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,0,0,0,0,0,0,2,5,2,2,5,2,2,56053,2,2,7,2,2,599,2,2,263,2,2,0,2,2,5,2,2,5,0,0,0,0,0,0,17,2,0,5,2,11,6089,2,5,181,2,11,0,2,17,11,2,17,5,2,69809,11,2,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime100395823519, by decide +kernel, 11, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395819977, by decide +kernel, 15, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395815081, by decide +kernel, 15, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395802643, by decide +kernel, 13, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395769289, by decide +kernel, 9, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395308227, by decide +kernel, 29, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395288647, by decide +kernel, 29, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100394849299, by decide +kernel, 12, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100394105243, by decide +kernel, 31, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100389146323, by decide +kernel, 13, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100388632327, by decide +kernel, 29, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100374818273, by decide +kernel, 33, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100356363343, by decide +kernel, 38, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100350058379, by decide +kernel, 6, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100349226347, by decide +kernel, 30, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100293468721, by decide +kernel, 40, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100276008607, by decide +kernel, 11, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100275980039, by decide +kernel, 23, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100275494467, by decide +kernel, 29, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100251850879, by decide +kernel, 37, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100082143481, by decide +kernel, 15, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100082141507, by decide +kernel, 18, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99962328019, by decide +kernel, 43, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime99842514259, by decide +kernel, 43, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime99260920417, by decide +kernel, 45, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99260920001, by decide +kernel, 45, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime95542531411, by decide +kernel, 48, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime94767072979, by decide +kernel, 6, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime94767072377, by decide +kernel, 15, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime94766876569, by decide +kernel, 27, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime92616709463, by decide +kernel, 49, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime87809554523, by decide +kernel, 50, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime85659552217, by decide +kernel, 21, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime80030812529, by decide +kernel, 51, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime80030812097, by decide +kernel, 51, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime80030670409, by decide +kernel, 51, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime80013331777, by decide +kernel, 51, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime79985047313, by decide +kernel, 51, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime61815788707, by decide +kernel, 19, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime61650212747, by decide +kernel, 41, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime46959717523, by decide +kernel, 53, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime14128252331, by decide +kernel, 54, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime14128110211, by decide +kernel, 54, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps11 : List ℕ := [100395822019,100395821011,100395820867,100395820451,100395815699,100395802651,100395722963,100395701071,100395449923,100395330127,100394991139,100392299017,100392291121,100389748633,100389025171,100380893099,100380838979,100350047449,100332577633,100332569713,100275933679,100127901403,99814229803,99574597387,98245832107,98245831963,97424607391,87809554531,87809533859,85659563027,85644632819,61815791299,61815764239,61815717871]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,47,2,2,73,2,2,11,2,2,331,2,2,13,2,2,5,2,2,5,0,0,0,0,0,0,3,2,316853,3,2,3,13,2,3,3,2,3,3,2,20593,3,2,3,13,2,3,3,2,3,3,2,0,0,0,0,0,0,2,3541,2,2,61,2,2,11,2,2,3,2,2,173,2,2,11,2,2,11,2,2,3,2,2,677,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,41,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,0,0,0,0,0,0,3,2,2683,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,17,2,3,3,2,3,3,2,0,0,0,0,0,0,2,2683,2,2,17,2,2,63781,2,2,7,2,2,13,2,2,113,2,2,113,2,2,17,2,2,13,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,15787,2,2,3,2,2,5,0,0,0,0,0,0,5,2,7,11,2,1523,5,2,67,5,2,1789,17,2,19,19,2,5,7,2,5,7757,2,11,3517,2,0,0,0,0,0,0,2,11,2,2,1307,2,2,157,2,2,7,2,2,5,2,2,251,2,2,23,2,2,73,2,2,11,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,0,0,0,0,0,0,5,2,3,7,2,13,3,2,0,5,2,7,13,2,3,17,2,5,3,2,5,101,2,11,0,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,97,2,2,3,0,0,0,0,0,0,23,2,607,5,2,83,7,2,5,139,2,97649,31,2,7,79,2,661,5,2,23,23,2,5,23,2,0,0,0,0,0,0,2,34469,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,409,2,2,3,2,2,25933,0,0,0,0,0,0,2,0,2,2,59,2,2,0,2,2,743,2,2,0,2,2,7547,2,2,250727,2,2,7,2,2,0,0,0,0,0,0,0,5,2,17,0,2,0,5,2,29,5,2,89,17,2,7,13,2,5,83,2,5,0,2,13,107,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,311,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,0,0,0,0,0,0,2,11,2,2,43,2,2,0,2,2,3,2,2,5,2,2,13,2,2,89,2,2,3,2,2,11,0,0,0,0,0,0,3,2,5,3,2,3,43,2,3,3,2,3,3,2,5,3,2,3,0,2,3,3,2,3,3,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,373,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,0,0,0,0,0,0,2,173891,2,2,31,2,2,79,2,2,7,2,2,1511,2,2,13,2,2,1289,2,2,13,2,2,0,0,0,0,0,0,0,7,2,3,62617,2,7,3,2,7,11,2,0,7,2,3,7,2,11,3,2,7,7,2,7,7,2,0,0,0,0,0,0,2,89,2,2,13,2,2,13,2,2,7,2,2,5,2,2,79,2,2,0,2,2,307,2,2,0,0,0,0,0,0,0,2,54347,2,2,17,2,2,0,2,2,7,2,2,0,2,2,0,2,2,71,2,2,17,2,2,239,0,0,0,0,0,0,3,2,17,3,2,3,7457,2,3,3,2,3,3,2,19,3,2,3,19,2,3,3,2,3,3,2,0,0,0,0,0,0,2,5,2,2,5,2,2,701,2,2,3,2,2,13,2,2,181,2,2,7,2,2,3,2,2,5,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,0,0,0,0,0,0,3,2,7,3,2,3,0,2,3,3,2,3,3,2,41,3,2,3,5,2,3,3,2,3,3,2,0,0,0,0,0,0,2,17,2,2,13,2,2,5,2,2,5,2,2,11,2,2,5,2,2,5,2,2,7,2,2,67,0,0,0,0,0,0,2,113,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,12011,0,0,0,0,0,0,23,2,13,0,2,47,7,2,13,0,2,151,41,2,7,0,2,6491,877,2,23,23,2,23,23,2,0,0,0,0,0,0,2,29,2,2,131,2,2,11,2,2,11,2,2,0,2,2,11,2,2,11,2,2,7,2,2,53849,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,26153,2,2,3,0,0,0,0,0,0,17431,2,3,887,2,0,3,2,1483,113,2,0,17,2,3,14767,2,43,3,2,17,1667,2,43,0,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,563,2,2,3,2,2,3,2,2,3,2,2,31,2,2,3,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,0,2,5,11,2,5,4283,2,661,0,2,5,5,2,5,5,2,23,7,2,53,5,2,11,5,2,0,0,0,0,0,0,2,11,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,13,2,2,3,2,2,11,0,0,0,0,0,0,2,5,2,2,5,2,2,83,2,2,7,2,2,11,2,2,137,2,2,17,2,2,5,2,2,5,0,0,0,0,0,0,13,2,5,11,2,5,439,2,271,0,2,5,5,2,5,5,2,17,7,2,0,5,2,11,5,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,0,0,0,0,0,0,2,7,2,2,1259,2,2,11,2,2,3,2,2,73,2,2,11,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,3,2,17,3,2,3,41,2,3,3,2,3,3,2,19,3,2,3,5,2,3,3,2,3,3,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,29,2,2,3,0,0,0,0,0,0,2,2153,2,2,41,2,2,0,2,2,30497,2,2,73091,2,2,983,2,2,1777,2,2,7,2,2,277,0,0,0,0,0,0,7,2,3,23143,2,5,3,2,7,29,2,5,5,2,3,5,2,17,3,2,7,5,2,7,5,2,0,0,0,0,0,0,2,67,2,2,101,2,2,5,2,2,5,2,2,11,2,2,5,2,2,5,2,2,7,2,2,13,0,0,0,0,0,0,2,11,2,2,0,2,2,55313,2,2,0,2,2,5,2,2,13,2,2,1069,2,2,7,2,2,11,0,0,0,0,0,0,3,2,13,3,2,3,5,2,3,3,2,3,3,2,223,3,2,3,193,2,3,3,2,3,3,2,0,0,0,0,0,0,2,13,2,2,101,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,2,2,53,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,113,2,2,3,2,2,3,2,2,3,2,2,31,2,2,3,0,0,0,0,0,0,3,2,17,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,139,2,3,3,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime100395822019, by decide +kernel, 17, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395821011, by decide +kernel, 18, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395820867, by decide +kernel, 17, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395820451, by decide +kernel, 12, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395815699, by decide +kernel, 20, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395802651, by decide +kernel, 13, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395722963, by decide +kernel, 24, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395701071, by decide +kernel, 26, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395449923, by decide +kernel, 17, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395330127, by decide +kernel, 26, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100394991139, by decide +kernel, 30, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100392299017, by decide +kernel, 33, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100392291121, by decide +kernel, 33, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100389748633, by decide +kernel, 33, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100389025171, by decide +kernel, 26, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100380893099, by decide +kernel, 36, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100380838979, by decide +kernel, 36, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100350047449, by decide +kernel, 21, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100332577633, by decide +kernel, 39, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100332569713, by decide +kernel, 39, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100275933679, by decide +kernel, 25, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100127901403, by decide +kernel, 42, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99814229803, by decide +kernel, 42, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99574597387, by decide +kernel, 18, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime98245832107, by decide +kernel, 11, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime98245831963, by decide +kernel, 13, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime97424607391, by decide +kernel, 47, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime87809554531, by decide +kernel, 50, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime87809533859, by decide +kernel, 50, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime85659563027, by decide +kernel, 12, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime85644632819, by decide +kernel, 36, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime61815791299, by decide +kernel, 17, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime61815764239, by decide +kernel, 23, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime61815717871, by decide +kernel, 25, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩

def ps27 : List ℕ := [100395822479,100395812681,100395812249,100395769339,100395758401,100395702179,100395681499,100395627217,100395451531,100395451523,100395451159,100394476211,100394105267,100392291137,100390119593,100389117923,100378331929,100356735463,100349226371,100276008719,100276007123,100270305833,100230242339,100082133169,99842514283,99306685691,99215155241,98245814501,94767072401,94767070427,92610404531,85659560603,85659366769,85596317201,61815792679,61814446643,47079531307,47072855407,44929541039,14128249339,14110771603,13814572843]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,23029,2,2,1619,2,2,0,2,2,3,2,2,5,2,2,3121,2,2,0,2,2,3,2,2,2677,0,0,0,0,0,0,7,2,5,316853,2,5,23,2,7,191,2,5,5,2,5,5,2,8521,619,2,7,5,2,7,5,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,2,11,2,2,13,2,2,5,2,2,5,2,2,0,2,2,5,2,2,5,2,2,97,2,2,11,0,0,0,0,0,0,11,2,7,2683,2,479,11,2,13,11,2,0,0,2,30727,103,2,11,7,2,11,677,2,757,271,2,0,0,0,0,0,0,2,7,2,2,439,2,2,43,2,2,3,2,2,0,2,2,19,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,41,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,0,0,0,0,0,0,223,2,3,7,2,19,3,2,13,7,2,7,53,2,3,149,2,7,3,2,37,17,2,19,149,2,0,0,0,0,0,0,2,7,2,2,11,2,2,5,2,2,3,2,2,13,2,2,5,2,2,5,2,2,3,2,2,7,0,0,0,0,0,0,2,17,2,2,1667,2,2,379,2,2,9283,2,2,17,2,2,19,2,2,17,2,2,457,2,2,31,0,0,0,0,0,0,3,2,1667,3,2,3,37,2,3,3,2,3,3,2,157,3,2,3,30491,2,3,3,2,3,3,2,0,0,0,0,0,0,2,977,2,2,7,2,2,7,2,2,17,2,2,7,2,2,7,2,2,139,2,2,17,2,2,0,0,0,0,0,0,0,2,5,2,2,5,2,2,19,2,2,1993,2,2,0,2,2,74047,2,2,7,2,2,5,2,2,5,0,0,0,0,0,0,5,2,3,607,2,11,3,2,15607,5,2,11,37,2,3,11,2,5,3,2,5,11,2,0,223,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,0,0,0,0,0,0,2,5,2,2,5,2,2,245681,2,2,3,2,2,337,2,2,53,2,2,0,2,2,3,2,2,5,0,0,0,0,0,0,4339,2,3,17,2,245681,3,2,83,120473,2,17,67,2,3,37,2,29,3,2,103,17,2,0,0,2,0,0,0,0,0,0,2,31,2,2,7,2,2,7,2,2,67,2,2,5,2,2,7,2,2,83,2,2,13,2,2,31,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,277,2,0,5,2,23,0,2,5,13,2,0,97,2,11149,13,2,0,5,2,0,59,2,5,107,2,0,0,0,0,0,0,2,509,2,2,13,2,2,13,2,2,7,2,2,5,2,2,67,2,2,78901,2,2,0,2,2,97,0,0,0,0,0,0,2,5,2,2,5,2,2,13,2,2,3,2,2,37277,2,2,0,2,2,7,2,2,3,2,2,5,0,0,0,0,0,0,3,2,389,3,2,3,17,2,3,3,2,3,3,2,67,3,2,3,79,2,3,3,2,3,3,2,0,0,0,0,0,0,2,7,2,2,5443,2,2,5,2,2,3,2,2,17,2,2,5,2,2,5,2,2,3,2,2,7,0,0,0,0,0,0,2,7,2,2,0,2,2,11,2,2,3,2,2,23251,2,2,11,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,0,2,307,17,2,19,53,2,33211,19,2,17,43,2,139,23,2,43,211,2,211,17,2,19,0,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,43,2,2,3,2,2,3,2,2,3,2,2,37,2,2,3,0,0,0,0,0,0,2,41,2,2,7,2,2,7,2,2,73,2,2,7,2,2,7,2,2,7457,2,2,71,2,2,647,0,0,0,0,0,0,5,2,11,7,2,17,5,2,17,5,2,7,11,2,11,491,2,5,0,2,5,67,2,17,11,2,0,0,0,0,0,0,2,1847,2,2,12007,2,2,0,2,2,3,2,2,0,2,2,181,2,2,67,2,2,3,2,2,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,139,2,2,3,0,0,0,0,0,0,9643,2,3,13,2,24533,3,2,78301,0,2,421,1657,2,3,1193,2,13,3,2,13,13,2,139,71,2,0,0,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,1193,2,2,13,2,2,0,2,2,3,2,2,5,0,0,0,0,0,0,2,11,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,593,2,2,11,0,0,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,487,2,3,3,2,3,3,2,0,0,0,0,0,0,2,5,2,2,5,2,2,211319,2,2,229,2,2,43,2,2,13,2,2,379,2,2,5,2,2,5,0,0,0,0,0,0,2,0,2,2,59,2,2,79,2,2,7,2,2,13,2,2,601,2,2,389,2,2,3659,2,2,13,0,0,0,0,0,0,21067,2,3,5,2,67411,3,2,5,7,2,7,10867,2,3,419,2,7,3,2,523,53,2,5,0,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,0,0,0,0,0,0,2,7,2,2,181,2,2,0,2,2,3,2,2,5,2,2,101,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,101,2,3,5,2,223,3,2,5,7,2,7,139,2,3,13,2,7,3,2,37,0,2,5,1433,2,0,0,0,0,0,0,2,5,2,2,5,2,2,51719,2,2,859,2,2,863,2,2,19,2,2,0,2,2,5,2,2,5,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,9067,2,2,3,2,2,3,2,2,3,2,2,1123,2,2,3,0,0,0,0,0,0,5,2,43,17,2,7,5,2,7,5,2,11,7,2,23,7,2,5,0,2,5,7,2,7,7,2,0,0,0,0,0,0,2,7,2,2,127,2,2,11,2,2,11,2,2,17,2,2,11,2,2,7,2,2,53,2,2,7,0,0,0,0,0,0,2,17,2,2,37,2,2,4127,2,2,3,2,2,17,2,2,13,2,2,17,2,2,3,2,2,1543,0,0,0,0,0,0,3,2,53,3,2,3,13,2,3,3,2,3,3,2,443,3,2,3,5,2,3,3,2,3,3,2,0,0,0,0,0,0,2,13,2,2,17,2,2,281,2,2,3,2,2,71,2,2,0,2,2,2281,2,2,3,2,2,31,0,0,0,0,0,0,2,56197,2,2,11,2,2,5,2,2,3,2,2,59,2,2,5,2,2,5,2,2,3,2,2,19,0,0,0,0,0,0,7,2,71,13,2,7,13,2,7,11491,2,421,7,2,23,7,2,13,13,2,7,7,2,7,7,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,41,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,0,0,0,0,0,0,2,96553,2,2,4481,2,2,0,2,2,97,2,2,63439,2,2,0,2,2,1289,2,2,0,2,2,22123,0,0,0,0,0,0,3373,2,5,17,2,5,53,2,0,20963,2,5,5,2,5,5,2,0,7,2,0,5,2,22123,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime100395822479, by decide +kernel, 2, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395812681, by decide +kernel, 21, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395812249, by decide +kernel, 21, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395769339, by decide +kernel, 6, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395758401, by decide +kernel, 21, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395702179, by decide +kernel, 26, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395681499, by decide +kernel, 6, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395627217, by decide +kernel, 27, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100395451531, by decide +kernel, 5, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395451523, by decide +kernel, 7, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100395451159, by decide +kernel, 14, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100394476211, by decide +kernel, 31, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100394105267, by decide +kernel, 31, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100392291137, by decide +kernel, 33, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100390119593, by decide +kernel, 34, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100389117923, by decide +kernel, 23, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100378331929, by decide +kernel, 21, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100356735463, by decide +kernel, 38, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100349226371, by decide +kernel, 30, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime100276008719, by decide +kernel, 2, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100276007123, by decide +kernel, 17, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100270305833, by decide +kernel, 34, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100230242339, by decide +kernel, 41, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime100082133169, by decide +kernel, 21, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99842514283, by decide +kernel, 43, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime99306685691, by decide +kernel, 42, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99215155241, by decide +kernel, 45, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime98245814501, by decide +kernel, 22, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime94767072401, by decide +kernel, 15, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime94767070427, by decide +kernel, 18, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime92610404531, by decide +kernel, 49, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime85659560603, by decide +kernel, 18, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime85659366769, by decide +kernel, 27, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime85596317201, by decide +kernel, 39, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime61815792679, by decide +kernel, 13, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime61814446643, by decide +kernel, 31, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime47079531307, by decide +kernel, 53, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime47072855407, by decide +kernel, 53, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime44929541039, by decide +kernel, 53, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime14128249339, by decide +kernel, 54, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime14110771603, by decide +kernel, 54, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime13814572843, by decide +kernel, 54, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def allPrimes : List ℕ := ps3 ++ (ps11 ++ ps27)
def gaps : List ℕ := allPrimes.map (gap root)
private theorem far : gaps.all (fun d => decide (d < 4052739537881)) = true := by decide +kernel
private theorem axial : ∀ i j : Fin 64, Avoids gaps i.val j.val := by decide +kernel

theorem every_true_prime_nonaxis {p : ℕ}
    (w : Witness (root^2+3) p ∨ Witness (root^2+11) p ∨ Witness (root^2+27) p) :
    ¬Axis (gap root p) := by
  have hits : p ∈ allPrimes := by
    simp only [allPrimes,List.mem_append]
    rcases w with w|w|w
    · exact Or.inl (listed3 w)
    · exact Or.inr (Or.inl (listed11 w))
    · exact Or.inr (Or.inr (listed27 w))
  have g : gap root p ∈ gaps := List.mem_map.mpr ⟨p,hits,rfl⟩
  exact displacements_have_no_axis g (of_decide_eq_true ((List.all_eq_true.mp far) _ g)) axial

theorem pairwise_disjoint (p : ℕ) :
    ¬(Witness (root^2+3) p ∧ Witness (root^2+11) p) ∧
    ¬(Witness (root^2+3) p ∧ Witness (root^2+27) p) ∧
    ¬(Witness (root^2+11) p ∧ Witness (root^2+27) p) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨hx,hy⟩
    exact separate (xs:=ps3) (ys:=ps11) (by decide +kernel) (listed3 hx) (listed11 hy)
  · rintro ⟨hx,hy⟩
    exact separate (xs:=ps3) (ys:=ps27) (by decide +kernel) (listed3 hx) (listed27 hy)
  · rintro ⟨hx,hy⟩
    exact separate (xs:=ps11) (ys:=ps27) (by decide +kernel) (listed11 hx) (listed27 hy)

theorem all_three_nonempty : root.Prime ∧ (∃ p, Witness (root^2+3) p) ∧
    (∃ p, Witness (root^2+11) p) ∧ (∃ p, Witness (root^2+27) p) := by
  refine ⟨prime316853,?_,?_,?_⟩
  · exact ⟨100395823519, exact3.mpr (by decide +kernel)⟩
  · exact ⟨100395822019, exact11.mpr (by decide +kernel)⟩
  · exact ⟨100395822479, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example316853
