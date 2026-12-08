import CatalogueKernel
import ThreePrime621241C12

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example621241
open A154258.ThreeOriginals A154258.ThreePrime621241

def root : ℕ := 621241

def ps3 : List ℕ := [385940377331,385940366113,385940358361,385940323211,385940258687,385940183641,385939864699,385939845119,385939540123,385939033811,385938181039,385936855481,385934676041,385933188799,385922067283,385901291911,385894614851,385820563571,385814862281,385796407351,385774799939,385506513547,384104068177,383790370949,383790070849,383766230843,382969164947,380311618513,378161638031,378154960979,378041823119,365575314721,365574394841,364754145361,352989079249,347360348983,299672808803,299672808371,299672754523,121241001347,20505083897,20505076001]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,1753,2,2,557,2,2,17,2,2,3,2,2,2957,2,2,17,2,2,41,2,2,3,2,2,17,2,2,0,0,0,0,621241,2,233,149,2,11,17,2,17,17,2,11,43,2,193,11,2,43,41,2,233,11,2,17,17,2,17,17,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,11,2,2,7,2,2,53,2,2,11,2,2,11,2,2,5,2,2,5,2,2,0,0,0,0,5,2,11,83,2,89,5,2,40009,5,2,571,11,2,11,13,2,5,0,2,5,23,2,13,11,2,5,5,0,0,0,0,2,11,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,11,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,97,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,7,2,3,5,2,7,3,2,5,13,2,293,7,2,3,7,2,17,3,2,7,7,2,5,7,2,3,31,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,569,2,2,3,2,2,5,2,2,0,0,0,0,2,523,2,2,197,2,2,89,2,2,7,2,2,5,2,2,29243,2,2,3527,2,2,337,2,2,13,2,2,0,0,0,0,3,2,197,3,2,3,312617,2,3,3,2,3,3,2,673,3,2,3,5,2,3,3,2,3,3,2,21881,3,0,0,0,0,2,11,2,2,71,2,2,5,2,2,5,2,2,23,2,2,5,2,2,5,2,2,540301,2,2,11,2,2,0,0,0,0,2,157,2,2,7,2,2,7,2,2,173,2,2,7,2,2,7,2,2,271,2,2,23,2,2,0,2,2,0,0,0,0,11,2,3,73,2,5,3,2,887,11,2,5,5,2,3,5,2,11,3,2,11,5,2,59,5,2,3,11,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,11,2,2,110479,2,2,0,2,2,3,2,2,13,2,2,302747,2,2,0,2,2,3,2,2,11,2,2,0,0,0,0,17,2,3,5,2,0,3,2,5,95111,2,0,89,2,3,17,2,17,3,2,23,23,2,5,23,2,3,4889,0,0,0,0,2,13,2,2,67,2,2,109,2,2,471943,2,2,2621,2,2,59,2,2,89,2,2,89,2,2,953,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,31,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,31,2,7,13,2,12037,13,2,0,89,2,53,271,2,11047,130087,2,13,7,2,13,13,2,0,353,2,7,31,0,0,0,0,2,17,2,2,43,2,2,89,2,2,89,2,2,17,2,2,79,2,2,17,2,2,0,2,2,3917,2,2,0,0,0,0,2,11,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,647,2,2,3,2,2,11,2,2,0,0,0,0,3,2,17,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,23,2,3,3,2,3,3,2,5,3,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,2,2,5,2,2,0,0,0,0,2,0,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,71,2,2,0,0,0,0,5,2,7,0,2,11,5,2,37,5,2,11,16657,2,17,11,2,5,7,2,5,11,2,89,2273,2,5,5,0,0,0,0,2,3,2,2,3,2,2,3,2,2,16657,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,0,0,0,0,2,31543,2,2,97,2,2,0,2,2,0,2,2,5,2,2,0,2,2,127,2,2,43,2,2,20173,2,2,0,0,0,0,7,2,5,97,2,5,157,2,7,0,2,5,5,2,5,5,2,0,73,2,7,5,2,7,5,2,53,53,0,0,0,0,2,0,2,2,17,2,2,1721,2,2,3,2,2,5,2,2,9343,2,2,79,2,2,3,2,2,222707,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,5,2,3,0,2,11,3,2,17,5,2,11,563,2,3,11,2,5,3,2,5,11,2,17,17,2,3,5,0,0,0,0,2,13,2,2,23,2,2,0,2,2,3,2,2,11,2,2,23,2,2,0,2,2,3,2,2,271,2,2,0,0,0,0,2,5,2,2,5,2,2,11,2,2,11,2,2,23,2,2,11,2,2,11,2,2,5,2,2,5,2,2,0,0,0,0,3,2,11,3,2,3,701,2,3,3,2,3,3,2,11,3,2,3,17,2,3,3,2,3,3,2,56929,3,0,0,0,0,2,11,2,2,51449,2,2,17,2,2,7,2,2,59,2,2,17,2,2,0,2,2,0,2,2,11,2,2,0,0,0,0,2,0,2,2,23,2,2,17,2,2,2399,2,2,5,2,2,13,2,2,103,2,2,13,2,2,17,2,2,0,0,0,0,7,2,3,20959,2,7,3,2,7,17,2,13,7,2,3,7,2,41,3,2,7,7,2,7,7,2,3,13,0,0,0,0,2,3,2,2,3,2,2,3,2,2,71,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,0,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,13,2,2,3,2,2,61487,2,2,0,0,0,0,7,2,3,13,2,7,3,2,7,89,2,51749,7,2,3,7,2,13,3,2,7,7,2,7,7,2,3,0,0,0,0,0,2,11,2,2,739,2,2,157,2,2,7,2,2,0,2,2,363533,2,2,13,2,2,19181,2,2,11,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,72101,2,2,3,2,2,0,0,0,0,11,2,5,8597,2,5,11,2,11197,11,2,5,5,2,5,5,2,11,17,2,11,5,2,180497,5,2,11,11,0,0,0,0,2,0,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,11,2,2,448999,2,2,0,0,0,0,2,11,2,2,0,2,2,5,2,2,3,2,2,67,2,2,5,2,2,5,2,2,3,2,2,11,2,2,0,0,0,0,3,2,23,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,23,2,3,3,2,3,3,2,23,3,0,0,0,0,2,0,2,2,13,2,2,13,2,2,3,2,2,5,2,2,0,2,2,0,2,2,3,2,2,68737,2,2,0,0,0,0,2,5,2,2,5,2,2,37,2,2,3,2,2,89,2,2,31,2,2,53,2,2,3,2,2,5,2,2,0,0,0,0,31,2,197,5,2,206917,61,2,5,2029,2,0,137,2,0,881,2,59,5,2,61,0,2,5,229,2,31,31,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,229,2,2,3,2,2,0,0,0,0,2,11,2,2,127669,2,2,5,2,2,5,2,2,197,2,2,5,2,2,5,2,2,149,2,2,11,2,2,0,0,0,0,17,2,0,11,2,13,0,2,179,5231,2,0,13,2,17,17,2,17,17,2,23,23,2,11,23,2,13,108967,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,2,2,5,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1399,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,7,2,3,0,2,7,3,2,7,0,2,11,7,2,3,7,2,71,3,2,7,7,2,7,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime385940377331, by decide +kernel, 17, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940366113, by decide +kernel, 21, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940358361, by decide +kernel, 16, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940323211, by decide +kernel, 18, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940258687, by decide +kernel, 26, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940183641, by decide +kernel, 27, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385939864699, by decide +kernel, 29, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385939845119, by decide +kernel, 29, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385939540123, by decide +kernel, 30, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385939033811, by decide +kernel, 31, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385938181039, by decide +kernel, 32, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385936855481, by decide +kernel, 33, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385934676041, by decide +kernel, 34, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385933188799, by decide +kernel, 29, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385922067283, by decide +kernel, 30, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385901291911, by decide +kernel, 38, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385894614851, by decide +kernel, 6, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385820563571, by decide +kernel, 17, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385814862281, by decide +kernel, 34, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385796407351, by decide +kernel, 37, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385774799939, by decide +kernel, 41, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385506513547, by decide +kernel, 43, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime384104068177, by decide +kernel, 46, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime383790370949, by decide +kernel, 22, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime383790070849, by decide +kernel, 28, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime383766230843, by decide +kernel, 37, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime382969164947, by decide +kernel, 47, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime380311618513, by decide +kernel, 21, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime378161638031, by decide +kernel, 49, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime378154960979, by decide +kernel, 49, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime378041823119, by decide +kernel, 49, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime365575314721, by decide +kernel, 51, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime365574394841, by decide +kernel, 51, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime364754145361, by decide +kernel, 51, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime352989079249, by decide +kernel, 52, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime347360348983, by decide +kernel, 14, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime299672808803, by decide +kernel, 54, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime299672808371, by decide +kernel, 54, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime299672754523, by decide +kernel, 54, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime121241001347, by decide +kernel, 42, 29, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime20505083897, by decide +kernel, 57, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime20505076001, by decide +kernel, 57, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps11 : List ℕ := [385940379313,385940378491,385940377483,385940374483,385940373323,385940372171,385940333699,385940007991,385939394977,385937829073,385925449739,385925441819,385925395451,385922899331,385922898721,385901271187,385894614257,385894603921,385877134081,385838045933,385820490151,385820443783,385672323667,385626700427,385238970203,384759711697,380311629323,380311628857,373354111063,373347434011,371204117059,370936205347,365575368577,365574394849,365529603793,347360342603,347360320711,283801645201,121508915651,121508915041,19683860281]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,48341,2,2,739,2,2,5,2,2,5,2,2,0,2,2,5,2,2,5,2,2,7,2,2,547,2,2,0,0,0,0,3,2,621241,3,2,3,11,2,3,3,2,3,3,2,73,3,2,3,5,2,3,3,2,3,3,2,11,3,0,0,0,0,2,5,2,2,5,2,2,31,2,2,3,2,2,43,2,2,83,2,2,31,2,2,3,2,2,5,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2,3,3,2,23,3,0,0,0,0,2,5,2,2,5,2,2,11,2,2,7,2,2,53,2,2,11,2,2,11,2,2,5,2,2,5,2,2,0,0,0,0,2,11,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,11,2,2,0,0,0,0,149,2,7,13,2,59,13,2,61651,269,2,83,17,2,269,2083,2,13,7,2,13,13,2,71,31,2,7,769,0,0,0,0,2,13,2,2,107,2,2,47,2,2,7,2,2,11,2,2,284623,2,2,173,2,2,131,2,2,37,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,56531,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,0,0,0,0,17,2,3,7,2,101,3,2,19,7,2,7,67,2,3,17,2,7,3,2,0,71,2,0,19,2,3,7,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,383,2,2,3,2,2,0,0,0,0,4943,2,11,67,2,0,7,2,281,37,2,409,11,2,7,0,2,0,0,2,152183,263,2,0,11,2,51803,0,0,0,0,0,2,23801,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,5527,2,2,3,2,2,19,2,2,0,0,0,0,2,0,2,2,613,2,2,11,2,2,11,2,2,5,2,2,11,2,2,11,2,2,7,2,2,271,2,2,0,0,0,0,31,2,17,0,2,11,7,2,0,23,2,11,17,2,7,11,2,71,23,2,17,11,2,89,0,2,23,31,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,769,2,2,3,2,2,0,0,0,0,2,0,2,2,37,2,2,0,2,2,3,2,2,11,2,2,311,2,2,461,2,2,3,2,2,0,2,2,0,0,0,0,3,2,31,3,2,3,5,2,3,3,2,3,3,2,0,3,2,3,0,2,3,3,2,3,3,2,5,3,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,268529,2,2,23,2,2,11,2,2,7,2,2,5,2,2,11,2,2,11,2,2,4877,2,2,0,2,2,0,0,0,0,7,2,3,0,2,5,3,2,7,2503,2,5,5,2,3,5,2,127817,3,2,7,5,2,7,5,2,3,149,0,0,0,0,2,283,2,2,11,2,2,139,2,2,7,2,2,31,2,2,23,2,2,0,2,2,11,2,2,59,2,2,0,0,0,0,2,5,2,2,5,2,2,83,2,2,7,2,2,239,2,2,23,2,2,0,2,2,5,2,2,5,2,2,0,0,0,0,3,2,5,3,2,3,11,2,3,3,2,3,3,2,5,3,2,3,37,2,3,3,2,3,3,2,11,3,0,0,0,0,2,7,2,2,17,2,2,5,2,2,3,2,2,85577,2,2,5,2,2,5,2,2,3,2,2,7,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,0,0,0,0,3,2,7,3,2,3,19,2,3,3,2,3,3,2,227,3,2,3,7,2,3,3,2,3,3,2,7,3,0,0,0,0,2,17,2,2,2999,2,2,127,2,2,61,2,2,17,2,2,61,2,2,17,2,2,7,2,2,151,2,2,0,0,0,0,2,13,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,3259,2,2,3,2,2,197,2,2,0,0,0,0,11,2,5,71,2,5,7,2,435847,11,2,5,5,2,5,5,2,11,263,2,11,5,2,127,5,2,11,11,0,0,0,0,2,227,2,2,13,2,2,13,2,2,1607,2,2,5,2,2,10169,2,2,31,2,2,7,2,2,19,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13499,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,0,0,0,0,0,2,3,5,2,25801,3,2,5,0,2,0,17,2,3,0,2,13,3,2,13,13,2,5,283,2,3,163,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,71,2,2,3,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,5,2,7,0,2,2069,5,2,13,5,2,1787,101,2,41,569,2,5,7,2,5,101,2,307,31,2,5,5,0,0,0,0,2,0,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,151,2,2,3,2,2,71879,2,2,0,0,0,0,2,17,2,2,9221,2,2,5,2,2,5,2,2,17,2,2,5,2,2,5,2,2,41,2,2,23,2,2,0,0,0,0,5,2,7,23,2,47,5,2,769,5,2,43,0,2,17,17,2,5,7,2,5,47,2,47,0,2,5,5,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,31,2,2,1217,2,2,7,2,2,3,2,2,5,2,2,0,0,0,0,3,2,11,3,2,3,37,2,3,3,2,3,3,2,11,3,2,3,0,2,3,3,2,3,3,2,0,3,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,11,2,2,11,2,2,33301,2,2,11,2,2,11,2,2,5,2,2,5,2,2,0,0,0,0,5,2,3,113,2,7,3,2,7,5,2,11,7,2,3,7,2,5,3,2,5,7,2,7,7,2,3,5,0,0,0,0,2,1483,2,2,83,2,2,149,2,2,773,2,2,381103,2,2,37,2,2,37,2,2,7,2,2,313,2,2,0,0,0,0,2,0,2,2,547,2,2,89,2,2,89,2,2,11,2,2,0,2,2,307,2,2,7,2,2,173,2,2,0,0,0,0,3,2,31,3,2,3,0,2,3,3,2,3,3,2,0,3,2,3,0,2,3,3,2,3,3,2,21347,3,0,0,0,0,2,80149,2,2,31,2,2,19,2,2,3,2,2,37,2,2,18521,2,2,167,2,2,3,2,2,19,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,3,2,17,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,23,3,0,0,0,0,2,23,2,2,11,2,2,234659,2,2,7,2,2,31,2,2,509,2,2,23,2,2,11,2,2,23,2,0,0,0,0,0,2,11491,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,67,2,2,3,2,2,0,2,0,0,0,0,0,11,2,7,5,2,37,11,2,5,11,2,73,431,2,83,67,2,11,5,2,11,0,2,5,67,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime385940379313, by decide +kernel, 15, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940378491, by decide +kernel, 17, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940377483, by decide +kernel, 18, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940374483, by decide +kernel, 18, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940373323, by decide +kernel, 20, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940372171, by decide +kernel, 20, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940333699, by decide +kernel, 24, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940007991, by decide +kernel, 2, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385939394977, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385937829073, by decide +kernel, 15, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385925449739, by decide +kernel, 36, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385925441819, by decide +kernel, 36, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385925395451, by decide +kernel, 36, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385922899331, by decide +kernel, 36, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385922898721, by decide +kernel, 15, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385901271187, by decide +kernel, 38, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385894614257, by decide +kernel, 15, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385894603921, by decide +kernel, 21, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385877134081, by decide +kernel, 39, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385838045933, by decide +kernel, 40, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385820490151, by decide +kernel, 25, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385820443783, by decide +kernel, 26, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385672323667, by decide +kernel, 42, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385626700427, by decide +kernel, 12, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385238970203, by decide +kernel, 44, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime384759711697, by decide +kernel, 45, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime380311629323, by decide +kernel, 12, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime380311628857, by decide +kernel, 15, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime373354111063, by decide +kernel, 50, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime373347434011, by decide +kernel, 50, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime371204117059, by decide +kernel, 18, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime370936205347, by decide +kernel, 42, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime365575368577, by decide +kernel, 51, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime365574394849, by decide +kernel, 51, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime365529603793, by decide +kernel, 51, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime347360342603, by decide +kernel, 20, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime347360320711, by decide +kernel, 23, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime283801645201, by decide +kernel, 45, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime121508915651, by decide +kernel, 56, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime121508915041, by decide +kernel, 15, 29, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime19683860281, by decide +kernel, 57, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps27 : List ℕ := [385940379871,385940369153,385940368721,385940362393,385940333731,385940175769,385939405931,385937829089,385937818753,385936713401,385934677157,385933703039,385933628027,385925449747,385922888401,385922702929,385894614883,385877131097,385874583713,385820564959,385811337727,385672323683,385626700579,385626689641,385623176009,384804502769,383790388307,371140873673,365557888273,347360347787,347336191567,332624088931,332624088871,332624068199,299670258427,284936548387,246356516507,157938954967,121508915057,20505083777,14876333321]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,47,2,2,29,2,2,49451,2,2,3,2,2,41,2,2,13,2,2,37,2,2,3,2,2,10651,2,2,0,0,0,0,5,2,61,621241,2,7,5,2,7,5,2,1279,7,2,101,7,2,5,199,2,5,7,2,7,7,2,5,5,0,0,0,0,2,3,2,2,3,2,2,3,2,2,53,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,570667,2,2,19,2,2,181,2,2,19,2,2,11,2,2,203641,2,2,1193,2,2,19,2,2,328103,2,2,0,0,0,0,570667,2,7,5,2,197,19,2,5,701,2,323923,373,2,0,163061,2,23,5,2,0,307,2,5,19,2,7,23,0,0,0,0,2,7,2,2,5807,2,2,239,2,2,3,2,2,5,2,2,0,2,2,7,2,2,3,2,2,7,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,0,0,0,0,233,2,3,7,2,5,3,2,577,7,2,5,5,2,3,5,2,7,3,2,229253,5,2,31,5,2,3,7,0,0,0,0,2,7,2,2,349,2,2,1033,2,2,3,2,2,17,2,2,1361,2,2,7,2,2,3,2,2,7,2,2,0,0,0,0,2,5,2,2,5,2,2,13,2,2,23,2,2,17,2,2,7757,2,2,17,2,2,5,2,2,5,2,2,0,0,0,0,3,2,5,3,2,3,23,2,3,3,2,3,3,2,5,3,2,3,19,2,3,3,2,3,3,2,101,3,0,0,0,0,2,0,2,2,7,2,2,7,2,2,17,2,2,5,2,2,7,2,2,0,2,2,17,2,2,50893,2,2,0,0,0,0,2,7,2,2,2243,2,2,5,2,2,5,2,2,61,2,2,5,2,2,5,2,2,0,2,2,7,2,2,0,0,0,0,270923,2,3,11,2,24547,3,2,163,347,2,2297,101,2,3,0,2,2531,3,2,29,101,2,11,47791,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,31,2,2,3,2,2,0,0,0,0,2,563,2,2,13,2,2,5,2,2,3,2,2,61,2,2,5,2,2,5,2,2,3,2,2,0,2,2,0,0,0,0,113,2,3,17,2,5,3,2,67,29,2,5,5,2,3,5,2,23,3,2,487,5,2,29,5,2,3,23,0,0,0,0,2,103,2,2,7,2,2,7,2,2,1283,2,2,7,2,2,7,2,2,199,2,2,199,2,2,89,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,283,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,113,2,0,31,2,7817,0,2,23,937,2,181,23,2,31,0,2,0,3119,2,0,124783,2,31,43,2,127,131,0,0,0,0,2,0,2,2,1223,2,2,937,2,2,7,2,2,709,2,2,1103,2,2,761,2,2,37,2,2,157,2,2,0,0,0,0,2,7,2,2,17,2,2,5,2,2,3,2,2,43,2,2,5,2,2,5,2,2,3,2,2,7,2,2,0,0,0,0,3,2,0,3,2,3,17,2,3,3,2,3,3,2,79,3,2,3,5,2,3,3,2,3,3,2,13,3,0,0,0,0,2,7,2,2,83,2,2,240869,2,2,3,2,2,11,2,2,0,2,2,7,2,2,3,2,2,7,2,2,0,0,0,0,2,7,2,2,283,2,2,773,2,2,3,2,2,5,2,2,1103,2,2,7,2,2,3,2,2,7,2,2,0,0,0,0,257,2,13,5,2,107,29,2,5,0,2,17,23,2,47,129121,2,0,5,2,29,17,2,5,71,2,1549,107,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,7,2,2,1303,2,2,7,2,2,7,2,2,24473,2,2,5,2,2,5,2,2,0,0,0,0,19,2,13,7,2,17,17,2,13,7,2,7,647,2,19,19,2,7,19,2,29,211,2,17,17,2,17,7,0,0,0,0,2,5,2,2,5,2,2,59,2,2,3,2,2,397,2,2,113,2,2,113,2,2,3,2,2,5,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1997,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,384641,2,3,5,2,313,3,2,5,5431,2,47,0,2,3,167,2,47,3,2,0,53,2,5,2663,2,3,47,0,0,0,0,2,47,2,2,0,2,2,5,2,2,3,2,2,167,2,2,5,2,2,5,2,2,3,2,2,131,2,2,0,0,0,0,2,1321,2,2,7,2,2,7,2,2,6871,2,2,7,2,2,7,2,2,0,2,2,887,2,2,101,2,2,0,0,0,0,3,2,0,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,11,2,3,3,2,3,3,2,5,3,0,0,0,0,2,439,2,2,977,2,2,5,2,2,5,2,2,20611,2,2,5,2,2,5,2,2,181081,2,2,0,2,2,0,0,0,0,2,5,2,2,5,2,2,8273,2,2,7,2,2,31,2,2,0,2,2,307,2,2,5,2,2,5,2,2,0,0,0,0,37,2,3,7,2,1009,3,2,0,7,2,7,31,2,3,0,2,7,3,2,13,13,2,31,0,2,3,7,0,0,0,0,2,3,2,2,3,2,2,3,2,2,773,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,0,0,0,0,2,7,2,2,19,2,2,467,2,2,3,2,2,41,2,2,2357,2,2,7,2,2,3,2,2,7,2,2,0,0,0,0,347209,2,3,7,2,181,3,2,19,7,2,7,0,2,3,31,2,7,3,2,139,97,2,41,19,2,3,7,0,0,0,0,2,223,2,2,29,2,2,5,2,2,5,2,2,61,2,2,5,2,2,5,2,2,233,2,2,109,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,34939,2,2,3,2,2,0,0,0,0,7,2,5413,11,2,7,13,2,7,5347,2,17,7,2,0,7,2,13,13,2,7,7,2,7,7,2,67,97,0,0,0,0,2,7,2,2,31,2,2,613,2,2,139,2,2,5,2,2,331,2,2,7,2,2,31,2,2,7,2,2,0,0,0,0,2,17,2,2,71,2,2,10463,2,2,3,2,2,5,2,2,263,2,2,17,2,2,3,2,2,67,2,2,0,0,0,0,3,2,11,3,2,3,139,2,3,3,2,3,3,2,11,3,2,3,19,2,3,3,2,3,3,2,103,3,0,0,0,0,2,5,2,2,5,2,2,137,2,2,3,2,2,449,2,2,376483,2,2,2341,2,2,3,2,2,5,2,2,0,0,0,0,2,59,2,2,10789,2,2,4639,2,2,3,2,2,839,2,2,1741,2,2,83,2,2,3,2,2,739,2,2,0,0,0,0,7,2,5,31,2,5,7001,2,7,53719,2,5,5,2,5,5,2,0,71,2,7,5,2,7,5,2,97879,257,0,0,0,0,2,3,2,2,3,2,2,3,2,2,353621,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,0,2,2,0,2,2,97,2,2,0,2,2,5,2,2,181,2,2,71,2,2,131839,2,2,359,2,2,0,0,0,0,5,2,7,17,2,3701,5,2,251,5,2,17,1231,2,131,0,2,5,7,2,5,17,2,359,0,2,5,5,0,0,0,0,2,7,2,2,29,2,2,0,2,2,3,2,2,11,2,2,13,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,5,2,3,7,2,0,3,2,13,5,2,7,557,2,3,227,2,5,3,2,5,337,2,0,61,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime385940379871, by decide +kernel, 13, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940369153, by decide +kernel, 21, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940368721, by decide +kernel, 21, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940362393, by decide +kernel, 22, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385940333731, by decide +kernel, 24, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385940175769, by decide +kernel, 27, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385939405931, by decide +kernel, 6, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385937829089, by decide +kernel, 15, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385937818753, by decide +kernel, 21, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385936713401, by decide +kernel, 33, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385934677157, by decide +kernel, 34, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385933703039, by decide +kernel, 7, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385933628027, by decide +kernel, 25, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385925449747, by decide +kernel, 36, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385922888401, by decide +kernel, 21, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385922702929, by decide +kernel, 27, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385894614883, by decide +kernel, 38, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385877131097, by decide +kernel, 39, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385874583713, by decide +kernel, 39, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385820564959, by decide +kernel, 13, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385811337727, by decide +kernel, 35, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime385672323683, by decide +kernel, 42, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385626700579, by decide +kernel, 6, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385626689641, by decide +kernel, 21, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime385623176009, by decide +kernel, 33, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime384804502769, by decide +kernel, 45, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime383790388307, by decide +kernel, 14, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime371140873673, by decide +kernel, 39, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime365557888273, by decide +kernel, 51, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime347360347787, by decide +kernel, 17, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime347336191567, by decide +kernel, 37, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime332624088931, by decide +kernel, 53, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime332624088871, by decide +kernel, 53, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime332624068199, by decide +kernel, 53, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime299670258427, by decide +kernel, 54, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime284936548387, by decide +kernel, 54, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime246356516507, by decide +kernel, 55, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime157938954967, by decide +kernel, 56, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime121508915057, by decide +kernel, 15, 29, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime20505083777, by decide +kernel, 57, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime14876333321, by decide +kernel, 57, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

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
  refine ⟨prime621241,?_,?_,?_⟩
  · exact ⟨385940377331, exact3.mpr (by decide +kernel)⟩
  · exact ⟨385940379313, exact11.mpr (by decide +kernel)⟩
  · exact ⟨385940379871, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example621241
