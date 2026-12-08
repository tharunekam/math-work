import CatalogueKernel
import ThreePrime71503C10

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example71503
open A154258.ThreeOriginals A154258.ThreePrime71503

def root : ℕ := 71503

def ps3 : List ℕ := [5112678979,5112678563,5112678427,5112673403,5112657899,5112622139,5112525937,5112482569,5112482153,5112302731,5111693897,5111332739,5111331587,5110479967,5110117657,5103430811,5097748651,5097748219,5095197641,5091673673,5088521131,5073590779,5066867419,4992835439,4992349867,4987161209,4844710427,4795474913,3977775817,3977772817,2962680823,2962669877,2962369777]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,97,2,2,23,2,2,5,2,2,3,2,2,173,2,2,5,2,2,5,2,2,3,0,0,0,0,0,0,0,0,0,71503,2,991,5,2,17987,29,2,5,373,2,1493,1327,2,199,113,2,97,5,2,29,163,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,71359,2,2,3,2,2,3,2,2,3,2,2,5,0,0,0,0,0,0,0,0,0,2,2069,2,2,12659,2,2,61,2,2,7,2,2,24821,2,2,1723,2,2,61,2,2,107,0,0,0,0,0,0,0,0,0,2069,2,5,0,2,5,0,2,1759,13,2,5,5,2,5,5,2,41257,347,2,19927,5,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,29,2,2,3,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,7,2,3,9551,2,7,3,2,7,13,2,3259,7,2,3,7,2,127,3,2,7,7,2,0,0,0,0,0,0,0,0,0,2,9551,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,0,0,0,0,0,0,0,0,0,2,1597,2,2,19,2,2,17,2,2,7,2,2,13,2,2,17,2,2,283,2,2,19,0,0,0,0,0,0,0,0,0,3,2,19,3,2,3,0,2,3,3,2,3,3,2,151,3,2,3,11,2,3,3,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,48449,2,2,31,2,2,43,2,2,31,2,2,13,2,2,5,0,0,0,0,0,0,0,0,0,2,19,2,2,7,2,2,7,2,2,0,2,2,5,2,2,7,2,2,19,2,2,11,0,0,0,0,0,0,0,0,0,139,2,3,47,2,13,3,2,73,47,2,46703,13,2,3,613,2,0,3,2,56149,3541,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,41737,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,2,71,2,2,29,2,2,79,2,2,3,2,2,5,2,2,19,2,2,47,2,2,3,0,0,0,0,0,0,0,0,0,19,2,3,47,2,79,3,2,0,47,2,0,4357,2,3,19,2,19,3,2,2539,139,2,0,0,0,0,0,0,0,0,0,2,13,2,2,199,2,2,5,2,2,5,2,2,0,2,2,5,2,2,5,2,2,59,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,0,0,0,0,0,0,0,0,0,0,5,2,7,13,2,29,5,2,11,5,2,41,0,2,0,0,2,5,7,2,5,13,2,0,0,0,0,0,0,0,0,0,2,277,2,2,23,2,2,5,2,2,5,2,2,139,2,2,5,2,2,5,2,2,0,0,0,0,0,0,0,0,0,0,2,83,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,0,2,2,3,0,0,0,0,0,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,0,2,3,3,2,0,0,0,0,0,0,0,0,0,2,73,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,14407,2,2,3,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,13,2,2,3,0,0,0,0,0,0,0,0,0,3001,2,5,0,2,5,0,2,389,569,2,5,5,2,5,5,2,31891,7,2,659,5,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,0,0,0,0,0,0,0,0,0,0,2,43,2,2,19,2,2,149,2,2,19,2,2,37,2,2,151,2,2,0,2,2,19,0,0,0,0,0,0,0,0,0,7,2,19,47,2,7,11,2,7,11,2,37,7,2,23,7,2,11,197,2,7,7,2,0,0,0,0,0,0,0,0,0,2,0,2,2,29,2,2,0,2,2,3,2,2,251,2,2,3907,2,2,83,2,2,3,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,457,2,3,8707,2,5,3,2,41,22859,2,5,5,2,3,5,2,0,3,2,0,5,2,0,0,0,0,0,0,0,0,0,2,13,2,2,11,2,2,67,2,2,3,2,2,5,2,2,64609,2,2,0,2,2,3,0,0,0,0,0,0,0,0,0,2,13001,2,2,13,2,2,13,2,2,0,2,2,33757,2,2,19,2,2,29,2,2,14551,0,0,0,0,0,0,0,0,0,3,2,0,3,2,3,0,2,3,3,2,3,3,2,19,3,2,3,5,2,3,3,2,0,0,0,0,0,0,0,0,0,2,13,2,2,0,2,2,1021,2,2,7,2,2,5,2,2,19,2,2,191,2,2,263,0,0,0,0,0,0,0,0,0,2,331,2,2,0,2,2,683,2,2,233,2,2,233,2,2,13,2,2,29101,2,2,13,0,0,0,0,0,0,0,0,0,5,2,3,631,2,7,3,2,7,5,2,13,7,2,3,7,2,5,3,2,5,7,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,2,30859,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,0,0,0,0,0,0,0,0,0,5,2,3,13,2,7,3,2,7,5,2,0,7,2,3,7,2,5,3,2,5,7,2,0,0,0,0,0,0,0,0,0,2,127,2,2,19,2,2,73,2,2,7,2,2,5,2,2,31,2,2,13,2,2,19,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,48589,2,2,3,2,2,3,2,2,3,2,2,5,0,0,0,0,0,0,0,0,0,13,2,5701,0,2,43,29,2,0,149,2,13,367,2,13,8111,2,211,29,2,29,73,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,101,2,2,7,2,2,7,2,2,73,2,2,5,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,17,2,2,3,2,2,37,2,2,17,2,2,47,2,2,0,0,0,0,0,0,0,0,0,0,3,2,19,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,373,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime5112678979, by decide +kernel, 6, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112678563, by decide +kernel, 6, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112678427, by decide +kernel, 12, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112673403, by decide +kernel, 18, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112657899, by decide +kernel, 14, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112622139, by decide +kernel, 18, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112525937, by decide +kernel, 21, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112482569, by decide +kernel, 27, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112482153, by decide +kernel, 27, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112302731, by decide +kernel, 19, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5111693897, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5111332739, by decide +kernel, 31, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5111331587, by decide +kernel, 31, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5110479967, by decide +kernel, 32, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5110117657, by decide +kernel, 21, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5103430811, by decide +kernel, 35, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5097748651, by decide +kernel, 36, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5097748219, by decide +kernel, 36, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5095197641, by decide +kernel, 15, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5091673673, by decide +kernel, 33, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5088521131, by decide +kernel, 37, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5073590779, by decide +kernel, 38, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5066867419, by decide +kernel, 24, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4992835439, by decide +kernel, 23, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4992349867, by decide +kernel, 29, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4987161209, by decide +kernel, 34, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4844710427, by decide +kernel, 42, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4795474913, by decide +kernel, 33, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime3977775817, by decide +kernel, 45, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime3977772817, by decide +kernel, 45, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime2962680823, by decide +kernel, 20, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2962669877, by decide +kernel, 22, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2962369777, by decide +kernel, 28, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩

def ps11 : List ℕ := [5112678029,5112677861,5112667633,5112624731,5112624697,5112536747,5111989109,5111508433,5111332687,5110126027,5109154417,5109154273,5109146521,5109100153,5109012313,5106604033,5106001963,5105926939,5097745643,5095197649,5091673681,5066911211,5049432593,4992864103,4992864049,4890529949,4844764699,4844756803,4795474921,4679163847,4531085203,4291455227,3976801681,2962658939,2962612571,2141443211,1126375693,287671283]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,59,2,2,367,2,2,2437,2,2,0,2,2,0,2,2,5,0,0,0,0,0,0,0,0,0,3,2,71503,3,2,3,41579,2,3,3,2,3,3,2,823,3,2,3,67,2,3,3,2,0,0,0,0,0,0,0,0,0,2,13,2,2,9551,2,2,0,2,2,3,2,2,48119,2,2,37,2,2,37,2,2,3,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,101,2,2,3,2,2,3,2,2,3,2,2,13903,0,0,0,0,0,0,0,0,0,3,2,2069,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,13,2,3,3,2,0,0,0,0,0,0,0,0,0,2,2069,2,2,12659,2,2,61,2,2,7,2,2,24821,2,2,1723,2,2,61,2,2,107,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,29,2,2,3,0,0,0,0,0,0,0,0,0,5,2,7,13,2,457,5,2,31,5,2,0,113,2,367,107,2,5,7,2,5,13,2,0,0,0,0,0,0,0,0,0,2,13,2,2,11,2,2,109,2,2,7,2,2,5,2,2,23,2,2,0,2,2,11,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,13,0,0,0,0,0,0,0,0,0,5,2,3,7,2,19,3,2,41,5,2,7,0,2,3,1889,2,5,3,2,5,0,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,199,2,2,3,2,2,3,2,2,3,2,2,41453,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,71,0,0,0,0,0,0,0,0,0,2213,2,139,5,2,11,7,2,5,131,2,11,599,2,7,11,2,0,5,2,9013,11,2,0,0,0,0,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,0,0,0,0,0,0,0,0,0,2,401,2,2,17,2,2,67,2,2,17,2,2,53,2,2,13,2,2,1163,2,2,7,0,0,0,0,0,0,0,0,0,5,2,19,181,2,67,5,2,1627,5,2,4019,19,2,7,0,2,5,0,2,5,71,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,5,0,0,0,0,0,0,0,0,0,2,593,2,2,11,2,2,151,2,2,3,2,2,5,2,2,29629,2,2,15139,2,2,3,0,0,0,0,0,0,0,0,0,3,2,5,3,2,3,0,2,3,3,2,3,3,2,5,3,2,3,31,2,3,3,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,181,2,2,3,2,2,3,2,2,3,2,2,5,0,0,0,0,0,0,0,0,0,2,19,2,2,1279,2,2,17,2,2,7,2,2,19,2,2,17,2,2,19,2,2,0,0,0,0,0,0,0,0,0,0,7,2,3,1297,2,7,3,2,7,0,2,4789,7,2,3,7,2,19,3,2,7,7,2,0,0,0,0,0,0,0,0,0,2,11,2,2,307,2,2,25939,2,2,7,2,2,5,2,2,0,2,2,197,2,2,0,0,0,0,0,0,0,0,0,0,2,557,2,2,19,2,2,11,2,2,7,2,2,131,2,2,11,2,2,11,2,2,19,0,0,0,0,0,0,0,0,0,3,2,3001,3,2,3,71,2,3,3,2,3,3,2,0,3,2,3,79,2,3,3,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,191,2,2,3,2,2,0,2,2,167,2,2,7,2,2,3,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,36671,0,0,0,0,0,0,0,0,0,3,2,7,3,2,3,67,2,3,3,2,3,3,2,11,3,2,3,5,2,3,3,2,0,0,0,0,0,0,0,0,0,2,19,2,2,0,2,2,5,2,2,5,2,2,19,2,2,5,2,2,5,2,2,7,0,0,0,0,0,0,0,0,0,2,13,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,0,0,0,0,0,0,0,0,0,73,2,457,0,2,0,7,2,2179,0,2,0,0,2,7,0,2,0,1289,2,0,3137,2,0,0,0,0,0,0,0,0,0,2,3617,2,2,13,2,2,13,2,2,17,2,2,0,2,2,37,2,2,37,2,2,7,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,199,2,2,3,2,2,3,2,2,3,2,2,83,0,0,0,0,0,0,0,0,0,11,2,3,13,2,29,3,2,0,11,2,211,19,2,3,307,2,11,3,2,11,13,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,157,2,2,3,2,2,3,2,2,3,2,2,7027,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,547,2,5,311,2,5,0,2,13,37,2,5,5,2,5,5,2,83,7,2,79,5,2,0,0,0,0,0,0,0,0,0,2,61,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,0,2,2,3,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,6451,2,2,7,2,2,19,2,2,3167,2,2,19,2,2,5,0,0,0,0,0,0,0,0,0,19,2,5,0,2,5,68239,2,23,0,2,5,5,2,5,5,2,19,7,2,0,5,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,191,0,0,0,0,0,0,0,0,0,2,7,2,2,19,2,2,109,2,2,3,2,2,5737,2,2,25793,2,2,7,2,2,3,0,0,0,0,0,0,0,0,0,3,2,13,3,2,3,137,2,3,3,2,3,3,2,0,3,2,3,5,2,3,3,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,0,0,0,0,0,0,0,0,0,0,2,131,2,2,13,2,2,13,2,2,0,2,2,557,2,2,37,2,2,37,2,2,0,0,0,0,0,0,0,0,0,0,7,2,3,137,2,5,3,2,7,19,2,5,5,2,3,5,2,0,3,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime5112678029, by decide +kernel, 16, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112677861, by decide +kernel, 4, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112667633, by decide +kernel, 21, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112624731, by decide +kernel, 24, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112624697, by decide +kernel, 9, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112536747, by decide +kernel, 12, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5111989109, by decide +kernel, 28, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5111508433, by decide +kernel, 27, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5111332687, by decide +kernel, 31, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5110126027, by decide +kernel, 18, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109154417, by decide +kernel, 33, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109154273, by decide +kernel, 33, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109146521, by decide +kernel, 33, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109100153, by decide +kernel, 33, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109012313, by decide +kernel, 33, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5106604033, by decide +kernel, 33, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5106001963, by decide +kernel, 2, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5105926939, by decide +kernel, 25, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5097745643, by decide +kernel, 36, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5095197649, by decide +kernel, 15, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5091673681, by decide +kernel, 33, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5066911211, by decide +kernel, 18, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5049432593, by decide +kernel, 39, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4992864103, by decide +kernel, 2, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4992864049, by decide +kernel, 10, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4890529949, by decide +kernel, 40, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4844764699, by decide +kernel, 42, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4844756803, by decide +kernel, 42, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4795474921, by decide +kernel, 33, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4679163847, by decide +kernel, 43, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4531085203, by decide +kernel, 42, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4291455227, by decide +kernel, 12, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime3976801681, by decide +kernel, 45, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime2962658939, by decide +kernel, 23, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2962612571, by decide +kernel, 25, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2141443211, by decide +kernel, 47, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime1126375693, by decide +kernel, 46, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime287671283, by decide +kernel, 48, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps27 : List ℕ := [5112679031,5112678799,5112678451,5112677503,5112674851,5112661261,5112660169,5112632659,5112624137,5112557579,5112536873,5112428329,5112340489,5112306923,5112306559,5112278279,5112144071,5111704867,5111704723,5111658499,5110479991,5110128593,5109932209,5109296587,5106001603,5105984269,5100299093,5088149119,5066081771,5051983459,4992864119,4992846409,4953775951,4844764739,4798999481,4798996931,4291455379,4023541091,3276346397,3269690077,2962683431,2962669901,2960509303,2141091863,1126375709,305152051]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,2,17189,2,2,563,2,2,3,2,2,5,2,2,13,2,2,0,2,2,3,0,0,0,0,0,0,0,0,0,7,2,5,71503,2,5,11,2,7,11,2,5,5,2,5,5,2,11,5953,2,7,5,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,66931,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,2,73,2,2,11,2,2,5,2,2,5,2,2,347,2,2,5,2,2,5,2,2,11,0,0,0,0,0,0,0,0,0,73,2,7,2069,2,19,257,2,23,19,2,37,23,2,433,52453,2,13513,7,2,911,0,2,0,0,0,0,0,0,0,0,0,2,7,2,2,89,2,2,11,2,2,3,2,2,0,2,2,11,2,2,7,2,2,3,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,101,2,2,3,2,2,3,2,2,3,2,2,13903,0,0,0,0,0,0,0,0,0,991,2,3,7,2,37,3,2,251,7,2,7,0,2,3,0,2,7,3,2,0,113,2,0,0,0,0,0,0,0,0,0,2,7,2,2,29,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,0,0,0,0,0,0,0,0,0,2,12659,2,2,13,2,2,13,2,2,29,2,2,29,2,2,5279,2,2,43,2,2,23,0,0,0,0,0,0,0,0,0,3,2,13,3,2,3,0,2,3,3,2,3,3,2,0,3,2,3,653,2,3,3,2,0,0,0,0,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,11,2,2,1171,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,0,2,2,127,2,2,0,2,2,0,2,2,7,2,2,5,0,0,0,0,0,0,0,0,0,5,2,3,139,2,23,3,2,19,5,2,0,11,2,3,23,2,5,3,2,5,89,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,5,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,3,2,2,29,2,2,11,2,2,11,2,2,3,0,0,0,0,0,0,0,0,0,35363,2,3,19,2,11,3,2,23,97,2,11,13,2,3,11,2,59,3,2,0,11,2,0,0,0,0,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,43,2,2,5,2,2,7,2,2,331,2,2,0,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,2531,2,11399,5,2,641,19,2,5,0,2,61,61,2,61,61,2,311,5,2,181,7727,2,0,0,0,0,0,0,0,0,0,2,691,2,2,0,2,2,0,2,2,7,2,2,5,2,2,0,2,2,0,2,2,0,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,3,2,2,0,2,2,11,2,2,7,2,2,3,0,0,0,0,0,0,0,0,0,3,2,0,3,2,3,29,2,3,3,2,3,3,2,0,3,2,3,11,2,3,3,2,0,0,0,0,0,0,0,0,0,2,7,2,2,11,2,2,5,2,2,3,2,2,29,2,2,5,2,2,5,2,2,3,0,0,0,0,0,0,0,0,0,2,7,2,2,0,2,2,31,2,2,3,2,2,19,2,2,43,2,2,7,2,2,3,0,0,0,0,0,0,0,0,0,11,2,13,3001,2,53,11,2,13,11,2,0,0,2,37,0,2,11,41,2,11,19973,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,23,0,0,0,0,0,0,0,0,0,2,587,2,2,7,2,2,7,2,2,0,2,2,7,2,2,7,2,2,89,2,2,13,0,0,0,0,0,0,0,0,0,5,2,13,7,2,73,5,2,13,5,2,7,0,2,1171,0,2,5,0,2,5,839,2,0,0,0,0,0,0,0,0,0,2,1627,2,2,11093,2,2,43,2,2,3,2,2,29,2,2,4243,2,2,15809,2,2,3,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,0,0,0,0,0,0,0,0,0,0,11,2,3,457,2,23,3,2,19,11,2,43,17,2,3,23,2,11,3,2,11,199,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,23,2,2,3,2,2,23,2,2,0,2,2,29,2,2,3,0,0,0,0,0,0,0,0,0,2,53,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,11,0,0,0,0,0,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,0,2,3,3,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,11,2,2,0,2,2,11,2,2,11,2,2,5,0,0,0,0,0,0,0,0,0,2,11,2,2,29,2,2,23,2,2,7,2,2,23,2,2,3011,2,2,0,2,2,131,0,0,0,0,0,0,0,0,0,29,2,3,5,2,29803,3,2,5,7,2,7,17,2,3,61,2,7,3,2,13,13,2,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,13,0,0,0,0,0,0,0,0,0,2,7,2,2,173,2,2,1009,2,2,3,2,2,5,2,2,109,2,2,7,2,2,3,0,0,0,0,0,0,0,0,0,0,2,3,5,2,19,3,2,5,7,2,7,97,2,3,311,2,7,3,2,55849,0,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,11,2,2,43,2,2,11,2,2,11,2,2,5,0,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,157,2,2,3,2,2,3,2,2,3,2,2,23,0,0,0,0,0,0,0,0,0,5,2,11,13,2,7,5,2,7,5,2,29,7,2,11,7,2,5,13,2,5,7,2,0,0,0,0,0,0,0,0,0,2,7,2,2,43,2,2,29287,2,2,0,2,2,43,2,2,0,2,2,7,2,2,0,0,0,0,0,0,0,0,0,0,2,229,2,2,7919,2,2,11,2,2,3,2,2,0,2,2,11,2,2,11,2,2,0,0,0,0,0,0,0,0,0,0,3,2,0,3,2,3,4481,2,3,3,2,3,3,2,509,3,2,3,5,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime5112679031, by decide +kernel, 2, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112678799, by decide +kernel, 13, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112678451, by decide +kernel, 12, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112677503, by decide +kernel, 14, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112674851, by decide +kernel, 19, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112661261, by decide +kernel, 22, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112660169, by decide +kernel, 21, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112632659, by decide +kernel, 24, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112624137, by decide +kernel, 15, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112557579, by decide +kernel, 26, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112536873, by decide +kernel, 9, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112428329, by decide +kernel, 27, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112340489, by decide +kernel, 27, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5112306923, by decide +kernel, 7, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112306559, by decide +kernel, 14, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112278279, by decide +kernel, 23, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5112144071, by decide +kernel, 29, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5111704867, by decide +kernel, 30, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5111704723, by decide +kernel, 12, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5111658499, by decide +kernel, 24, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5110479991, by decide +kernel, 32, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5110128593, by decide +kernel, 9, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109932209, by decide +kernel, 27, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5109296587, by decide +kernel, 30, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5106001603, by decide +kernel, 14, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5105984269, by decide +kernel, 22, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5100299093, by decide +kernel, 34, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5088149119, by decide +kernel, 37, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5066081771, by decide +kernel, 30, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5051983459, by decide +kernel, 36, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4992864119, by decide +kernel, 2, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4992846409, by decide +kernel, 22, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4953775951, by decide +kernel, 38, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime4844764739, by decide +kernel, 42, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4798999481, by decide +kernel, 9, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4798996931, by decide +kernel, 18, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4291455379, by decide +kernel, 6, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime4023541091, by decide +kernel, 42, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime3276346397, by decide +kernel, 46, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime3269690077, by decide +kernel, 46, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2962683431, by decide +kernel, 19, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2962669901, by decide +kernel, 22, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2960509303, by decide +kernel, 32, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime2141091863, by decide +kernel, 47, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime1126375709, by decide +kernel, 46, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime305152051, by decide +kernel, 48, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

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
  refine ⟨prime71503,?_,?_,?_⟩
  · exact ⟨5112678979, exact3.mpr (by decide +kernel)⟩
  · exact ⟨5112678029, exact11.mpr (by decide +kernel)⟩
  · exact ⟨5112679031, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example71503
