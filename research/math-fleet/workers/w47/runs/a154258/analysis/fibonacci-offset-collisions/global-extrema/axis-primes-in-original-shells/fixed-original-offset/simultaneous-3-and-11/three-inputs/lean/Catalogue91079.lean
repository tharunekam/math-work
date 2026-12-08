import CatalogueKernel
import ThreePrime91079C10

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example91079
open A154258.ThreeOriginals A154258.ThreePrime91079

def root : ℕ := 91079

def ps3 : List ℕ := [8295384179,8295384067,8295383947,8295383659,8295380609,8295376289,8295359327,8295329921,8295242107,8295184801,8295045697,8295011911,8294870011,8294849279,8294551763,8294409931,8294036819,8292833827,8289309257,8287360919,8286136043,8280453451,8277071443,8249619011,8232083969,8175569327,8175055099,8174223059,7981702139,7855212751,7742074891,7474158011,7474149649,7160478049,6846801553,6145392587,6145392443,6145075009,5443984087,5324169167,3487857259]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,47,2,2,0,2,2,17,2,2,3,2,2,11,2,2,17,2,2,0,2,2,3,2,0,0,0,0,0,0,0,0,91079,2,103,23,2,17,17,2,17,17,2,86371,24337,2,379,577,2,23,53,2,2203,491,2,17,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,44711,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,13,2,2,7,2,2,53,2,2,113,2,2,113,2,2,5,2,0,0,0,0,0,0,0,0,5,2,13,19,2,0,5,2,13,5,2,19,0,2,71,0,2,5,0,2,5,19,2,1831,0,0,0,0,0,0,0,0,2,13,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7937,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,7,2,3,5,2,7,3,2,5,0,2,0,7,2,3,7,2,17,3,2,7,7,2,5,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,71,2,2,3,2,0,0,0,0,0,0,0,0,2,5717,2,2,87553,2,2,907,2,2,7,2,2,5,2,2,59,2,2,251,2,2,1451,2,0,0,0,0,0,0,0,0,3,2,87553,3,2,3,0,2,3,3,2,3,3,2,0,3,2,3,5,2,3,3,2,3,0,0,0,0,0,0,0,0,2,541,2,2,0,2,2,5,2,2,5,2,2,0,2,2,5,2,2,5,2,2,0,2,0,0,0,0,0,0,0,0,2,13,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,11,2,2,0,2,0,0,0,0,0,0,0,0,109,2,3,37,2,5,3,2,0,127,2,5,5,2,3,5,2,443,3,2,8597,5,2,379,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,521,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,2,491,2,2,181,2,2,79,2,2,3,2,2,14303,2,2,41,2,2,41,2,2,3,2,0,0,0,0,0,0,0,0,17,2,3,5,2,79,3,2,5,877,2,59,37,2,3,17,2,17,3,2,0,0,2,5,0,0,0,0,0,0,0,0,2,113,2,2,59,2,2,137,2,2,0,2,2,11,2,2,13,2,2,941,2,2,13,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,31,2,2,3,2,2,3,2,2,3,2,2,5,2,0,0,0,0,0,0,0,0,31,2,7,11,2,131,53,2,79,13,2,53,37,2,43,13,2,499,7,2,389,0,2,11,0,0,0,0,0,0,0,0,2,17,2,2,13,2,2,13,2,2,2549,2,2,11,2,2,3119,2,2,17,2,2,71,2,0,0,0,0,0,0,0,0,2,35221,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,41,2,2,3,2,0,0,0,0,0,0,0,0,3,2,17,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,37,2,3,3,2,3,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,13217,2,2,3,2,0,0,0,0,0,0,0,0,2,107,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,5,2,7,71,2,37,5,2,0,5,2,1117,0,2,17,17,2,5,7,2,5,103,2,73,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,0,2,0,0,0,0,0,0,0,0,2,0,2,2,3701,2,2,44207,2,2,0,2,2,5,2,2,751,2,2,0,2,2,57241,2,0,0,0,0,0,0,0,0,7,2,5,101,2,5,0,2,7,1451,2,5,5,2,5,5,2,0,36713,2,7,5,2,7,0,0,0,0,0,0,0,0,2,47,2,2,17,2,2,0,2,2,3,2,2,5,2,2,0,2,2,0,2,2,3,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,5,2,3,13,2,17,3,2,17,5,2,47,44687,2,3,0,2,5,3,2,5,13,2,17,0,0,0,0,0,0,0,0,2,47,2,2,53,2,2,11,2,2,3,2,2,0,2,2,11,2,2,11,2,2,3,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,17,2,2,0,2,2,1087,2,2,17,2,2,83,2,2,5,2,0,0,0,0,0,0,0,0,3,2,13,3,2,3,0,2,3,3,2,3,3,2,17,3,2,3,17,2,3,3,2,3,0,0,0,0,0,0,0,0,2,131,2,2,1483,2,2,17,2,2,7,2,2,349,2,2,13,2,2,7459,2,2,13,2,0,0,0,0,0,0,0,0,2,113,2,2,17707,2,2,17,2,2,13,2,2,5,2,2,17,2,2,173,2,2,59,2,0,0,0,0,0,0,0,0,7,2,3,11,2,7,3,2,7,17,2,0,7,2,3,7,2,59,3,2,7,7,2,7,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,211,2,2,3,2,2,3,2,2,3,2,2,5,2,0,0,0,0,0,0,0,0,2,10391,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,127,2,2,3,2,0,0,0,0,0,0,0,0,7,2,3,11,2,7,3,2,7,13,2,19,7,2,3,7,2,127,3,2,7,7,2,7,0,0,0,0,0,0,0,0,2,2927,2,2,2857,2,2,87977,2,2,7,2,2,76261,2,2,0,2,2,0,2,2,59,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,0,2,0,0,0,0,0,0,0,0,17,2,5,23,2,5,83,2,0,1433,2,5,5,2,5,5,2,17,17,2,0,5,2,1123,0,0,0,0,0,0,0,0,2,47,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,127,2,0,0,0,0,0,0,0,0,2,0,2,2,263,2,2,5,2,2,3,2,2,73,2,2,5,2,2,5,2,2,3,0,0,0,0,0,0,0,0,0,3,2,0,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,13,2,3,3,2,0,0,0,0,0,0,0,0,0,2,13,2,2,20693,2,2,6277,2,2,3,2,2,5,2,2,1231,2,2,307,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime8295384179, by decide +kernel, 2, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295384067, by decide +kernel, 6, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295383947, by decide +kernel, 13, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295383659, by decide +kernel, 12, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295380609, by decide +kernel, 15, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295376289, by decide +kernel, 9, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295359327, by decide +kernel, 19, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295329921, by decide +kernel, 9, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295242107, by decide +kernel, 6, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295184801, by decide +kernel, 27, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295045697, by decide +kernel, 27, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295011911, by decide +kernel, 13, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8294870011, by decide +kernel, 29, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8294849279, by decide +kernel, 29, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8294551763, by decide +kernel, 30, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8294409931, by decide +kernel, 12, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8294036819, by decide +kernel, 31, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8292833827, by decide +kernel, 6, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8289309257, by decide +kernel, 33, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8287360919, by decide +kernel, 31, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8286136043, by decide +kernel, 35, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8280453451, by decide +kernel, 36, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8277071443, by decide +kernel, 30, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8249619011, by decide +kernel, 6, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8232083969, by decide +kernel, 39, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8175569327, by decide +kernel, 2, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8175055099, by decide +kernel, 29, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8174223059, by decide +kernel, 31, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime7981702139, by decide +kernel, 18, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7855212751, by decide +kernel, 43, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime7742074891, by decide +kernel, 43, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime7474158011, by decide +kernel, 18, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7474149649, by decide +kernel, 21, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7160478049, by decide +kernel, 45, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime6846801553, by decide +kernel, 45, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime6145392587, by decide +kernel, 13, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime6145392443, by decide +kernel, 14, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime6145075009, by decide +kernel, 28, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5443984087, by decide +kernel, 44, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5324169167, by decide +kernel, 47, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime3487857259, by decide +kernel, 48, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps11 : List ℕ := [8295384193,8295384049,8295383939,8295383617,8295382651,8295382591,8295377483,8295375721,8295373747,8295355531,8295329963,8295327379,8295012149,8295005387,8294017247,8293578043,8292831259,8291851753,8288678539,8288585803,8280453899,8277903457,8271205699,8231996137,8027415667,5979812687,5317492123,3487857251,2666633017,2663109049]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,59,2,2,71,2,2,5,2,2,5,2,2,283,2,2,5,2,2,5,2,2,7,2,0,0,0,0,0,0,0,0,3,2,91079,3,2,3,7703,2,3,3,2,3,3,2,19,3,2,3,5,2,3,3,2,3,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,31,2,2,3,2,2,0,2,2,13,2,2,31,2,2,3,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13229,2,2,3,2,2,3,2,2,3,2,2,5857,2,0,0,0,0,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,17,2,3,3,2,3,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,13,2,2,7,2,2,53,2,2,113,2,2,113,2,2,5,2,0,0,0,0,0,0,0,0,2,13,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,23,2,7,0,2,0,857,2,11,13,2,691,17,2,81853,13,2,0,7,2,17,23,2,13,0,0,0,0,0,0,0,0,2,0,2,2,131,2,2,11,2,2,7,2,2,52963,2,2,11,2,2,11,2,2,13,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,47,2,0,0,0,0,0,0,0,0,17,2,3,7,2,0,3,2,11,7,2,7,271,2,3,17,2,7,3,2,73,29,2,61,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5147,2,2,3,2,2,3,2,2,3,2,2,5,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,11,2,0,0,0,0,0,0,0,0,19,2,109,0,2,13,7,2,67,0,2,359,13,2,7,19,2,19,19,2,37,61,2,0,0,0,0,0,0,0,0,0,2,11,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,13,2,2,3,2,0,0,0,0,0,0,0,0,2,0,2,2,0,2,2,73,2,2,13,2,2,5,2,2,1181,2,2,41131,2,2,7,2,0,0,0,0,0,0,0,0,31,2,17,61,2,73,7,2,83,0,2,0,17,2,7,0,2,617,439,2,17,139,2,61,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,5689,2,0,0,0,0,0,0,0,0,2,0,2,2,911,2,2,11,2,2,3,2,2,0,2,2,11,2,2,11,2,2,3,2,0,0,0,0,0,0,0,0,3,2,31,3,2,3,5,2,3,3,2,3,3,2,19,3,2,3,11,2,3,3,2,3,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,2,4643,2,2,0,2,2,107,2,2,7,2,2,5,2,2,0,2,2,43,2,2,41,2,0,0,0,0,0,0,0,0,7,2,3,97,2,5,3,2,7,0,2,5,5,2,3,5,2,367,3,2,7,5,2,7,0,0,0,0,0,0,0,0,2,1453,2,2,577,2,2,2857,2,2,7,2,2,31,2,2,103,2,2,809,2,2,16553,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,29,2,2,7,2,2,1453,2,2,0,2,2,13,2,2,5,2,0,0,0,0,0,0,0,0,3,2,5,3,2,3,421,2,3,3,2,3,3,2,5,3,2,3,79,2,3,3,2,3,0,0,0,0,0,0,0,0,2,7,2,2,13,2,2,5,2,2,3,2,2,251,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,0,0,0,0,0,0,0,0,3,2,7,3,2,3,11,2,3,3,2,3,3,2,0,3,2,3,7,2,3,3,2,3,0,0,0,0,0,0,0,0,2,17,2,2,37,2,2,13219,2,2,0,2,2,17,2,2,307,2,2,17,2,2,7,2,0,0,0,0,0,0,0,0,2,113,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,347,2,2,3,2,0,0,0,0,0,0,0,0,19,2,5,42961,2,5,7,2,229,0,2,5,5,2,5,5,2,19,19,2,53,5,2,0,0,0,0,0,0,0,0,0,2,13,2,2,11,2,2,31,2,2,10711,2,2,5,2,2,97,2,2,19,2,2,7,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,2,3,2,2,3,2,2,103,2,0,0,0,0,0,0,0,0,0,2,3,5,2,11,3,2,5,13,2,11,17,2,3,11,2,373,3,2,17,11,2,5,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,227,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,4079,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,5,2,7,73,2,71,5,2,11,5,2,13,0,2,13,19,2,5,7,2,5,23,2,23,0,0,0,0,0,0,0,0,2,163,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,2,0,0,0,0,0,0,0,0,2,17,2,2,211,2,2,5,2,2,5,2,2,17,2,2,5,2,2,5,2,2,0,2,0,0,0,0,0,0,0,0,5,2,7,13,2,29,5,2,11,5,2,0,421,2,17,17,2,5,7,2,5,13,2,15823,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,61,2,2,3,2,2,31,2,2,1049,2,2,7,2,2,3,2,0,0,0,0,0,0,0,0,3,2,17,3,2,3,739,2,3,3,2,3,3,2,13,3,2,3,13127,2,3,3,2,3,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,43,2,2,53,2,2,977,2,2,0,2,2,61,2,2,5,0,0,0,0,0,0,0,0,0,5,2,3,0,2,7,3,2,7,5,2,67,7,2,3,7,2,5,3,2,5,7,2,0,0,0,0,0,0,0,0,0,2,1493,2,2,13,2,2,13,2,2,727,2,2,251,2,2,181,2,2,263,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime8295384193, by decide +kernel, 9, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295384049, by decide +kernel, 9, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295383939, by decide +kernel, 12, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295383617, by decide +kernel, 15, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295382651, by decide +kernel, 17, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295382591, by decide +kernel, 17, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295377483, by decide +kernel, 20, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295375721, by decide +kernel, 15, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295373747, by decide +kernel, 18, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295355531, by decide +kernel, 23, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295329963, by decide +kernel, 24, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295327379, by decide +kernel, 18, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295012149, by decide +kernel, 4, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295005387, by decide +kernel, 20, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8294017247, by decide +kernel, 31, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8293578043, by decide +kernel, 30, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8292831259, by decide +kernel, 18, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8291851753, by decide +kernel, 33, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8288678539, by decide +kernel, 23, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8288585803, by decide +kernel, 26, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8280453899, by decide +kernel, 36, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8277903457, by decide +kernel, 9, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8271205699, by decide +kernel, 37, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8231996137, by decide +kernel, 39, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8027415667, by decide +kernel, 42, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime5979812687, by decide +kernel, 41, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5317492123, by decide +kernel, 47, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime3487857251, by decide +kernel, 48, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime2666633017, by decide +kernel, 15, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime2663109049, by decide +kernel, 33, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps27 : List ℕ := [8295383099,8295380633,8295380083,8295378659,8295373763,8295372881,8295363443,8295359351,8295356767,8295337891,8295187841,8295045721,8294994457,8294363731,8292833249,8291859689,8291717561,8289681377,8288707157,8286156799,8249618899,8136481183,8129432027,8123127071,7981704739,7981702163,7981693801,7918458761,7861517731,7410914633,7206246323,6145388663,5443984111,3487857283,3442092067]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,23,2,2,25349,2,2,47,2,2,3,2,2,13,2,2,263,2,2,23,2,2,3,2,0,0,0,0,0,0,0,0,5,2,29,91079,2,7,5,2,7,5,2,11,7,2,557,7,2,5,40343,2,5,7,2,7,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,53,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,2,43,2,2,29,2,2,11,2,2,11,2,2,41131,2,2,11,2,2,11,2,2,23,2,0,0,0,0,0,0,0,0,43,2,7,5,2,87553,167,2,5,101,2,43331,11,2,11,787,2,1373,5,2,0,56897,2,5,0,0,0,0,0,0,0,0,2,7,2,2,27487,2,2,0,2,2,3,2,2,5,2,2,3989,2,2,7,2,2,3,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13229,2,2,3,2,2,3,2,2,3,2,2,5857,2,0,0,0,0,0,0,0,0,103,2,3,7,2,5,3,2,19,7,2,5,5,2,3,5,2,7,3,2,29,5,2,31,0,0,0,0,0,0,0,0,2,7,2,2,13,2,2,13,2,2,3,2,2,17,2,2,0,2,2,7,2,2,3,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,1021,2,2,0,2,2,17,2,2,29,2,2,17,2,2,5,2,0,0,0,0,0,0,0,0,3,2,5,3,2,3,37,2,3,3,2,3,3,2,5,3,2,3,0,2,3,3,2,3,0,0,0,0,0,0,0,0,2,11,2,2,7,2,2,7,2,2,17,2,2,5,2,2,7,2,2,137,2,2,17,2,0,0,0,0,0,0,0,0,2,7,2,2,691,2,2,5,2,2,5,2,2,11,2,2,5,2,2,5,2,2,4159,2,0,0,0,0,0,0,0,0,11,2,3,109,2,19,3,2,0,11,2,181,37,2,3,0,2,11,3,2,11,67,2,19,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,11,2,0,0,0,0,0,0,0,0,2,11,2,2,23,2,2,5,2,2,3,2,2,41,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,223,2,3,17,2,5,3,2,0,0,2,5,5,2,3,5,2,167,3,2,0,5,2,6173,0,0,0,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,0,2,2,7,2,2,7,2,2,5449,2,2,0,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,0,0,0,0,0,0,0,0,13523,2,419,31,2,19,0,2,61,19,2,173,31,2,31,37,2,14923,37,2,0,1567,2,19,0,0,0,0,0,0,0,0,2,23,2,2,761,2,2,19,2,2,7,2,2,0,2,2,68501,2,2,23,2,2,73,2,0,0,0,0,0,0,0,0,2,7,2,2,17,2,2,5,2,2,3,2,2,23,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,3,2,0,3,2,3,17,2,3,3,2,3,3,2,0,3,2,3,5,2,3,3,2,3,0,0,0,0,0,0,0,0,2,7,2,2,69857,2,2,11,2,2,3,2,2,17,2,2,11,2,2,7,2,2,3,2,0,0,0,0,0,0,0,0,2,7,2,2,11,2,2,23,2,2,3,2,2,5,2,2,409,2,2,7,2,2,3,2,0,0,0,0,0,0,0,0,13,2,0,5,2,11,19,2,5,5441,2,11,0,2,13,11,2,67,5,2,79,11,2,5,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,37,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,13,2,2,7,2,2,7,2,2,43,2,2,5,2,0,0,0,0,0,0,0,0,13,2,37,7,2,17,17,2,17,7,2,7,389,2,13,647,2,7,2879,2,1997,71,2,17,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,47,2,2,3,2,2,421,2,2,23,2,2,13,2,2,3,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1091,2,2,3,2,2,3,2,2,3,2,2,5,2,0,0,0,0,0,0,0,0,0,2,3,5,2,11,3,2,5,19,2,11,0,2,3,11,2,45403,3,2,29,11,2,5,0,0,0,0,0,0,0,0,2,0,2,2,37,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,2,0,0,0,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,11,2,2,193,2,0,0,0,0,0,0,0,0,3,2,11,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,947,2,3,3,2,3,0,0,0,0,0,0,0,0,2,11,2,2,29,2,2,5,2,2,5,2,2,701,2,2,5,2,2,5,2,2,127,2,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,13,2,2,7,2,2,31,2,2,97,2,2,0,2,2,5,2,0,0,0,0,0,0,0,0,2293,2,3,7,2,19,3,2,29,7,2,7,31,2,3,13,2,7,3,2,0,0,2,13,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,131,2,0,0,0,0,0,0,0,0,2,7,2,2,131,2,2,11941,2,2,3,2,2,0,2,2,0,2,2,7,2,2,3,2,0,0,0,0,0,0,0,0,26717,2,3,7,2,163,3,2,14731,7,2,7,281,2,3,31,2,7,3,2,37,0,2,223,0,0,0,0,0,0,0,0,2,11,2,2,157,2,2,5,2,2,5,2,2,0,2,2,5,2,2,5,2,2,23,2,0,0,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,137,2,2,3,2,2,3,2,2,3,2,2,0,2,0,0,0,0,0,0,0,0,7,2,29,17,2,7,11,2,7,11,2,17,7,2,21407,7,2,11,197,2,7,7,2,7,0,0,0,0,0,0,0,0,2,7,2,2,11,2,2,23,2,2,43,2,2,5,2,2,18661,2,2,7,2,2,11,2,0,0,0,0,0,0,0,0,2,11,2,2,29,2,2,223,2,2,3,2,2,5,2,2,15329,2,2,17,2,2,3,0,0,0,0,0,0,0,0,0,3,2,0,3,2,3,107,2,3,3,2,3,3,2,163,3,2,3,0,2,3,3,2,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,3593,2,2,3,2,2,59,2,2,1487,2,2,23,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime8295383099, by decide +kernel, 7, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295380633, by decide +kernel, 15, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295380083, by decide +kernel, 19, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295378659, by decide +kernel, 18, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295373763, by decide +kernel, 18, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295372881, by decide +kernel, 21, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295363443, by decide +kernel, 11, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295359351, by decide +kernel, 19, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295356767, by decide +kernel, 20, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8295337891, by decide +kernel, 24, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295187841, by decide +kernel, 27, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8295045721, by decide +kernel, 27, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8294994457, by decide +kernel, 22, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8294363731, by decide +kernel, 24, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8292833249, by decide +kernel, 15, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8291859689, by decide +kernel, 33, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8291717561, by decide +kernel, 33, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8289681377, by decide +kernel, 34, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8288707157, by decide +kernel, 10, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8286156799, by decide +kernel, 35, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8249618899, by decide +kernel, 12, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime8136481183, by decide +kernel, 38, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8129432027, by decide +kernel, 41, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime8123127071, by decide +kernel, 41, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime7981704739, by decide +kernel, 6, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7981702163, by decide +kernel, 18, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7981693801, by decide +kernel, 21, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7918458761, by decide +kernel, 39, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7861517731, by decide +kernel, 43, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime7410914633, by decide +kernel, 39, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime7206246323, by decide +kernel, 42, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime6145388663, by decide +kernel, 19, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime5443984111, by decide +kernel, 44, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime3487857283, by decide +kernel, 48, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime3442092067, by decide +kernel, 48, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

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
  refine ⟨prime91079,?_,?_,?_⟩
  · exact ⟨8295384179, exact3.mpr (by decide +kernel)⟩
  · exact ⟨8295384193, exact11.mpr (by decide +kernel)⟩
  · exact ⟨8295383099, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example91079
