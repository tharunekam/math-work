import CatalogueKernel
import ThreePrime649529C13

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example649529
open A154258.ThreeOriginals A154258.ThreePrime649529

def root : ℕ := 649529

def ps3 : List ℕ := [421887921811,421887921667,421887921547,421887920243,421887918811,421887916507,421887910729,421887902977,421887867521,421887856609,421887800447,421887583297,421886936729,421881240607,421863743291,421848833671,421848833611,421822125449,421768031903,421620004523,421619865419,421454427403,421454427343,421066501777,420753015649,419737930187,419737912709,419737416191,417080394859,417079420699,409301651663,401209231249,386786650321,383307862463,368571630667,368571630607,335620347547,320883258083,320869159771,157456456793,157456454819,157188543107,56452617761,56452483553]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,79,2,2,61,2,2,17,2,2,3,2,2,11,2,2,17,2,2,2719,2,2,3,2,2,17,2,2,0,0,0,0,649529,2,7,29,2,17,17,2,17,17,2,2609,191,2,41,709,2,29,7,2,43,29,2,17,17,2,7,17,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,139,2,2,17,2,2,19,2,2,281,2,2,19,2,2,5,2,2,5,2,2,0,0,0,0,5,2,167,0,2,0,5,2,0,5,2,19993,138637,2,19,13,2,5,19,2,5,35381,2,13,73,2,5,5,0,0,0,0,2,167,2,2,13,2,2,5,2,2,3,2,2,859,2,2,5,2,2,5,2,2,3,2,2,478129,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,0,0,0,0,17,2,3,5,2,11399,3,2,5,13,2,0,163,2,3,13,2,17,3,2,461,631,2,5,563,2,3,1091,0,0,0,0,2,5,2,2,5,2,2,23,2,2,3,2,2,23,2,2,13,2,2,1217,2,2,3,2,2,5,2,2,0,0,0,0,2,41,2,2,23,2,2,29,2,2,13,2,2,5,2,2,23,2,2,131,2,2,43,2,2,13,2,2,0,0,0,0,3,2,23,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,23,3,0,0,0,0,2,19,2,2,0,2,2,5,2,2,5,2,2,19,2,2,5,2,2,5,2,2,0,2,2,811,2,2,0,0,0,0,2,15161,2,2,13,2,2,11,2,2,11,2,2,23,2,2,11,2,2,11,2,2,22189,2,2,79,2,2,0,0,0,0,181,2,3,31469,2,5,3,2,4801,9643,2,5,5,2,3,5,2,241,3,2,170239,5,2,163,5,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,569,2,2,3,2,2,3,2,2,3,2,2,71,2,2,3,2,2,0,0,0,0,2,0,2,2,43,2,2,29,2,2,3,2,2,13,2,2,31,2,2,109,2,2,3,2,2,13,2,2,0,0,0,0,17,2,3,5,2,29,3,2,5,7933,2,43,19,2,3,17,2,17,3,2,19,5099,2,5,373,2,3,0,0,0,0,0,2,13,2,2,269,2,2,0,2,2,7,2,2,11,2,2,0,2,2,43,2,2,34351,2,2,853,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,59,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,67,2,271,11,2,0,13,2,196549,0,2,0,3299,2,0,6569,2,13,13,2,13,13,2,11,239,2,151,491,0,0,0,0,2,17,2,2,29,2,2,0,2,2,213929,2,2,11,2,2,1123,2,2,17,2,2,0,2,2,167,2,2,0,0,0,0,2,19,2,2,25643,2,2,13913,2,2,3,2,2,19,2,2,683,2,2,19,2,2,3,2,2,0,2,2,0,0,0,0,3,2,17,3,2,3,5,2,3,3,2,3,3,2,19,3,2,3,19,2,3,3,2,3,3,2,5,3,0,0,0,0,2,5,2,2,5,2,2,29,2,2,3,2,2,109,2,2,53,2,2,0,2,2,3,2,2,5,2,2,0,0,0,0,2,0,2,2,19,2,2,5,2,2,3,2,2,101,2,2,5,2,2,5,2,2,3,2,2,508643,2,2,0,0,0,0,5,2,541,47,2,383297,5,2,7043,5,2,109,0,2,17,17,2,5,17,2,5,0,2,73,226601,2,5,5,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,41,2,2,95063,2,2,47,2,2,7,2,2,5,2,2,37,2,2,37,2,2,0,2,2,143537,2,2,0,0,0,0,127,2,5,41,2,5,29387,2,228451,19,2,5,5,2,5,5,2,67,443,2,17,5,2,19,5,2,0,19,0,0,0,0,2,19,2,2,17,2,2,29,2,2,3,2,2,5,2,2,691,2,2,19,2,2,3,2,2,73,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,0,0,0,0,5,2,3,6781,2,17,3,2,17,5,2,2239,4597,2,3,1453,2,5,3,2,5,2801,2,17,17,2,3,5,0,0,0,0,2,13,2,2,71,2,2,11,2,2,3,2,2,1453,2,2,11,2,2,11,2,2,3,2,2,109,2,2,0,0,0,0,2,5,2,2,5,2,2,13,2,2,7,2,2,13397,2,2,17,2,2,1087,2,2,5,2,2,5,2,2,0,0,0,0,3,2,19,3,2,3,29,2,3,3,2,3,3,2,17,3,2,3,17,2,3,3,2,3,3,2,0,3,0,0,0,0,2,13,2,2,23,2,2,17,2,2,0,2,2,83,2,2,17,2,2,47,2,2,41,2,2,17,2,2,0,0,0,0,2,0,2,2,0,2,2,17,2,2,29,2,2,5,2,2,13,2,2,151,2,2,13,2,2,17,2,2,0,0,0,0,13,2,3,11,2,17,3,2,17,17,2,13,389029,2,3,0,2,29,3,2,47,29,2,11,13,2,3,13,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,19,2,2,17,2,2,139,2,2,3,2,2,11,2,2,191,2,2,13,2,2,3,2,2,466859,2,2,0,0,0,0,19,2,3,11,2,2027,3,2,0,1013,2,83,0,2,3,19,2,13,3,2,13,13,2,11,383,2,3,0,0,0,0,0,2,0,2,2,0,2,2,163,2,2,31,2,2,59,2,2,31,2,2,13,2,2,41,2,2,127,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,13,2,5,29,2,5,2287,2,0,71,2,5,5,2,5,5,2,17,7,2,4073,5,2,18311,5,2,7,13,0,0,0,0,2,228577,2,2,157,2,2,5,2,2,5,2,2,587,2,2,5,2,2,5,2,2,107053,2,2,1627,2,2,0,0,0,0,2,13,2,2,263,2,2,5,2,2,3,2,2,73,2,2,5,2,2,5,2,2,3,2,2,53,2,2,0,0,0,0,3,2,0,3,2,3,41,2,3,3,2,3,3,2,0,3,2,3,245671,2,3,3,2,3,3,2,41,3,0,0,0,0,2,19,2,2,13,2,2,13,2,2,3,2,2,5,2,2,503,2,2,19,2,2,3,2,2,11329,2,2,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,1447,2,2,9377,2,2,288979,2,2,3,2,2,5,2,2,0,0,0,0,167,2,7,5,2,43,28979,2,5,67,2,1973,607,2,1999,41,2,229,5,2,0,41,2,5,0,2,7,149,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,0,0,0,0,2,0,2,2,0,2,2,5,2,2,5,2,2,443,2,2,5,2,2,5,2,2,523,2,2,83,2,2,0,0,0,0,11,2,19,77263,2,13,11,2,0,11,2,109,13,2,17,17,2,11,17,2,11,41959,2,83,5119,2,11,11,0,0,0,0,2,5,2,2,5,2,2,263,2,2,3,2,2,2003,2,2,157,2,2,193,2,2,3,2,2,5,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1583,2,2,3,2,2,3,2,2,3,2,2,67,2,2,3,2,0,0,0,0,0,929,2,3,137,2,128993,3,2,47,0,2,251,0,2,3,223,2,73,3,2,47,911,2,64613,47,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime421887921811, by decide +kernel, 6, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887921667, by decide +kernel, 6, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887921547, by decide +kernel, 13, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887920243, by decide +kernel, 17, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887918811, by decide +kernel, 6, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887916507, by decide +kernel, 19, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887910729, by decide +kernel, 21, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887902977, by decide +kernel, 21, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887867521, by decide +kernel, 9, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887856609, by decide +kernel, 21, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887800447, by decide +kernel, 26, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887583297, by decide +kernel, 27, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421886936729, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421881240607, by decide +kernel, 19, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421863743291, by decide +kernel, 37, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421848833671, by decide +kernel, 38, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421848833611, by decide +kernel, 38, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421822125449, by decide +kernel, 39, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421768031903, by decide +kernel, 25, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421620004523, by decide +kernel, 42, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421619865419, by decide +kernel, 42, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421454427403, by decide +kernel, 43, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421454427343, by decide +kernel, 43, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421066501777, by decide +kernel, 27, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime420753015649, by decide +kernel, 45, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime419737930187, by decide +kernel, 13, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419737912709, by decide +kernel, 22, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419737416191, by decide +kernel, 29, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime417080394859, by decide +kernel, 48, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime417079420699, by decide +kernel, 48, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime409301651663, by decide +kernel, 50, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime401209231249, by decide +kernel, 51, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime386786650321, by decide +kernel, 51, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime383307862463, by decide +kernel, 23, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime368571630667, by decide +kernel, 53, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime368571630607, by decide +kernel, 53, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime335620347547, by decide +kernel, 54, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime320883258083, by decide +kernel, 30, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime320869159771, by decide +kernel, 36, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime157456456793, by decide +kernel, 15, 29, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime157456454819, by decide +kernel, 18, 29, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime157188543107, by decide +kernel, 42, 29, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime56452617761, by decide +kernel, 57, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime56452483553, by decide +kernel, 57, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps11 : List ℕ := [421887920693,421887920191,421887919267,421887918217,421887915083,421887913787,421887900883,421887892039,421887875483,421887846763,421887549697,421887428359,421886575519,421886574427,421885370833,421885368859,421872991499,421870394723,421848812947,421842156017,421842154043,421785215597,421767985543,421620007531,420798783907,419737855403,418910029723,416255646649,415991256931,411959188379,407151660793,407136731051,407088415417,388936269653,383205556973,350356611029,320884089521,320883893713,320880565553,319749186961,56452625249,56138946169,41716365241]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,7,2,2,5039,2,2,5,2,2,5,2,2,97,2,2,5,2,2,5,2,2,71,2,2,7,2,2,0,0,0,0,3,2,649529,3,2,3,7789,2,3,3,2,3,3,2,131,3,2,3,5,2,3,3,2,3,3,2,14591,3,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,79,2,2,12071,2,2,367,2,2,3,2,2,5,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,3,2,5,3,2,3,13,2,3,3,2,3,3,2,5,3,2,3,13,2,3,3,2,3,3,2,5119,3,0,0,0,0,2,5,2,2,5,2,2,139,2,2,17,2,2,19,2,2,281,2,2,19,2,2,5,2,2,5,2,2,0,0,0,0,2,167,2,2,13,2,2,5,2,2,3,2,2,859,2,2,5,2,2,5,2,2,3,2,2,478129,2,2,0,0,0,0,29,2,17,13,2,97,13,2,11,277,2,29,17,2,29,96331,2,13,11,2,13,13,2,947,29,2,27487,29,0,0,0,0,2,13,2,2,193,2,2,11,2,2,11,2,2,0,2,2,11,2,2,11,2,2,29,2,2,41,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,149,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,7,2,3,19,2,7,3,2,7,0,2,19,7,2,3,7,2,17,3,2,7,7,2,7,7,2,3,31,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,71,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,0,0,0,0,189599,2,181,7,2,49223,2999,2,0,7,2,7,408217,2,308293,0,2,7,0,2,157,113,2,258977,0,2,0,7,0,0,0,0,2,11,2,2,2999,2,2,97,2,2,3,2,2,5,2,2,1129,2,2,157,2,2,3,2,2,11,2,2,0,0,0,0,2,7,2,2,0,2,2,19,2,2,23,2,2,5,2,2,13,2,2,7,2,2,13,2,2,7,2,2,0,0,0,0,0,2,17,7,2,19,997,2,129287,7,2,7,17,2,26699,0,2,7,0,2,17,95339,2,19,37,2,79,7,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,661,2,2,3,2,2,0,0,0,0,2,0,2,2,43,2,2,11,2,2,3,2,2,43,2,2,11,2,2,11,2,2,3,2,2,19,2,2,0,0,0,0,3,2,67,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,11,2,3,3,2,3,3,2,5,3,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,107,2,2,3,2,2,0,0,0,0,2,47,2,2,53,2,2,0,2,2,29,2,2,5,2,2,43,2,2,3089,2,2,601,2,2,29,2,2,0,0,0,0,0,2,3,2833,2,5,3,2,29,37,2,5,5,2,3,5,2,0,3,2,19,5,2,691,5,2,3,43,0,0,0,0,2,19,2,2,0,2,2,1201,2,2,79,2,2,19,2,2,443,2,2,19,2,2,0,2,2,47,2,2,0,0,0,0,2,5,2,2,5,2,2,107,2,2,17,2,2,0,2,2,453217,2,2,0,2,2,5,2,2,5,2,2,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,223,2,3,3,2,3,3,2,0,3,0,0,0,0,2,67,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,673,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,0,0,0,0,3,2,127,3,2,3,11,2,3,3,2,3,3,2,54907,3,2,3,4517,2,3,3,2,3,3,2,11,3,0,0,0,0,2,7,2,2,0,2,2,0,2,2,23,2,2,17,2,2,450391,2,2,7,2,2,14461,2,2,7,2,2,0,0,0,0,2,13,2,2,167,2,2,79,2,2,3,2,2,631,2,2,56209,2,2,211,2,2,3,2,2,236077,2,2,0,0,0,0,29,2,5,7,2,5,61,2,317,7,2,5,5,2,5,5,2,7,787,2,61,5,2,0,5,2,0,7,0,0,0,0,2,7,2,2,11,2,2,13,2,2,414061,2,2,5,2,2,349,2,2,7,2,2,11,2,2,7,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,151,2,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,2,0,0,0,0,0,2,3,5,2,11,3,2,5,19,2,11,17,2,3,11,2,13,3,2,13,11,2,5,0,2,3,19,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,0,0,0,0,5,2,13,47,2,43,5,2,11,5,2,499,23,2,450767,29,2,5,11,2,5,79,2,29,0,2,5,5,0,0,0,0,2,67,2,2,47,2,2,11,2,2,3,2,2,0,2,2,11,2,2,11,2,2,3,2,2,0,2,2,0,0,0,0,2,17,2,2,25367,2,2,5,2,2,5,2,2,17,2,2,5,2,2,5,2,2,37,2,2,3181,2,2,0,0,0,0,5,2,19,0,2,23,5,2,11,5,2,181,19,2,17,17,2,5,11,2,5,0,2,0,15401,2,5,5,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11593,2,2,3,2,2,5,2,2,0,0,0,0,3,2,13,3,2,3,569,2,3,3,2,3,3,2,53,3,2,3,109,2,3,3,2,3,3,2,0,3,0,0,0,0,2,3,2,2,3,2,2,3,2,2,113,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,13,2,2,29,2,2,19,2,2,0,2,2,7,2,2,5,2,2,5,2,2,0,0,0,0,5,2,3,19,2,55799,3,2,37,5,2,19,71,2,3,17,2,5,3,2,5,19,2,71,19069,2,3,5,0,0,0,0,2,7,2,2,93001,2,2,12763,2,2,1069,2,2,383,2,2,281,2,2,7,2,2,0,2,2,7,2,2,0,0,0,0,2,7,2,2,45439,2,2,11,2,2,11,2,2,62701,2,2,11,2,2,7,2,2,59,2,2,7,2,2,0,0,0,0,3,2,167,3,2,3,811,2,3,3,2,3,3,2,29,3,2,3,11,2,3,3,2,3,3,2,139,3,0,0,0,0,2,271771,2,2,17903,2,2,137,2,2,3,2,2,0,2,2,29,2,2,257,2,2,3,2,2,0,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,79,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,3,2,11,3,2,3,73,2,3,3,2,3,3,2,11,3,2,3,5,2,3,3,2,3,3,2,43,3,0,0,0,0,2,47,2,2,127,2,2,19,2,2,37,2,2,15161,2,2,107,2,2,313,2,2,53,2,2,19,2,2,0,0,0,0,2,11,2,2,29,2,2,19,2,2,3,2,2,5,2,2,193,2,2,8971,2,2,3,2,2,11,2,0,0,0,0,0,2069,2,929,5,2,997,0,2,5,47,2,37,23,2,67,5779,2,163,5,2,0,87833,2,5,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime421887920693, by decide +kernel, 4, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887920191, by decide +kernel, 17, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887919267, by decide +kernel, 18, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887918217, by decide +kernel, 15, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887915083, by decide +kernel, 20, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887913787, by decide +kernel, 12, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887900883, by decide +kernel, 13, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887892039, by decide +kernel, 23, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887875483, by decide +kernel, 24, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887846763, by decide +kernel, 25, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887549697, by decide +kernel, 10, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887428359, by decide +kernel, 26, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421886575519, by decide +kernel, 31, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421886574427, by decide +kernel, 31, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421885370833, by decide +kernel, 15, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421885368859, by decide +kernel, 18, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421872991499, by decide +kernel, 36, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421870394723, by decide +kernel, 24, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421848812947, by decide +kernel, 38, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421842156017, by decide +kernel, 15, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421842154043, by decide +kernel, 18, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421785215597, by decide +kernel, 40, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421767985543, by decide +kernel, 26, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421620007531, by decide +kernel, 42, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime420798783907, by decide +kernel, 42, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime419737855403, by decide +kernel, 25, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime418910029723, by decide +kernel, 47, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime416255646649, by decide +kernel, 33, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime415991256931, by decide +kernel, 42, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime411959188379, by decide +kernel, 49, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime407151660793, by decide +kernel, 15, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime407136731051, by decide +kernel, 36, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime407088415417, by decide +kernel, 39, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime388936269653, by decide +kernel, 52, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime383205556973, by decide +kernel, 40, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime350356611029, by decide +kernel, 52, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime320884089521, by decide +kernel, 15, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime320883893713, by decide +kernel, 27, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime320880565553, by decide +kernel, 33, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime319749186961, by decide +kernel, 45, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime56452625249, by decide +kernel, 57, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime56138946169, by decide +kernel, 57, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime41716365241, by decide +kernel, 57, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps27 : List ℕ := [421887921863,421887921487,421887921419,421887919283,421887918233,421887917683,421887910481,421887779129,421887725449,421887725009,421887545587,421886936753,421885370849,421884397289,421878694339,421842156643,421842156499,421768106939,421574239763,421454427367,420752044529,420051589229,419737930441,419737930439,419737612633,419713772627,419304436007,414109178663,409301652839,409181837927,407151660809,407151465001,401522902873,401209231273,368451815779,335620350587,320884090147,320884090139,316076563171,282304059419,243724028699]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,2,2,2789,2,2,7949,2,2,3,2,2,67,2,2,13,2,2,101,2,2,3,2,2,1163,2,2,0,0,0,0,5,2,53,649529,2,11,5,2,169709,5,2,11,139,2,2399,11,2,5,13681,2,5,11,2,6047,131357,2,5,5,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,0,0,0,0,2,787,2,2,1663,2,2,11,2,2,7,2,2,797,2,2,11,2,2,11,2,2,0,2,2,263,2,2,0,0,0,0,787,2,11,5,2,23,0,2,5,79,2,19,11,2,11,23,2,173,5,2,499,19,2,5,11,2,0,1789,0,0,0,0,2,11,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,0,2,2,3,2,2,11,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,7,2,3,17,2,5,3,2,7,291559,2,5,5,2,3,5,2,41,3,2,7,5,2,7,5,2,3,67,0,0,0,0,2,17,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,17,2,2,3,2,2,19,2,2,0,0,0,0,2,5,2,2,5,2,2,13,2,2,7,2,2,17,2,2,571,2,2,17,2,2,5,2,2,5,2,2,0,0,0,0,3,2,5,3,2,3,107,2,3,3,2,3,3,2,5,3,2,3,0,2,3,3,2,3,3,2,107,3,0,0,0,0,2,11,2,2,17,2,2,53,2,2,17,2,2,5,2,2,2473,2,2,1129,2,2,17,2,2,11,2,2,0,0,0,0,2,0,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,977,2,2,396181,2,2,0,0,0,0,11,2,3,181,2,36131,3,2,0,11,2,797,0,2,3,0,2,11,3,2,11,3767,2,179,0,2,3,11,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,11,2,2,13,2,2,5,2,2,3,2,2,23,2,2,5,2,2,5,2,2,3,2,2,11,2,2,0,0,0,0,0,2,3,17,2,5,3,2,36389,53,2,5,5,2,3,5,2,31387,3,2,0,5,2,17467,5,2,3,83,0,0,0,0,2,0,2,2,460771,2,2,1427,2,2,47,2,2,0,2,2,107,2,2,211,2,2,34807,2,2,643,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,46877,2,2,3,2,2,0,0,0,0,61,2,7,67,2,401,0,2,29,461,2,19697,53,2,0,54421,2,53,7,2,71,251,2,256877,1129,2,7,61,0,0,0,0,2,2689,2,2,479,2,2,461,2,2,29,2,2,29,2,2,2699,2,2,131861,2,2,73,2,2,29,2,2,0,0,0,0,2,11,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,11,2,2,0,0,0,0,3,2,372473,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,13,3,0,0,0,0,2,17,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,2,2,39521,2,2,0,0,0,0,2,43,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,31,2,2,3,2,2,610741,2,2,0,0,0,0,0,2,7,5,2,11,0,2,5,389,2,11,43,2,83,11,2,43,5,2,137,11,2,5,0,2,7,563,0,0,0,0,2,3,2,2,3,2,2,3,2,2,43,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,0,0,0,0,2,5,2,2,5,2,2,83,2,2,6329,2,2,59,2,2,13,2,2,311,2,2,5,2,2,5,2,2,0,0,0,0,7,2,13,127,2,7,17,2,7,17,2,59,7,2,229981,7,2,6449,311,2,7,7,2,7,7,2,17,17,0,0,0,0,2,5,2,2,5,2,2,23,2,2,3,2,2,23,2,2,41,2,2,41,2,2,3,2,2,5,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,12517,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,0,2,3,5,2,11,3,2,5,16061,2,11,757,2,3,11,2,79,3,2,79147,11,2,5,113,2,3,5939,0,0,0,0,2,349,2,2,599,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,2,2,11411,2,2,0,0,0,0,2,50767,2,2,0,2,2,11,2,2,11,2,2,37,2,2,11,2,2,11,2,2,29,2,2,18539,2,2,0,0,0,0,3,2,11,3,2,3,5,2,3,3,2,3,3,2,11,3,2,3,61,2,3,3,2,3,3,2,5,3,0,0,0,0,2,11,2,2,37,2,2,5,2,2,5,2,2,43,2,2,5,2,2,5,2,2,0,2,2,11,2,2,0,0,0,0,2,5,2,2,5,2,2,29,2,2,149,2,2,191,2,2,0,2,2,33311,2,2,5,2,2,5,2,2,0,0,0,0,7,2,3,13,2,7,3,2,7,79,2,193,7,2,3,7,2,13,3,2,7,7,2,7,7,2,3,61,0,0,0,0,2,3,2,2,3,2,2,3,2,2,83,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,0,0,0,0,2,62687,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,26683,2,2,3,2,2,25537,2,2,0,0,0,0,7,2,3,19,2,7,3,2,7,59,2,19,7,2,3,7,2,26683,3,2,7,7,2,7,7,2,3,599,0,0,0,0,2,11,2,2,0,2,2,5,2,2,5,2,2,839,2,2,5,2,2,5,2,2,0,2,2,11,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,83,2,2,3,2,2,3,2,2,3,2,2,71,2,2,3,2,2,0,0,0,0,11,2,43,13,2,173,11,2,3389,11,2,17,1997,2,0,121921,2,11,13,2,11,13,2,773,333737,2,11,11,0,0,0,0,2,17,2,2,7,2,2,7,2,2,0,2,2,5,2,2,7,2,2,13,2,2,11,2,2,19,2,2,0,0,0,0,2,11,2,2,621611,2,2,823,2,2,3,2,2,5,2,2,191,2,2,17,2,2,3,2,2,11,2,2,0,0,0,0,3,2,22193,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,647,2,3,3,2,3,3,2,0,3,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,61,2,2,29,2,2,41,2,2,3,2,2,5,2,2,0,0,0,0,2,0,2,2,6983,2,2,283,2,2,3,2,2,29,2,2,43,2,2,0,2,2,3,2,2,29,2,2,0,0,0,0,57847,2,5,167,2,5,67,2,7507,0,2,5,5,2,5,5,2,37,47,2,0,5,2,103,5,2,47,43,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,0,0,0,0,2,11,2,2,73,2,2,853,2,2,7,2,2,5,2,2,59,2,2,0,2,2,163,2,2,11,2,2,0,0,0,0,5,2,0,11,2,23,5,2,61,5,2,17,227,2,151,23,2,5,61,2,5,17,2,11,0,2,5,5,0,0,0,0,2,0,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,2,2,0,2,2,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,5,2,3,929,2,7,3,2,7,5,2,11,7,2,3,7,2,5,3,2,5,7,2,7,7,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime421887921863, by decide +kernel, 2, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887921487, by decide +kernel, 14, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887921419, by decide +kernel, 6, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887919283, by decide +kernel, 18, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887918233, by decide +kernel, 15, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887917683, by decide +kernel, 19, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421887910481, by decide +kernel, 21, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887779129, by decide +kernel, 15, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887725449, by decide +kernel, 27, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887725009, by decide +kernel, 27, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421887545587, by decide +kernel, 19, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421886936753, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421885370849, by decide +kernel, 15, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421884397289, by decide +kernel, 33, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421878694339, by decide +kernel, 35, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421842156643, by decide +kernel, 38, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421842156499, by decide +kernel, 12, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421768106939, by decide +kernel, 7, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime421574239763, by decide +kernel, 18, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime421454427367, by decide +kernel, 43, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime420752044529, by decide +kernel, 45, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime420051589229, by decide +kernel, 46, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419737930441, by decide +kernel, 4, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419737930439, by decide +kernel, 5, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419737612633, by decide +kernel, 28, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419713772627, by decide +kernel, 37, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime419304436007, by decide +kernel, 43, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime414109178663, by decide +kernel, 49, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime409301652839, by decide +kernel, 50, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime409181837927, by decide +kernel, 50, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime407151660809, by decide +kernel, 15, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime407151465001, by decide +kernel, 27, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime401522902873, by decide +kernel, 51, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime401209231273, by decide +kernel, 51, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime368451815779, by decide +kernel, 53, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime335620350587, by decide +kernel, 54, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime320884090147, by decide +kernel, 54, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime320884090139, by decide +kernel, 6, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime316076563171, by decide +kernel, 48, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime282304059419, by decide +kernel, 55, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime243724028699, by decide +kernel, 55, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩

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
  refine ⟨prime649529,?_,?_,?_⟩
  · exact ⟨421887921811, exact3.mpr (by decide +kernel)⟩
  · exact ⟨421887920693, exact11.mpr (by decide +kernel)⟩
  · exact ⟨421887921863, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example649529
