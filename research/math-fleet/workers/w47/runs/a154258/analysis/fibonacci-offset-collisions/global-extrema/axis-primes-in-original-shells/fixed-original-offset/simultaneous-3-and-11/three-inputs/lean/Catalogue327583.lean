import CatalogueKernel
import ThreePrime327583C12

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example327583
open A154258.ThreeOriginals A154258.ThreePrime327583

def root : ℕ := 327583

def ps3 : List ℕ := [107310621689,107310620503,107310620359,107310617647,107310610921,107310592079,107310249737,107310174767,107310128399,107309647579,107308815683,107303944603,107301394423,107286464011,107271161623,107247375881,107190731951,107190685583,107166649159,107145041747,107042707571,106996942337,106757312539,106609192423,106489395659,105474308833,105354495073,105160629481,105151403003,105121542299,101681871259,99525202787,92574360833,86945610793,86631931297,68730591079,68730586987,68565011027,20729371099,6306790163,6306743803]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,7,2,2,91631,2,2,5,2,2,3,2,2,31,2,2,5,2,2,5,2,2,3,2,2,7,2,0,0,0,0,0,327583,2,41,5,2,17,17,2,5,13,2,23059,194371,2,41,13,2,97,5,2,8017,11423,2,5,17,2,17,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,1627,2,2,17,2,2,661,2,2,13,2,2,13,2,2,1667,2,2,121039,2,2,7,2,2,13,2,0,0,0,0,0,1627,2,5,7,2,5,1091,2,199,7,2,5,5,2,5,5,2,7,71,2,67,5,2,0,5,2,0,0,0,0,0,0,2,5,2,2,5,2,2,97,2,2,3,2,2,239,2,2,14251,2,2,47279,2,2,3,2,2,5,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,191,2,2,3,2,0,0,0,0,0,17,2,3,953,2,0,3,2,11,241,2,25229,7477,2,3,17,2,17,3,2,0,71,2,211,19,2,3,0,0,0,0,0,2,953,2,2,202361,2,2,11,2,2,3,2,2,0,2,2,11,2,2,11,2,2,3,2,2,83,2,0,0,0,0,0,2,41,2,2,45077,2,2,43,2,2,9419,2,2,37,2,2,149,2,2,197,2,2,7,2,2,0,2,0,0,0,0,0,3,2,45077,3,2,3,41,2,3,3,2,3,3,2,0,3,2,3,11,2,3,3,2,3,3,2,41,0,0,0,0,0,2,5,2,2,5,2,2,0,2,2,23,2,2,61,2,2,0,2,2,89,2,2,5,2,2,5,2,0,0,0,0,0,2,29,2,2,11,2,2,0,2,2,103,2,2,5,2,2,37,2,2,37,2,2,11,2,2,227,2,0,0,0,0,0,809,2,3,7,2,19,3,2,31,7,2,7,131,2,3,593,2,7,3,2,101,419,2,19,0,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,6571,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,2,7,2,2,821,2,2,23,2,2,3,2,2,5,2,2,7559,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,17,2,3,7,2,23,3,2,13,7,2,7,37,2,3,17,2,7,3,2,863,0,2,313739,29,2,3,0,0,0,0,0,2,128321,2,2,0,2,2,5,2,2,5,2,2,1499,2,2,5,2,2,5,2,2,21977,2,2,0,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,37,2,2,3,2,0,0,0,0,0,5,2,73,0,2,19,5,2,11,5,2,233,37,2,7,121321,2,5,11,2,5,43,2,19,233,2,5,0,0,0,0,0,2,7,2,2,4621,2,2,5,2,2,5,2,2,13,2,2,5,2,2,5,2,2,127399,2,2,7,2,0,0,0,0,0,2,59069,2,2,113,2,2,0,2,2,3,2,2,5,2,2,733,2,2,78341,2,2,3,2,2,13,2,0,0,0,0,0,3,2,5,3,2,3,116359,2,3,3,2,3,3,2,5,3,2,3,37,2,3,3,2,3,3,2,0,0,0,0,0,0,2,13,2,2,232751,2,2,113,2,2,3,2,2,0,2,2,4129,2,2,0,2,2,3,2,2,263,2,0,0,0,0,0,2,5,2,2,5,2,2,18217,2,2,3,2,2,0,2,2,571,2,2,0,2,2,3,2,2,5,2,0,0,0,0,0,17,2,5,137,2,5,7,2,19,61,2,5,5,2,5,5,2,17,17,2,509,5,2,229,5,2,19,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,167,2,2,3,2,0,0,0,0,0,2,41,2,2,67,2,2,73,2,2,1973,2,2,31,2,2,12227,2,2,373,2,2,937,2,2,37,2,0,0,0,0,0,11,2,17,41,2,29399,11,2,53,11,2,31,17,2,0,31,2,11,701,2,11,23,2,23,23,2,11,0,0,0,0,0,2,7,2,2,17,2,2,23,2,2,3,2,2,23,2,2,43,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,29,2,2,3,2,2,3,2,2,3,2,2,102181,2,2,3,2,0,0,0,0,0,13,2,3,7,2,5,3,2,17,7,2,5,5,2,3,5,2,7,3,2,48337,5,2,17,5,2,3,0,0,0,0,0,2,7,2,2,11,2,2,29,2,2,3,2,2,5,2,2,83,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,2,0,2,2,127,2,2,17,2,2,23,2,2,421,2,2,17,2,2,1423,2,2,0,2,2,17,2,0,0,0,0,0,3,2,7,3,2,3,137,2,3,3,2,3,3,2,17,3,2,3,5,2,3,3,2,3,3,2,7,0,0,0,0,0,2,53,2,2,0,2,2,17,2,2,8623,2,2,5,2,2,17,2,2,0,2,2,7,2,2,17,2,0,0,0,0,0,2,7,2,2,89,2,2,17,2,2,79,2,2,0,2,2,17,2,2,7,2,2,0,2,2,7,2,0,0,0,0,0,5,2,3,0,2,17,3,2,11,5,2,3319,199,2,3,150847,2,5,3,2,5,1879,2,17,17,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,149,2,2,3,2,0,0,0,0,0,2,0,2,2,17,2,2,5,2,2,3,2,2,773,2,2,5,2,2,5,2,2,3,2,2,0,2,0,0,0,0,0,5,2,3,0,2,43,3,2,11,5,2,541,41257,2,3,29,2,5,3,2,5,23,2,23,23,2,3,0,0,0,0,0,2,20029,2,2,10837,2,2,251533,2,2,16649,2,2,5,2,2,6869,2,2,0,2,2,7,2,2,313,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,17,2,242119,23917,2,401,19,2,19,263,2,5519,227893,2,17,17,2,17,17,2,271,0,2,197,19,2,19,0,0,0,0,0,2,5,2,2,5,2,2,0,2,2,29,2,2,29,2,2,13,2,2,0,2,2,5,2,2,5,2,0,0,0,0,0,2,5,2,2,5,2,2,3407,2,2,3,2,2,61,2,2,53,2,2,7,2,2,3,2,2,5,2,0,0,0,0,0,3,2,349,3,2,3,5,2,3,3,2,3,3,2,13,3,2,3,5737,2,3,3,2,3,3,2,5,0,0,0,0,0,2,7,2,2,2287,2,2,607,2,2,3,2,2,421,2,2,0,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,2,7,2,2,4297,2,2,11,2,2,3,2,2,13,2,2,11,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,13,2,3779,0,2,19,43,2,11,19,2,13,5101,2,13,41,2,4751,11,2,0,41,2,19,13,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,0,0,0,0,0,0,2,5,2,2,5,2,2,439,2,2,1171,2,2,59,2,2,167663,2,2,1039,2,2,5,2,2,5,0,0,0,0,0,0,17,2,11,5,2,23,113,2,5,7,2,7,11,2,11,17,2,7,5,2,0,67,2,5,11,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime107310621689, by decide +kernel, 9, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310620503, by decide +kernel, 13, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310620359, by decide +kernel, 14, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310617647, by decide +kernel, 19, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310610921, by decide +kernel, 21, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310592079, by decide +kernel, 23, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310249737, by decide +kernel, 10, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310174767, by decide +kernel, 25, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310128399, by decide +kernel, 26, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107309647579, by decide +kernel, 12, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107308815683, by decide +kernel, 30, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107303944603, by decide +kernel, 13, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107301394423, by decide +kernel, 35, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107286464011, by decide +kernel, 37, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107271161623, by decide +kernel, 38, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107247375881, by decide +kernel, 39, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107190731951, by decide +kernel, 25, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107190685583, by decide +kernel, 26, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107166649159, by decide +kernel, 37, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107145041747, by decide +kernel, 41, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107042707571, by decide +kernel, 42, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106996942337, by decide +kernel, 9, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106757312539, by decide +kernel, 43, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime106609192423, by decide +kernel, 44, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime106489395659, by decide +kernel, 18, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime105474308833, by decide +kernel, 46, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime105354495073, by decide +kernel, 45, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime105160629481, by decide +kernel, 16, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime105151403003, by decide +kernel, 35, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime105121542299, by decide +kernel, 38, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime101681871259, by decide +kernel, 6, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime99525202787, by decide +kernel, 49, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime92574360833, by decide +kernel, 15, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86945610793, by decide +kernel, 51, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86631931297, by decide +kernel, 51, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime68730591079, by decide +kernel, 11, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime68730586987, by decide +kernel, 19, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime68565011027, by decide +kernel, 41, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime20729371099, by decide +kernel, 54, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime6306790163, by decide +kernel, 6, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime6306743803, by decide +kernel, 24, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps11 : List ℕ := [107310621289,107310620299,107310619147,107310592087,107310572507,107310567467,107310526139,107310433403,107310249797,107308443527,107307096881,107304918949,107304898277,107298241957,107261332097,107247372889,107229895153,107208287741,107190805387,107042704579,106933696393,106729028083,106602536111,106489395667,105154927589,101678346697,101413956979,94724332139,86944636657,74359341737,68730590189,21043050187,6243544193]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,2,2,5,2,2,113,2,2,19,2,2,71,2,2,61,2,2,13,2,2,5,2,2,5,2,0,0,0,0,0,3,2,327583,3,2,3,13,2,3,3,2,3,3,2,43,3,2,3,13,2,3,3,2,3,3,2,43,0,0,0,0,0,2,197,2,2,953,2,2,4651,2,2,3,2,2,0,2,2,29,2,2,353,2,2,3,2,2,67,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13537,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,0,0,0,0,0,3,2,1627,3,2,3,11,2,3,3,2,3,3,2,17,3,2,3,17,2,3,3,2,3,3,2,11,0,0,0,0,0,2,1627,2,2,17,2,2,661,2,2,13,2,2,13,2,2,1667,2,2,121039,2,2,7,2,2,13,2,0,0,0,0,0,2,5,2,2,5,2,2,97,2,2,3,2,2,239,2,2,14251,2,2,47279,2,2,3,2,2,5,2,0,0,0,0,0,5,2,17,59,2,71,5,2,43,5,2,314407,17,2,7,157,2,5,331,2,5,317,2,241771,569,2,5,0,0,0,0,0,2,59,2,2,11,2,2,167,2,2,239,2,2,5,2,2,89,2,2,199,2,2,7,2,2,41,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,47,2,2,3,2,0,0,0,0,0,5,2,3,83,2,13,3,2,61,5,2,0,13,2,3,17,2,5,3,2,5,1951,2,9859,89,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,2381,2,2,3,2,2,3,2,2,3,2,2,239,2,2,3,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,0,2,809,5,2,11,199,2,5,941,2,11,23,2,37,11,2,977,5,2,37,11,2,5,16193,2,167,0,0,0,0,0,2,1279,2,2,199,2,2,11,2,2,3,2,2,479,2,2,11,2,2,11,2,2,3,2,2,0,2,0,0,0,0,0,2,0,2,2,19,2,2,0,2,2,19,2,2,163,2,2,257,2,2,0,2,2,19,2,2,401,2,0,0,0,0,0,5,2,17,5903,2,0,5,2,29,5,2,83101,17,2,73,13,2,5,61,2,5,0,2,13,1373,2,5,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,29,2,2,11,2,2,31,2,2,3,2,2,5,2,2,13,2,2,31,2,2,3,2,2,157,2,0,0,0,0,0,3,2,5,3,2,3,47,2,3,3,2,3,3,2,5,3,2,3,24223,2,3,3,2,3,3,2,127,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,113,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,11827,2,2,83,2,2,0,2,2,0,2,2,250709,2,2,13,2,2,59,2,2,7,2,2,101,2,0,0,0,0,0,23,2,3,163,2,463,3,2,0,13,2,283,0,2,3,13,2,109,3,2,23,23,2,13,23,2,3,0,0,0,0,0,2,11,2,2,13,2,2,13,2,2,0,2,2,5,2,2,43,2,2,251,2,2,7,2,2,11,2,0,0,0,0,0,2,101,2,2,17,2,2,11,2,2,11,2,2,73,2,2,11,2,2,11,2,2,7,2,2,607,2,0,0,0,0,0,3,2,17,3,2,3,9697,2,3,3,2,3,3,2,61,3,2,3,77731,2,3,3,2,3,3,2,13,0,0,0,0,0,2,5,2,2,5,2,2,569,2,2,3,2,2,13,2,2,61,2,2,23,2,2,3,2,2,5,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,0,0,0,0,0,3,2,11,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,13,0,0,0,0,0,2,17,2,2,13,2,2,5,2,2,5,2,2,17,2,2,5,2,2,5,2,2,43,2,2,647,2,0,0,0,0,0,2,67,2,2,0,2,2,5,2,2,3,2,2,10867,2,2,5,2,2,5,2,2,3,2,2,257,2,0,0,0,0,0,107773,2,13,19,2,31,0,2,13,43,2,19,23,2,61,61,2,541,0,2,109,19,2,0,214559,2,89,0,0,0,0,0,2,29,2,2,0,2,2,103,2,2,0,2,2,61,2,2,0,2,2,971,2,2,0,2,2,149,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,0,0,0,0,0,11,2,3,1723,2,157,3,2,1031,11,2,31,17,2,3,31,2,11,3,2,11,127,2,179,37337,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,0,0,0,0,0,26497,2,5,19,2,5,7,2,0,97,2,5,5,2,5,5,2,0,2699,2,0,5,2,181,5,2,0,0,0,0,0,0,2,0,2,2,11,2,2,99109,2,2,3,2,2,5,2,2,2699,2,2,13,2,2,3,2,2,149,2,0,0,0,0,0,2,5,2,2,5,2,2,349,2,2,37,2,2,17,2,2,163,2,2,17,2,2,5,2,2,5,2,0,0,0,0,0,13,2,5,2437,2,5,7,2,0,23,2,5,5,2,5,5,2,17,17,2,0,5,2,0,5,2,23,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,0,0,0,0,0,2,23,2,2,89,2,2,12301,2,2,3,2,2,1789,2,2,0,2,2,23,2,2,3,2,2,23,2,0,0,0,0,0,3,2,17,3,2,3,197,2,3,3,2,3,3,2,4951,3,2,3,5,2,3,3,2,3,3,2,71,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,2,197,2,2,1613,2,2,73,2,2,239,2,2,421,2,2,401,2,2,383,2,2,23,2,2,421,2,0,0,0,0,0,17,2,3,3919,2,5,3,2,13,29,2,5,5,2,3,5,2,17,3,2,23,5,2,23,5,2,3,0,0,0,0,0,2,5927,2,2,881,2,2,5,2,2,5,2,2,13,2,2,5,2,2,5,2,2,23,2,2,13,0,0,0,0,0,0,2,233,2,2,11,2,2,31,2,2,0,2,2,5,2,2,13,2,2,31,2,2,11,2,2,41,0,0,0,0,0,0,3,2,13,3,2,3,5,2,3,3,2,3,3,2,0,3,2,3,59,2,3,3,2,3,3,2,0,0,0,0,0,0,2,13,2,2,0,2,2,5,2,2,3,2,2,8539,2,2,5,2,2,5,2,2,3,2,2,73,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,0,0,0,0,0,0,3,2,17,3,2,3,0,2,3,3,2,3,3,2,941,3,2,3,199,2,3,3,2,3,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime107310621289, by decide +kernel, 15, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310620299, by decide +kernel, 17, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310619147, by decide +kernel, 17, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310592087, by decide +kernel, 23, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310572507, by decide +kernel, 23, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310567467, by decide +kernel, 12, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310526139, by decide +kernel, 25, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310433403, by decide +kernel, 24, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310249797, by decide +kernel, 4, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107308443527, by decide +kernel, 32, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107307096881, by decide +kernel, 33, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107304918949, by decide +kernel, 34, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107304898277, by decide +kernel, 34, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107298241957, by decide +kernel, 34, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107261332097, by decide +kernel, 33, 20, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107247372889, by decide +kernel, 39, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107229895153, by decide +kernel, 39, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107208287741, by decide +kernel, 40, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107190805387, by decide +kernel, 17, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107042704579, by decide +kernel, 42, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106933696393, by decide +kernel, 39, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106729028083, by decide +kernel, 42, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106602536111, by decide +kernel, 44, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime106489395667, by decide +kernel, 18, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime105154927589, by decide +kernel, 34, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime101678346697, by decide +kernel, 33, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime101413956979, by decide +kernel, 42, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime94724332139, by decide +kernel, 50, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime86944636657, by decide +kernel, 51, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime74359341737, by decide +kernel, 52, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime68730590189, by decide +kernel, 16, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime21043050187, by decide +kernel, 54, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime6243544193, by decide +kernel, 39, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

def ps27 : List ℕ := [107310621763,107310620671,107310618281,107310610969,107310610961,107310601091,107310600193,107310596999,107310583469,107310556681,107310468841,107310425329,107310249811,107310221159,107310128423,107309451329,107308903547,107308815707,107247321641,107244825521,107229895169,107190685607,107185104113,107145040619,107042707451,106996939811,106933696409,106173168337,105158452183,101681868707,101681674873,86945610841,86945610833,86945610673,86945602921,86945556553,81316860217,74359321081,68730591191,60951849143,20729371123,15414300019,6306779249]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,19,2,2,43,2,2,47,2,2,3,2,2,5,2,2,1559,2,2,19,2,2,3,2,2,0,2,0,0,0,0,0,11,2,5,327583,2,5,11,2,37,11,2,5,5,2,5,5,2,11,613,2,11,5,2,39719,5,2,11,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,5869,2,2,3,2,0,0,0,0,0,2,137,2,2,11,2,2,5,2,2,5,2,2,0,2,2,5,2,2,5,2,2,11,2,2,1361,2,0,0,0,0,0,137,2,13,1627,2,45077,7,2,13,23,2,23,43,2,7,1087,2,43,23,2,641,103,2,43,12301,2,23,0,0,0,0,0,2,13,2,2,71,2,2,11,2,2,3,2,2,61,2,2,11,2,2,11,2,2,3,2,2,23,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13537,2,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,0,0,0,0,0,41,2,3,17,2,881,3,2,13,137,2,17,19,2,3,83,2,41,3,2,19,17,2,35899,39089,2,3,0,0,0,0,0,2,17,2,2,19,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,2,2,13,2,0,0,0,0,0,2,17,2,2,0,2,2,0,2,2,0,2,2,17,2,2,1031,2,2,17,2,2,227,2,2,1733,2,0,0,0,0,0,3,2,0,3,2,3,37,2,3,3,2,3,3,2,19889,3,2,3,119069,2,3,3,2,3,3,2,29,0,0,0,0,0,2,43,2,2,17,2,2,11,2,2,11,2,2,1283,2,2,11,2,2,11,2,2,17,2,2,53,2,0,0,0,0,0,2,5,2,2,5,2,2,47,2,2,7,2,2,859,2,2,179,2,2,2137,2,2,5,2,2,5,2,0,0,0,0,0,5,2,3,809,2,157,3,2,0,5,2,293,11,2,3,293149,2,5,3,2,5,1571,2,43,11,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,3,2,2,19,2,2,11,2,2,11,2,2,3,2,2,5,2,0,0,0,0,0,13691,2,3,17,2,11,3,2,1733,23,2,11,128923,2,3,11,2,29,3,2,0,11,2,0,67,2,3,0,0,0,0,0,2,19,2,2,79,2,2,373,2,2,0,2,2,5,2,2,13,2,2,19,2,2,13,2,2,21839,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,59,2,2,3,2,0,0,0,0,0,0,2,0,5,2,61,631,2,5,13,2,0,0,2,967,13,2,239,5,2,165941,61,2,5,383,2,0,0,0,0,0,0,2,107,2,2,13,2,2,13,2,2,0,2,2,5,2,2,263,2,2,27437,2,2,7,2,2,71917,2,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,3,2,2,0,2,2,11,2,2,11,2,2,3,2,2,5,2,0,0,0,0,0,3,2,31,3,2,3,17,2,3,3,2,3,3,2,88883,3,2,3,11,2,3,3,2,3,3,2,17,0,0,0,0,0,2,17,2,2,11,2,2,5,2,2,3,2,2,17,2,2,5,2,2,5,2,2,3,2,2,2039,2,0,0,0,0,0,2,31,2,2,23,2,2,29567,2,2,3,2,2,0,2,2,23,2,2,0,2,2,3,2,2,31,2,0,0,0,0,0,11,2,19,17,2,0,11,2,53161,11,2,17,19,2,0,229,2,11,71,2,11,17,2,0,263,2,11,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,0,0,0,0,0,2,89,2,2,37,2,2,7681,2,2,54799,2,2,1997,2,2,239,2,2,79,2,2,47363,2,2,71,2,0,0,0,0,0,5,2,7,11,2,17,5,2,17,5,2,1997,167,2,0,11317,2,5,7,2,5,59,2,11,17,2,5,0,0,0,0,0,2,947,2,2,281,2,2,47,2,2,3,2,2,0,2,2,19,2,2,41,2,2,3,2,2,89,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,11,2,3,13,2,47,3,2,12539,11,2,116741,479,2,3,53,2,11,3,2,11,13,2,47,8081,2,3,0,0,0,0,0,2,5,2,2,5,2,2,47,2,2,3,2,2,53,2,2,13,2,2,0,2,2,3,2,2,5,2,0,0,0,0,0,2,13,2,2,11,2,2,5,2,2,5,2,2,19,2,2,5,2,2,5,2,2,11,2,2,1973,2,0,0,0,0,0,3,2,5,3,2,3,251,2,3,3,2,3,3,2,5,3,2,3,65101,2,3,3,2,3,3,2,839,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,11,2,2,19,2,2,11,2,2,11,2,2,5,2,2,5,2,0,0,0,0,0,2,11,2,2,1327,2,2,89,2,2,13,2,2,13,2,2,15289,2,2,19,2,2,7,2,2,11,2,0,0,0,0,0,127,2,3,5,2,61,3,2,5,82219,2,0,83,2,3,0,2,0,3,2,0,61,2,5,1619,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,229,2,2,3,2,0,0,0,0,0,2,23,2,2,83,2,2,0,2,2,3,2,2,5,2,2,19,2,2,23,2,2,3,2,2,23,2,0,0,0,0,0,69197,2,3,5,2,0,3,2,5,13,2,3697,53,2,3,13,2,23,3,2,37,15361,2,5,193,2,3,0,0,0,0,0,2,5,2,2,5,2,2,11,2,2,11,2,2,302593,2,2,11,2,2,11,2,2,5,2,2,5,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1069,2,2,3,2,2,3,2,2,3,2,2,349,2,2,3,2,0,0,0,0,0,5,2,11,17,2,113,5,2,46489,5,2,17,11,2,11,0,2,5,117959,2,5,17,2,138143,11,2,5,0,0,0,0,0,2,17,2,2,19,2,2,29,2,2,7,2,2,17,2,2,23,2,2,17,2,2,19,2,2,53,2,0,0,0,0,0,2,17,2,2,37,2,2,11,2,2,3,2,2,17,2,2,11,2,2,11,2,2,3,2,2,13327,2,0,0,0,0,0,3,2,4259,3,2,3,13,2,3,3,2,3,3,2,263927,3,2,3,5,2,3,3,2,3,3,2,59,0,0,0,0,0,2,13,2,2,17,2,2,197,2,2,3,2,2,83597,2,2,19,2,2,41,2,2,3,2,2,0,0,0,0,0,0,0,2,10259,2,2,13,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,2,2,751,0,0,0,0,0,0,0,2,0,13,2,0,13,2,4723,0,2,0,739,2,563,349,2,13,13,2,13,13,2,0,401,2,0,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,401,2,2,3,0,0,0,0,0,0,2,19,2,2,155671,2,2,11,2,2,11,2,2,19,2,2,11,2,2,11,2,2,113,2,2,0,0,0,0,0,0,0,239,2,5,17,2,5,7,2,11,23,2,5,5,2,5,5,2,5857,11,2,0,5,2,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime107310621763, by decide +kernel, 11, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310620671, by decide +kernel, 11, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310618281, by decide +kernel, 15, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310610969, by decide +kernel, 21, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310610961, by decide +kernel, 21, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310601091, by decide +kernel, 11, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310600193, by decide +kernel, 16, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310596999, by decide +kernel, 19, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310583469, by decide +kernel, 22, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310556681, by decide +kernel, 21, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310468841, by decide +kernel, 21, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310425329, by decide +kernel, 27, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107310249811, by decide +kernel, 5, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310221159, by decide +kernel, 23, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107310128423, by decide +kernel, 26, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107309451329, by decide +kernel, 27, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107308903547, by decide +kernel, 31, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107308815707, by decide +kernel, 30, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107247321641, by decide +kernel, 39, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107244825521, by decide +kernel, 39, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107229895169, by decide +kernel, 39, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime107190685607, by decide +kernel, 26, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107185104113, by decide +kernel, 34, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107145040619, by decide +kernel, 41, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime107042707451, by decide +kernel, 42, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106996939811, by decide +kernel, 18, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106933696409, by decide +kernel, 39, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime106173168337, by decide +kernel, 45, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime105158452183, by decide +kernel, 32, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime101681868707, by decide +kernel, 18, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime101681674873, by decide +kernel, 27, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86945610841, by decide +kernel, 51, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86945610833, by decide +kernel, 51, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86945610673, by decide +kernel, 51, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86945602921, by decide +kernel, 51, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime86945556553, by decide +kernel, 51, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime81316860217, by decide +kernel, 51, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime74359321081, by decide +kernel, 52, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime68730591191, by decide +kernel, 2, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime60951849143, by decide +kernel, 49, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime20729371123, by decide +kernel, 54, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime15414300019, by decide +kernel, 53, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime6306779249, by decide +kernel, 21, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩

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
  refine ⟨prime327583,?_,?_,?_⟩
  · exact ⟨107310621689, exact3.mpr (by decide +kernel)⟩
  · exact ⟨107310621289, exact11.mpr (by decide +kernel)⟩
  · exact ⟨107310621763, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example327583
