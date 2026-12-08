import CatalogueKernel
import ThreePrime428339C13

set_option maxHeartbeats 0
set_option maxRecDepth 1000000
namespace A154258.ThreeOriginals.Example428339
open A154258.ThreeOriginals A154258.ThreePrime428339

def root : ℕ := 428339

def ps3 : List ℕ := [183474298687,183474298339,183474297323,183474297263,183474290969,183474287537,183474281149,183474271423,183474244627,183474177527,183474156787,183474099481,183473784691,183473458963,183473313809,183472951499,183472099879,183471737569,183470774321,183467107639,183459368563,183450141103,183354484007,183354479827,183330326191,183206330339,183160608457,182653072691,182339395729,182339395313,181637987017,181324307123,181324303319,180622898767,177845548291,176710645129,175688879819,170888028743,170768214983,168738027529,148373027401,144894268111,144894267823,144894250489,144460773763,141923053127,82470467059,82469635163,43770621563]
private def d3 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,103,2,2,41,2,2,17,2,2,3,2,2,11,2,2,17,2,2,0,2,2,3,2,2,17,2,0,0,0,0,0,428339,2,23,144341,2,17,17,2,17,17,2,23,317,2,607,1319,2,181,23,2,373,499,2,17,17,2,17,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,53,2,2,3,2,0,0,0,0,0,2,5,2,2,5,2,2,23,2,2,7,2,2,23,2,2,6599,2,2,19009,2,2,5,2,2,5,2,0,0,0,0,0,5,2,97547,13,2,37,5,2,19,5,2,0,0,2,372061,43,2,5,13,2,5,13,2,0,19,2,5,0,0,0,0,0,2,97547,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,479,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,7,2,3,5,2,7,3,2,5,0,2,953,7,2,3,7,2,13,3,2,7,7,2,5,7,2,3,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,192931,2,2,3,2,2,5,2,0,0,0,0,0,2,1009,2,2,859,2,2,1723,2,2,7,2,2,5,2,2,13,2,2,29,2,2,13,2,2,0,2,0,0,0,0,0,3,2,859,3,2,3,0,2,3,3,2,3,3,2,19,3,2,3,5,2,3,3,2,3,3,2,0,0,0,0,0,0,2,0,2,2,19,2,2,5,2,2,5,2,2,31,2,2,5,2,2,5,2,2,19,2,2,113,2,0,0,0,0,0,2,311,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,11,2,2,0,2,2,0,2,0,0,0,0,0,3061,2,3,29,2,5,3,2,547,85903,2,5,5,2,3,5,2,29,3,2,67,5,2,21737,5,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,23,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,2,0,2,2,0,2,2,43,2,2,3,2,2,31,2,2,13,2,2,29,2,2,3,2,2,163,2,0,0,0,0,0,17,2,3,5,2,43,3,2,5,457,2,2269,41,2,3,17,2,17,3,2,191,0,2,5,41,2,3,0,0,0,0,0,2,607,2,2,13,2,2,13,2,2,13241,2,2,11,2,2,2579,2,2,0,2,2,0,2,2,42193,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,167,2,7,11,2,157,0,2,449,53,2,439,291331,2,0,0,2,8161,7,2,0,347,2,11,0,2,7,0,0,0,0,0,2,17,2,2,0,2,2,53,2,2,45971,2,2,11,2,2,31607,2,2,17,2,2,3823,2,2,0,2,0,0,0,0,0,2,2371,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,123973,2,2,3,2,2,2137,2,0,0,0,0,0,3,2,17,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,47,2,3,3,2,3,3,2,5,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,29,2,2,3,2,2,5,2,0,0,0,0,0,2,0,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,3079,2,0,0,0,0,0,5,2,7,29,2,197,5,2,0,5,2,103,71,2,17,17,2,5,7,2,5,29,2,53,53,2,5,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,71,2,2,3,2,2,3,2,2,3,2,2,11243,2,2,3,2,0,0,0,0,0,2,0,2,2,1361,2,2,29,2,2,439,2,2,5,2,2,0,2,2,59723,2,2,7621,2,2,91757,2,0,0,0,0,0,7,2,5,29,2,5,43,2,7,0,2,5,5,2,5,5,2,19,19,2,7,5,2,7,5,2,0,0,0,0,0,0,2,46811,2,2,17,2,2,0,2,2,3,2,2,5,2,2,163,2,2,29,2,2,3,2,2,73,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,5,2,3,0,2,17,3,2,17,5,2,1087,337,2,3,907,2,5,3,2,5,193,2,17,17,2,3,0,0,0,0,0,2,328543,2,2,13,2,2,11,2,2,3,2,2,907,2,2,11,2,2,11,2,2,3,2,2,1553,2,0,0,0,0,0,2,5,2,2,5,2,2,17,2,2,10867,2,2,151,2,2,17,2,2,10597,2,2,5,2,2,5,2,0,0,0,0,0,3,2,0,3,2,3,13,2,3,3,2,3,3,2,17,3,2,3,13,2,3,3,2,3,3,2,37,0,0,0,0,0,2,0,2,2,13,2,2,13,2,2,7,2,2,271,2,2,17,2,2,0,2,2,4831,2,2,17,2,0,0,0,0,0,2,13,2,2,31,2,2,17,2,2,67,2,2,5,2,2,17,2,2,122263,2,2,31,2,2,17,2,0,0,0,0,0,7,2,3,11,2,7,3,2,7,17,2,263,7,2,3,7,2,4903,3,2,7,7,2,7,7,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1163,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,139,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,2417,2,2,3,2,2,881,2,0,0,0,0,0,7,2,3,11,2,7,3,2,7,211777,2,0,7,2,3,7,2,2417,3,2,7,7,2,7,7,2,3,0,0,0,0,0,2,251,2,2,353,2,2,23,2,2,7,2,2,23,2,2,79,2,2,239,2,2,4759,2,2,0,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,17,2,5,0,2,5,0,2,13,23,2,5,5,2,5,5,2,17,17,2,6737,5,2,0,5,2,23,0,0,0,0,0,2,0,2,2,7,2,2,5,2,2,5,2,2,7,2,2,5,2,2,5,2,2,103,2,2,16127,2,0,0,0,0,0,2,157,2,2,13,2,2,5,2,2,3,2,2,31,2,2,5,2,2,5,2,2,3,2,2,0,2,0,0,0,0,0,3,2,1583,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,19,2,3,3,2,3,3,2,43,0,0,0,0,0,2,53,2,2,19,2,2,659,2,2,3,2,2,5,2,2,0,2,2,9133,2,2,3,2,2,967,2,0,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,5351,2,2,12401,2,2,0,2,2,3,2,2,5,2,0,0,0,0,0,53,2,23,5,2,71,929,2,5,23,2,23,43,2,67,227,2,43,5,2,1543,233,2,5,0,2,23,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,757,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,2,233,2,2,1301,2,2,5,2,2,5,2,2,23,2,2,5,2,2,5,2,2,8431,2,2,53,2,0,0,0,0,0,11,2,13259,67,2,181,11,2,739,11,2,18307,83,2,17,17,2,11,17,2,11,233,2,53,53,2,0,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,3,2,2,7,2,2,7,2,2,0,2,2,3,2,2,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover3 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+3) i.val j.val (d3[i.val*32+j.val]!) ps3 := by decide +kernel

theorem listed3 {p : ℕ} (w : Witness (root^2+3) p) : p ∈ ps3 :=
  complete d3 (by decide +kernel) (by decide +kernel) cover3 w

theorem exact3 {p : ℕ} : Witness (root^2+3) p ↔ p ∈ ps3 := by
  refine ⟨listed3, ?_⟩
  intro hp
  simp only [ps3, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime183474298687, by decide +kernel, 13, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474298339, by decide +kernel, 12, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474297323, by decide +kernel, 17, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474297263, by decide +kernel, 17, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474290969, by decide +kernel, 9, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474287537, by decide +kernel, 21, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474281149, by decide +kernel, 22, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474271423, by decide +kernel, 20, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474244627, by decide +kernel, 6, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474177527, by decide +kernel, 26, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474156787, by decide +kernel, 6, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474099481, by decide +kernel, 27, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183473784691, by decide +kernel, 29, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183473458963, by decide +kernel, 30, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183473313809, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183472951499, by decide +kernel, 31, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183472099879, by decide +kernel, 32, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183471737569, by decide +kernel, 21, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183470774321, by decide +kernel, 33, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183467107639, by decide +kernel, 29, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183459368563, by decide +kernel, 36, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183450141103, by decide +kernel, 37, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183354484007, by decide +kernel, 2, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183354479827, by decide +kernel, 19, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183330326191, by decide +kernel, 37, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183206330339, by decide +kernel, 42, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183160608457, by decide +kernel, 21, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182653072691, by decide +kernel, 18, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182339395729, by decide +kernel, 45, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182339395313, by decide +kernel, 45, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime181637987017, by decide +kernel, 46, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime181324307123, by decide +kernel, 14, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime181324303319, by decide +kernel, 19, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime180622898767, by decide +kernel, 44, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime177845548291, by decide +kernel, 6, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime176710645129, by decide +kernel, 45, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime175688879819, by decide +kernel, 49, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime170888028743, by decide +kernel, 50, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime170768214983, by decide +kernel, 50, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime168738027529, by decide +kernel, 21, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime148373027401, by decide +kernel, 51, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime144894268111, by decide +kernel, 11, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime144894267823, by decide +kernel, 14, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime144894250489, by decide +kernel, 22, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime144460773763, by decide +kernel, 43, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime141923053127, by decide +kernel, 47, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime82470467059, by decide +kernel, 12, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime82469635163, by decide +kernel, 30, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime43770621563, by decide +kernel, 55, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩

def ps11 : List ℕ := [183474293323,183474292103,183474288427,183474252539,183474244609,183473926829,183473609021,183473313817,183472931927,183470774329,183470766433,183467500483,183456817561,183453293593,183371964773,183354484013,183354482419,183354455359,183308718727,183206384467,183206242507,183157094833,182772518099,182653072699,182339395321,181315080043,178666771931,178666717667,175575741967,168738037873,168674792497,163109287417,163108313689,150523018829,150523017677,144894268153,144888565321,82470466601,43770621571,41740445063]
private def d11 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,29,2,2,23,2,2,5,2,2,5,2,2,13,2,2,5,2,2,5,2,2,7,2,2,13,2,0,0,0,0,0,3,2,428339,3,2,3,719,2,3,3,2,3,3,2,131,3,2,3,5,2,3,3,2,3,3,2,13,0,0,0,0,0,2,5,2,2,5,2,2,13,2,2,3,2,2,0,2,2,31,2,2,0,2,2,3,2,2,5,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,491,2,2,3,2,2,3,2,2,3,2,2,236471,2,2,3,2,0,0,0,0,0,3,2,5,3,2,3,7,2,3,3,2,3,3,2,5,3,2,3,17,2,3,3,2,3,3,2,53,0,0,0,0,0,2,5,2,2,5,2,2,23,2,2,7,2,2,23,2,2,6599,2,2,19009,2,2,5,2,2,5,2,0,0,0,0,0,2,97547,2,2,7,2,2,5,2,2,3,2,2,7,2,2,5,2,2,5,2,2,3,2,2,479,2,0,0,0,0,0,144341,2,7,1811,2,23,14327,2,11,37,2,0,17,2,1823,23,2,71,7,2,17,61,2,298063,103,2,7,0,0,0,0,0,2,1811,2,2,13,2,2,11,2,2,7,2,2,31,2,2,11,2,2,11,2,2,52579,2,2,0,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,2,3,2,2,3,2,2,19,2,2,3,2,0,0,0,0,0,13,2,3,7,2,1051,3,2,11,7,2,7,19,2,3,17,2,7,3,2,19,179,2,11299,13,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,3037,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,0,0,0,0,0,43,2,3061,4231,2,59,7,2,379,29,2,4723,165947,2,7,29,2,0,158129,2,43189,1373,2,29,0,2,0,0,0,0,0,0,2,11,2,2,7,2,2,7,2,2,3,2,2,5,2,2,7,2,2,491,2,2,3,2,2,11,2,0,0,0,0,0,2,13,2,2,103,2,2,73,2,2,83,2,2,5,2,2,19,2,2,0,2,2,7,2,2,53,2,0,0,0,0,0,19,2,17,193153,2,73,7,2,0,0,2,24611,17,2,7,19,2,19,19,2,17,0,2,2273,28351,2,41,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7589,2,2,3,2,0,0,0,0,0,2,929,2,2,0,2,2,11,2,2,3,2,2,40751,2,2,11,2,2,11,2,2,3,2,2,2131,2,0,0,0,0,0,3,2,167,3,2,3,5,2,3,3,2,3,3,2,0,3,2,3,11,2,3,3,2,3,3,2,5,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,2,28901,2,2,127,2,2,163,2,2,7,2,2,5,2,2,271,2,2,0,2,2,5413,2,2,241,2,0,0,0,0,0,7,2,3,0,2,5,3,2,7,131,2,5,5,2,3,5,2,257,3,2,7,5,2,7,5,2,3,0,0,0,0,0,2,239,2,2,19,2,2,59,2,2,7,2,2,3947,2,2,139,2,2,13,2,2,19,2,2,5113,2,0,0,0,0,0,2,5,2,2,5,2,2,8681,2,2,7,2,2,3373,2,2,0,2,2,1223,2,2,5,2,2,5,2,0,0,0,0,0,3,2,5,3,2,3,19603,2,3,3,2,3,3,2,5,3,2,3,1549,2,3,3,2,3,3,2,157,0,0,0,0,0,2,7,2,2,17,2,2,5,2,2,3,2,2,0,2,2,5,2,2,5,2,2,3,2,2,7,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,13,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,0,0,0,0,0,3,2,7,3,2,3,11,2,3,3,2,3,3,2,13,3,2,3,7,2,3,3,2,3,3,2,7,0,0,0,0,0,2,17,2,2,59,2,2,677,2,2,0,2,2,17,2,2,67,2,2,13,2,2,7,2,2,3617,2,0,0,0,0,0,2,19,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,19,2,2,3,2,2,196583,2,0,0,0,0,0,2293,2,5,0,2,5,7,2,106637,0,2,5,5,2,5,5,2,0,370883,2,0,5,2,631,5,2,29,0,0,0,0,0,2,36083,2,2,11,2,2,1931,2,2,31,2,2,5,2,2,31,2,2,71,2,2,7,2,2,0,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,277,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,19,2,3,5,2,11,3,2,5,89,2,11,17,2,3,11,2,19,3,2,17,11,2,5,419,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,241,2,2,3,2,2,3,2,2,3,2,2,163,2,2,3,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,1483,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,5,2,7,73,2,23,5,2,11,5,2,4943,43,2,59,13,2,5,7,2,5,8443,2,13,0,2,5,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,3,2,2,7,2,2,7,2,2,11,2,2,3,2,2,13,2,0,0,0,0,0,2,17,2,2,0,2,2,5,2,2,5,2,2,17,2,2,5,2,2,5,2,2,158633,2,2,31,2,0,0,0,0,0,5,2,7,1801,2,0,5,2,11,5,2,67,0,2,17,17,2,5,7,2,5,317,2,419,293,2,5,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,2,3,2,2,3,2,2,17,2,2,3,2,0,0,0,0,0,2,5,2,2,5,2,2,59,2,2,3,2,2,0,2,2,433,2,2,7,2,2,3,2,2,5,2,0,0,0,0,0,3,2,17,3,2,3,0,2,3,3,2,3,3,2,67,3,2,3,383101,2,3,3,2,3,3,2,3187,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,5,2,2,5,2,2,1531,2,2,19,2,2,1483,2,2,23,2,2,2039,2,2,5,2,2,5,2,0,0,0,0,0,5,2,3,0,2,7,3,2,7,5,2,0,7,2,3,7,2,5,3,2,5,7,2,7,7,2,3,0,0,0,0,0,2,31,2,2,23,2,2,773,2,2,151,2,2,241,2,2,23,2,2,0,2,2,7,2,2,31,2,0,0,0,0,0,2,19,2,2,23,2,2,11,2,2,11,2,2,19,2,2,11,2,2,11,2,2,7,2,2,49171,2,0,0,0,0,0,3,2,53,3,2,3,0,2,3,3,2,3,3,2,0,3,2,3,11,2,3,3,2,3,3,2,29,0,0,0,0,0,2,0,2,2,113,2,2,0,2,2,3,2,2,7247,2,2,709,2,2,4339,2,2,3,2,2,11083,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,317,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,3,2,11,3,2,3,7,2,3,3,2,3,3,2,7,3,2,3,5,2,3,3,2,3,3,2,0,0,0,0,0,0,2,29,2,2,6311,2,2,23,2,2,7,2,2,13,2,2,19,2,2,0,2,2,0,2,2,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover11 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+11) i.val j.val (d11[i.val*32+j.val]!) ps11 := by decide +kernel

theorem listed11 {p : ℕ} (w : Witness (root^2+11) p) : p ∈ ps11 :=
  complete d11 (by decide +kernel) (by decide +kernel) cover11 w

theorem exact11 {p : ℕ} : Witness (root^2+11) p ↔ p ∈ ps11 := by
  refine ⟨listed11, ?_⟩
  intro hp
  simp only [ps11, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime183474293323, by decide +kernel, 18, 10, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474292103, by decide +kernel, 20, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474288427, by decide +kernel, 18, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474252539, by decide +kernel, 24, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474244609, by decide +kernel, 9, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183473926829, by decide +kernel, 4, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183473609021, by decide +kernel, 28, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183473313817, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183472931927, by decide +kernel, 31, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183470774329, by decide +kernel, 33, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183470766433, by decide +kernel, 33, 11, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183467500483, by decide +kernel, 26, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183456817561, by decide +kernel, 15, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183453293593, by decide +kernel, 33, 19, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183371964773, by decide +kernel, 40, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183354484013, by decide +kernel, 4, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183354482419, by decide +kernel, 17, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183354455359, by decide +kernel, 23, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183308718727, by decide +kernel, 41, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183206384467, by decide +kernel, 42, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183206242507, by decide +kernel, 42, 14, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183157094833, by decide +kernel, 33, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182772518099, by decide +kernel, 44, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime182653072699, by decide +kernel, 18, 23, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182339395321, by decide +kernel, 45, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime181315080043, by decide +kernel, 35, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime178666771931, by decide +kernel, 48, 5, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime178666717667, by decide +kernel, 48, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime175575741967, by decide +kernel, 49, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime168738037873, by decide +kernel, 15, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime168674792497, by decide +kernel, 39, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime163109287417, by decide +kernel, 51, 8, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime163108313689, by decide +kernel, 51, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime150523018829, by decide +kernel, 52, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime150523017677, by decide +kernel, 52, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime144894268153, by decide +kernel, 10, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime144888565321, by decide +kernel, 34, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime82470466601, by decide +kernel, 15, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime43770621571, by decide +kernel, 55, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime41740445063, by decide +kernel, 55, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩

def ps27 : List ℕ := [183474297779,183474297287,183474294763,183474287833,183474278123,183474233713,183473898191,183473466907,183473313833,183472951523,183472492739,183467621803,183467604181,183434838679,183411052793,183354483799,183354479851,183203834243,183157094849,182339395769,182338421609,181324307147,180622898791,180503082719,180496406819,178666771963,177845537377,170887657823,168470124203,144894250513,130157987039,97204177267,82470456281,43890436439,43890064403]
private def d27 : Array ℕ := #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,13,2,2,137,2,2,19,2,2,3,2,2,211,2,2,5839,2,2,101,2,2,3,2,2,19,2,0,0,0,0,0,5,2,3877,428339,2,7,5,2,7,5,2,11,7,2,35671,7,2,5,139,2,5,7,2,7,7,2,5,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,47,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,2,7537,2,2,683,2,2,11,2,2,11,2,2,81077,2,2,11,2,2,11,2,2,139,2,2,79,2,0,0,0,0,0,7537,2,7,5,2,859,23,2,5,113783,2,31,11,2,11,31,2,47,5,2,19,43,2,5,11,2,7,0,0,0,0,0,2,7,2,2,26113,2,2,0,2,2,3,2,2,5,2,2,53,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,491,2,2,3,2,2,3,2,2,3,2,2,236471,2,2,3,2,0,0,0,0,0,23,2,3,7,2,5,3,2,109,7,2,5,5,2,3,5,2,7,3,2,23,5,2,23,5,2,3,0,0,0,0,0,2,7,2,2,2953,2,2,929,2,2,3,2,2,17,2,2,19,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,2,5,2,2,5,2,2,1499,2,2,0,2,2,17,2,2,0,2,2,17,2,2,5,2,2,5,2,0,0,0,0,0,3,2,5,3,2,3,61,2,3,3,2,3,3,2,5,3,2,3,47,2,3,3,2,3,3,2,47,0,0,0,0,0,2,11,2,2,7,2,2,7,2,2,17,2,2,5,2,2,7,2,2,0,2,2,17,2,2,11,2,0,0,0,0,0,2,7,2,2,59,2,2,5,2,2,5,2,2,11,2,2,5,2,2,5,2,2,0,2,2,7,2,0,0,0,0,0,11,2,3,3061,2,107,3,2,61,11,2,127,18313,2,3,53,2,11,3,2,11,43,2,349903,811,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,2,3,2,2,3,2,2,11,2,2,3,2,0,0,0,0,0,2,11,2,2,0,2,2,5,2,2,3,2,2,487,2,2,5,2,2,5,2,2,3,2,2,11,2,0,0,0,0,0,1327,2,3,17,2,5,3,2,1019,19,2,5,5,2,3,5,2,53,3,2,61,5,2,19,5,2,3,0,0,0,0,0,2,0,2,2,7,2,2,7,2,2,37,2,2,7,2,2,7,2,2,0,2,2,59,2,2,19,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,113,2,2,3,2,2,3,2,2,3,2,2,7,2,2,3,2,0,0,0,0,0,43,2,61,167,2,0,89,2,47,41,2,0,89,2,0,1657,2,229,1931,2,47,35879,2,0,47,2,0,0,0,0,0,0,2,719,2,2,5107,2,2,41,2,2,7,2,2,37,2,2,0,2,2,13,2,2,73,2,2,0,2,0,0,0,0,0,2,7,2,2,17,2,2,5,2,2,3,2,2,0,2,2,5,2,2,5,2,2,3,2,2,7,2,0,0,0,0,0,3,2,19,3,2,3,17,2,3,3,2,3,3,2,194609,3,2,3,5,2,3,3,2,3,3,2,17,0,0,0,0,0,2,7,2,2,37,2,2,11,2,2,3,2,2,17,2,2,11,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,2,7,2,2,11,2,2,199807,2,2,3,2,2,5,2,2,3613,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,223,2,97,5,2,11,1601,2,5,13,2,11,157831,2,541,11,2,107,5,2,89,11,2,5,313,2,4159,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,157831,2,2,3,2,2,3,2,2,3,2,2,757,2,2,3,2,0,0,0,0,0,2,5,2,2,5,2,2,7,2,2,397,2,2,7,2,2,7,2,2,19,2,2,5,2,2,5,2,0,0,0,0,0,0,2,73,7,2,17,17,2,17,7,2,7,46093,2,0,13,2,7,61,2,181,19,2,13,17,2,17,0,0,0,0,0,2,5,2,2,5,2,2,0,2,2,3,2,2,311,2,2,332461,2,2,131,2,2,3,2,2,5,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,43,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,439,2,3,5,2,11,3,2,5,223,2,11,13,2,3,11,2,10099,3,2,0,11,2,5,163,2,3,0,0,0,0,0,2,27617,2,2,839,2,2,5,2,2,3,2,2,11,2,2,5,2,2,5,2,2,3,2,2,109,2,0,0,0,0,0,2,183907,2,2,7,2,2,7,2,2,11,2,2,7,2,2,7,2,2,11,2,2,919,2,2,19,2,0,0,0,0,0,3,2,11,3,2,3,5,2,3,3,2,3,3,2,7,3,2,3,47,2,3,3,2,3,3,2,5,0,0,0,0,0,2,11,2,2,2003,2,2,5,2,2,5,2,2,398621,2,2,5,2,2,5,2,2,3119,2,2,11,2,0,0,0,0,0,2,5,2,2,5,2,2,19,2,2,7,2,2,0,2,2,61,2,2,29,2,2,5,2,2,5,2,0,0,0,0,0,23,2,3,7,2,0,3,2,18013,7,2,7,4129,2,3,577,2,7,3,2,23,23,2,23,23,2,3,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,16421,2,2,3,2,2,3,2,2,3,2,2,151,2,2,3,2,0,0,0,0,0,2,7,2,2,61,2,2,421,2,2,3,2,2,211,2,2,2027,2,2,7,2,2,3,2,2,7,2,0,0,0,0,0,7297,2,3,7,2,67,3,2,33769,7,2,7,19,2,3,0,2,7,3,2,19,673,2,71,0,2,3,0,0,0,0,0,2,11,2,2,47,2,2,5,2,2,5,2,2,19,2,2,5,2,2,5,2,2,17729,2,2,11,2,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,47,2,2,3,2,2,3,2,2,3,2,2,0,2,2,3,2,0,0,0,0,0,7,2,0,17,2,7,11,2,7,11,2,17,7,2,0,7,2,11,61,2,7,7,2,7,7,2,11,0,0,0,0,0,2,7,2,2,11,2,2,33461,2,2,23,2,2,5,2,2,19,2,2,7,2,2,11,2,2,7,2,0,0,0,0,0,2,11,2,2,151,2,2,0,2,2,3,2,2,5,2,2,0,2,2,17,2,2,3,2,2,11,2,0,0,0,0,0,3,2,0,3,2,3,37,2,3,3,2,3,3,2,359,3,2,3,149,2,3,3,2,3,3,2,13,0,0,0,0,0,2,5,2,2,5,2,2,1699,2,2,3,2,2,79,2,2,827,2,2,101,2,2,3,2,2,5,2,0,0,0,0,0,2,109,2,2,40933,2,2,31,2,2,3,2,2,0,2,2,6619,2,2,13,2,2,3,2,2,59,2,0,0,0,0,0,7,2,5,53,2,5,16607,2,7,59,2,5,5,2,5,5,2,89783,41,2,7,5,2,7,5,2,13,0,0,0,0,0,2,3,2,2,3,2,2,3,2,2,61,2,2,3,2,2,3,2,2,3,2,2,5,2,2,3,2,0,0,0,0,0,2,11,2,2,47,2,2,19,2,2,0,2,2,5,2,2,43,2,2,3191,2,2,209917,2,2,11,2,0,0,0,0,0,5,2,7,11,2,19,5,2,79,5,2,17,103669,2,23,0,2,5,7,2,5,17,2,11,4513,2,0,0,0,0,0,0,2,7,2,2,0,2,2,11,2,2,3,2,2,0,2,2,11,2,2,7,2,2,3,2,2,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private theorem cover27 : ∀ i : Fin 60, ∀ j : Fin 32,
    Cell (root^2+27) i.val j.val (d27[i.val*32+j.val]!) ps27 := by decide +kernel

theorem listed27 {p : ℕ} (w : Witness (root^2+27) p) : p ∈ ps27 :=
  complete d27 (by decide +kernel) (by decide +kernel) cover27 w

theorem exact27 {p : ℕ} : Witness (root^2+27) p ↔ p ∈ ps27 := by
  refine ⟨listed27, ?_⟩
  intro hp
  simp only [ps27, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨prime183474297779, by decide +kernel, 7, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474297287, by decide +kernel, 17, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474294763, by decide +kernel, 19, 3, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474287833, by decide +kernel, 21, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183474278123, by decide +kernel, 11, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183474233713, by decide +kernel, 21, 13, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183473898191, by decide +kernel, 23, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183473466907, by decide +kernel, 30, 2, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183473313833, by decide +kernel, 21, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183472951523, by decide +kernel, 31, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183472492739, by decide +kernel, 30, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183467621803, by decide +kernel, 11, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183467604181, by decide +kernel, 22, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183434838679, by decide +kernel, 38, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183411052793, by decide +kernel, 39, 7, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183354483799, by decide +kernel, 13, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183354479851, by decide +kernel, 19, 21, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime183203834243, by decide +kernel, 42, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime183157094849, by decide +kernel, 33, 22, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182339395769, by decide +kernel, 45, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime182338421609, by decide +kernel, 45, 16, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime181324307147, by decide +kernel, 14, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime180622898791, by decide +kernel, 44, 24, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime180503082719, by decide +kernel, 47, 9, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime180496406819, by decide +kernel, 47, 18, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime178666771963, by decide +kernel, 48, 4, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime177845537377, by decide +kernel, 21, 25, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime170887657823, by decide +kernel, 50, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime168470124203, by decide +kernel, 42, 26, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime144894250513, by decide +kernel, 22, 27, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime130157987039, by decide +kernel, 53, 12, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime97204177267, by decide +kernel, 54, 17, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime82470456281, by decide +kernel, 21, 28, by decide, by decide, Or.inr (by decide), by decide +kernel⟩
  · exact ⟨prime43890436439, by decide +kernel, 55, 6, by decide, by decide, Or.inl (by decide), by decide +kernel⟩
  · exact ⟨prime43890064403, by decide +kernel, 55, 15, by decide, by decide, Or.inl (by decide), by decide +kernel⟩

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
  refine ⟨prime428339,?_,?_,?_⟩
  · exact ⟨183474298687, exact3.mpr (by decide +kernel)⟩
  · exact ⟨183474293323, exact11.mpr (by decide +kernel)⟩
  · exact ⟨183474297779, exact27.mpr (by decide +kernel)⟩

#print axioms exact3
#print axioms exact11
#print axioms exact27
#print axioms pairwise_disjoint
#print axioms every_true_prime_nonaxis
#print axioms all_three_nonempty
end A154258.ThreeOriginals.Example428339
