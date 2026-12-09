import PatternCatalogIndex35Review

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

open OMA.S_oeis_a214294

namespace Packing35.PatternNormalizationReview
def representativeIndices : List PatternIndex := [
  0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30,
  32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62,
  64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94,
  96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126,
  128, 130, 132, 134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158,
  160, 162, 164, 166, 168, 170, 172, 174, 176, 178, 180, 182, 184, 186, 188, 190,
  192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222,
  224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254,
  256, 258, 260, 262, 264, 266, 268, 270, 272, 274, 276, 278, 280, 282, 284, 286,
  288, 290, 292, 294, 296, 298, 300, 302, 304, 306, 308, 310, 312, 314, 316, 318,
  320, 322, 324, 326, 328, 330, 332, 334, 336, 338, 340, 342, 344, 346, 348, 350,
  352, 354, 356, 358, 360, 362, 364, 366, 368, 370, 372, 374, 376, 378, 380, 382,
  384, 386, 388, 390, 392, 394, 396, 398, 400, 402, 404, 406, 408, 410, 412, 414,
  416, 418, 420, 422, 424, 426, 428, 430, 432, 434, 436, 438, 440, 442, 444, 446,
  448, 450, 452, 454, 456, 458, 460, 462, 464, 466, 468, 470, 472, 474, 476, 478,
  480, 482, 484, 486, 488, 490, 492, 494, 496, 498, 500, 502, 504, 506, 508, 510,
  512, 514, 516, 518, 520, 522, 524, 526, 528, 530, 532, 534, 536, 538, 540, 542,
  544, 546, 548, 550, 552, 554, 556, 558, 560, 562, 564, 566, 568, 570, 572, 574,
  576, 578, 580, 582, 584, 586, 588, 590, 592, 594, 596, 598, 600, 602, 604, 606,
  608, 610, 612, 614, 616, 618, 620, 622, 624, 626, 628, 630, 632, 634, 636, 638,
  640, 642, 644, 646, 648, 650, 652, 654, 656
]

def representatives : Finset PatternIndex := representativeIndices.toFinset

theorem representatives_card : representatives.card = 329 := by
  let evenIndex : Fin 329 → PatternIndex := fun j => ⟨2 * j.val, by omega⟩
  have enumerated :
      representativeIndices = (List.finRange 329).map evenIndex := by decide +kernel
  have injective : Function.Injective evenIndex := by
    intro i j same
    have values : 2 * i.val = 2 * j.val := congrArg Fin.val same
    apply Fin.ext
    omega
  have as_image : representatives = Finset.univ.image evenIndex := by
    ext i
    simp only [representatives, List.mem_toFinset, enumerated, List.mem_map,
      List.mem_finRange, Finset.mem_image, Finset.mem_univ, true_and]
  rw [as_image, Finset.card_image_of_injective _ injective]
  simp

#check representatives_card

theorem representatives_lower : ∀ i : PatternIndex,
    i ∈ representatives ↔ i.val < (transposeIndex i).val := by
  let evenIndex : Fin 329 → PatternIndex := fun j => ⟨2 * j.val, by omega⟩
  have enumerated :
      representativeIndices = (List.finRange 329).map evenIndex := by decide +kernel
  have numeric_lower : ∀ i : PatternIndex,
      i.val % 2 = 0 ↔ i.val < (transposeIndex i).val := by
    intro i
    change i.val % 2 = 0 ↔ i.val < transposeRaw i
    rw [transposeRaw_parity i]
    split_ifs <;> omega
  intro i
  have member_iff : i ∈ representatives ↔ ∃ j : Fin 329, evenIndex j = i := by
    simp only [representatives, List.mem_toFinset, enumerated, List.mem_map,
      List.mem_finRange, true_and]
  have even_iff : (∃ j : Fin 329, evenIndex j = i) ↔ i.val % 2 = 0 := by
    constructor
    · rintro ⟨j, same⟩
      have values : 2 * j.val = i.val := congrArg Fin.val same
      omega
    · intro even
      have bound := i.isLt
      refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
      apply Fin.ext
      dsimp only [evenIndex]
      omega
  exact member_iff.trans (even_iff.trans (numeric_lower i))

#check representatives_lower

def normalizeIndex (i : PatternIndex) : PatternIndex :=
  if i ∈ representatives then i else transposeIndex i

theorem normalizeIndex_mem :
    ∀ i : PatternIndex, normalizeIndex i ∈ representatives := by
  intro i
  by_cases selected : i ∈ representatives
  · simpa only [normalizeIndex, if_pos selected] using selected
  · have not_lower : ¬ i.val < (transposeIndex i).val := by
      intro lower
      exact selected ((representatives_lower i).mpr lower)
    have different : (transposeIndex i).val ≠ i.val := by
      intro equal
      exact transposeIndex_no_fixed i (Fin.ext equal)
    have lower : (transposeIndex i).val < i.val := by omega
    have transpose_selected : transposeIndex i ∈ representatives := by
      apply (representatives_lower (transposeIndex i)).mpr
      simpa only [transposeIndex_involutive] using lower
    simpa only [normalizeIndex, if_neg selected] using transpose_selected

#check normalizeIndex_mem

theorem pattern_card : ∀ i : PatternIndex, (pattern i).card = 3 := by decide +kernel

#check pattern_card

#print axioms representatives_card
#print axioms representatives_lower
#print axioms normalizeIndex_mem
#print axioms pattern_card

end Packing35.PatternNormalizationReview
