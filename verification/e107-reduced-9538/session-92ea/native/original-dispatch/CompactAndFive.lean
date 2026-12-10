import OriginalSamples
import OriginalIndex1
import OriginalIndex2
import OriginalIndex3
import OriginalIndex4
import OriginalIndex6
import OriginalIndex7
import OriginalIndex8
import OriginalIndex15
import OriginalIndex16
import OriginalIndex17
import OriginalIndex18
import OriginalIndex50
import OriginalIndex62
import OriginalIndex78
import OriginalIndex180
import OriginalIndex181
import OriginalIndex182
import OriginalIndex183
import OriginalIndex186
import OriginalIndex187
import OriginalIndex188
import OriginalIndex189
import OriginalIndex195
import OriginalIndex196
import OriginalIndex197
import OriginalIndex198
import OriginalIndex200
import OriginalIndex204
import OriginalIndex259
import OriginalIndex260
import OriginalIndex261
import OriginalIndex262
import OriginalIndex263
import OriginalIndex264
import OriginalIndex265
import OriginalIndex266
import OriginalIndex267
import OriginalIndex268
import OriginalIndex269
import OriginalIndex330
import OriginalIndex331
import OriginalIndex332
import OriginalIndex333
import OriginalIndex345
import OriginalIndex346
import OriginalIndex347
import OriginalIndex348
import OriginalIndex465
import OriginalIndex560
import OriginalIndex570
import OriginalIndex571
import OriginalIndex572
import OriginalIndex573
import OriginalIndex585
import OriginalIndex586
import OriginalIndex587
import OriginalIndex588
import OriginalIndex750
import OriginalIndex751
import OriginalIndex752
import OriginalIndex753
import OriginalIndex756
import OriginalIndex757
import OriginalIndex758
import OriginalIndex759
import OriginalIndex765
import OriginalIndex766
import OriginalIndex767
import OriginalIndex768
import OriginalIndex774
import OriginalIndex829
import OriginalIndex830
import OriginalIndex831
import OriginalIndex832
import OriginalIndex833
import OriginalIndex834
import OriginalIndex835
import OriginalIndex836
import OriginalIndex837
import OriginalIndex838
import OriginalIndex839
import OriginalIndex855
import OriginalIndex900
import OriginalIndex901
import OriginalIndex902
import OriginalIndex903
import OriginalIndex906
import OriginalIndex907
import OriginalIndex908
import OriginalIndex909
import OriginalIndex911
import OriginalIndex912
import OriginalIndex915
import OriginalIndex916
import OriginalIndex917
import OriginalIndex918
import OriginalIndex919
import OriginalIndex920
import OriginalIndex924
import OriginalIndex975

namespace OMA.E107CompactProof
set_option maxHeartbeats 0
set_option maxRecDepth 131072
theorem compact_and_five : ∀ k ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 15, 16, 17, 18, 50, 62, 78, 180, 181, 182, 183, 186, 187, 188, 189, 195, 196, 197, 198, 200, 204, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 345, 346, 347, 348, 465, 560, 570, 571, 572, 573, 585, 586, 587, 588, 750, 751, 752, 753, 756, 757, 758, 759, 765, 766, 767, 768, 774, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 855, 900, 901, 902, 903, 906, 907, 908, 909, 911, 912, 915, 916, 917, 918, 919, 920, 924, 975] : List Nat),
    E107ExactAccess.e107DispatchCase k := by
  simp only [List.forall_mem_cons]
  exact ⟨(original_samples 0 (by decide)),
    original_index_1,
    original_index_2,
    original_index_3,
    original_index_4,
    (original_samples 5 (by decide)),
    original_index_6,
    original_index_7,
    original_index_8,
    original_index_15,
    original_index_16,
    original_index_17,
    original_index_18,
    original_index_50,
    original_index_62,
    original_index_78,
    original_index_180,
    original_index_181,
    original_index_182,
    original_index_183,
    original_index_186,
    original_index_187,
    original_index_188,
    original_index_189,
    original_index_195,
    original_index_196,
    original_index_197,
    original_index_198,
    original_index_200,
    original_index_204,
    original_index_259,
    original_index_260,
    original_index_261,
    original_index_262,
    original_index_263,
    original_index_264,
    original_index_265,
    original_index_266,
    original_index_267,
    original_index_268,
    original_index_269,
    original_index_330,
    original_index_331,
    original_index_332,
    original_index_333,
    original_index_345,
    original_index_346,
    original_index_347,
    original_index_348,
    original_index_465,
    original_index_560,
    original_index_570,
    original_index_571,
    original_index_572,
    original_index_573,
    original_index_585,
    original_index_586,
    original_index_587,
    original_index_588,
    original_index_750,
    original_index_751,
    original_index_752,
    original_index_753,
    original_index_756,
    original_index_757,
    original_index_758,
    original_index_759,
    original_index_765,
    original_index_766,
    original_index_767,
    original_index_768,
    original_index_774,
    original_index_829,
    original_index_830,
    original_index_831,
    original_index_832,
    original_index_833,
    original_index_834,
    original_index_835,
    original_index_836,
    original_index_837,
    original_index_838,
    original_index_839,
    original_index_855,
    original_index_900,
    original_index_901,
    original_index_902,
    original_index_903,
    original_index_906,
    original_index_907,
    original_index_908,
    original_index_909,
    original_index_911,
    original_index_912,
    original_index_915,
    original_index_916,
    original_index_917,
    original_index_918,
    original_index_919,
    original_index_920,
    original_index_924,
    original_index_975,
    by simp⟩

#print axioms compact_and_five
end OMA.E107CompactProof
