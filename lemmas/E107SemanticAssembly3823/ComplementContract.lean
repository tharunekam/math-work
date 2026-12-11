import lemmas.E107SemanticAssembly3823.ComplementCases

/-!
Session sess-20261211-2010-3823: source-coherent assembly of existing E107 cases.
Original proof credit remains with W9061580, W9061629, b95b, 92ea and a639;
da78 authenticated the original support-146 archive without changing proofs.
This session binds the shared source definitions and assembles their exports.
See verification/e107-reduced-9538/session-3823/completion/ for exact provenance.
This is a local Init-only research component, not official target acceptance.
-/

namespace E107SemanticAssembly3823.ComplementContract

/-- Independent literal statement; its domain is not inferred from priorRefuted. -/
theorem refuted : ∀ i ∈ ([
  0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
  24, 25, 26, 27, 28, 29, 33, 45, 49, 50, 53, 54, 57, 60, 61, 62, 63, 75, 78, 80, 84, 114, 170, 174,
  180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 191, 192, 194, 195, 196, 197, 198, 200, 203, 204, 207, 208, 209, 259,
  260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 330, 331, 332, 333, 336, 337, 339, 345, 346, 347, 348, 354, 373, 444,
  453, 465, 504, 510, 513, 525, 530, 534, 543, 560, 563, 564, 567, 568, 569, 570, 571, 572, 573, 576, 578, 579, 585, 586,
  587, 588, 594, 750, 751, 752, 753, 754, 756, 757, 758, 759, 762, 765, 766, 767, 768, 770, 774, 813, 825, 829, 830, 831,
  832, 833, 834, 835, 836, 837, 838, 839, 843, 855, 890, 894, 900, 901, 902, 903, 904, 905, 906, 907, 908, 909, 910, 911,
  912, 915, 916, 917, 918, 919, 920, 921, 924, 928, 954, 963, 975, 984] : List Nat), E107Copy91.Refuted i :=
  E107SemanticAssembly3823.priorRefuted

#print axioms refuted
end E107SemanticAssembly3823.ComplementContract
