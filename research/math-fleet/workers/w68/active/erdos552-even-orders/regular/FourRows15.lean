import Certificate

namespace W68RegularOrder

open Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private def rows15 : Fin 15 → Finset (Fin 15) :=
  ![{2, 3, 6, 13},
    {7, 10, 12, 14},
    {0, 6, 8, 11},
    {0, 9, 13, 14},
    {5, 6, 9, 10},
    {4, 7, 8, 13},
    {0, 2, 4, 10},
    {1, 5, 12, 13},
    {2, 5, 11, 14},
    {3, 4, 11, 12},
    {1, 4, 6, 14},
    {2, 8, 9, 12},
    {1, 7, 9, 11},
    {0, 3, 5, 7},
    {1, 3, 8, 10}]

theorem hasOrder_four_15 : HasOrder 4 15 := by
  apply hasOrder_of_validRows rows15
  unfold ValidRows rows15
  decide

private def rows16 : Fin 16 → Finset (Fin 16) :=
  ![{2, 6, 11, 12},
    {4, 7, 9, 11},
    {0, 3, 5, 11},
    {2, 5, 10, 13},
    {1, 5, 6, 14},
    {2, 3, 4, 14},
    {0, 4, 10, 12},
    {1, 9, 12, 13},
    {11, 13, 14, 15},
    {1, 7, 10, 15},
    {3, 6, 9, 15},
    {0, 1, 2, 8},
    {0, 6, 7, 13},
    {3, 7, 8, 12},
    {4, 5, 8, 15},
    {8, 9, 10, 14}]

theorem hasOrder_four_16 : HasOrder 4 16 := by
  apply hasOrder_of_validRows rows16
  unfold ValidRows rows16
  decide

private def rows17 : Fin 17 → Finset (Fin 17) :=
  ![{2, 3, 5, 6},
    {4, 5, 8, 11},
    {0, 3, 8, 10},
    {0, 2, 7, 16},
    {1, 6, 7, 10},
    {0, 1, 12, 15},
    {0, 4, 13, 14},
    {3, 4, 12, 16},
    {1, 2, 11, 13},
    {10, 11, 12, 14},
    {2, 4, 9, 15},
    {1, 8, 9, 16},
    {5, 7, 9, 14},
    {6, 8, 14, 15},
    {6, 9, 12, 13},
    {5, 10, 13, 16},
    {3, 7, 11, 15}]

theorem hasOrder_four_17 : HasOrder 4 17 := by
  apply hasOrder_of_validRows rows17
  unfold ValidRows rows17
  decide

private def rows18 : Fin 18 → Finset (Fin 18) :=
  ![{7, 9, 12, 15},
    {4, 8, 13, 17},
    {8, 9, 10, 11},
    {5, 8, 12, 16},
    {1, 5, 13, 14},
    {3, 4, 14, 15},
    {11, 15, 16, 17},
    {0, 10, 14, 16},
    {1, 2, 3, 10},
    {0, 2, 12, 17},
    {2, 7, 8, 14},
    {2, 6, 13, 15},
    {0, 3, 9, 13},
    {1, 4, 11, 12},
    {4, 5, 7, 10},
    {0, 5, 6, 11},
    {3, 6, 7, 17},
    {1, 6, 9, 16}]

theorem hasOrder_four_18 : HasOrder 4 18 := by
  apply hasOrder_of_validRows rows18
  unfold ValidRows rows18
  decide

private def rows19 : Fin 19 → Finset (Fin 19) :=
  ![{9, 12, 13, 17},
    {3, 6, 15, 17},
    {4, 5, 10, 17},
    {1, 5, 9, 14},
    {2, 6, 13, 16},
    {2, 3, 10, 14},
    {1, 4, 7, 16},
    {6, 8, 10, 18},
    {7, 9, 10, 15},
    {0, 3, 8, 12},
    {2, 5, 7, 8},
    {12, 15, 16, 18},
    {0, 9, 11, 16},
    {0, 4, 14, 15},
    {3, 5, 13, 18},
    {1, 8, 11, 13},
    {4, 6, 11, 12},
    {0, 1, 2, 18},
    {7, 11, 14, 17}]

theorem hasOrder_four_19 : HasOrder 4 19 := by
  apply hasOrder_of_validRows rows19
  unfold ValidRows rows19
  decide

end W68RegularOrder
