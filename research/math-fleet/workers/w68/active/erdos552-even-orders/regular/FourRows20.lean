import Certificate

namespace W68RegularOrder

open Finset

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

private def rows20 : Fin 20 → Finset (Fin 20) :=
  ![{3, 13, 16, 19},
    {2, 3, 14, 17},
    {1, 5, 7, 10},
    {0, 1, 4, 19},
    {3, 10, 12, 18},
    {2, 7, 15, 19},
    {8, 10, 11, 13},
    {2, 5, 16, 18},
    {6, 9, 15, 18},
    {8, 12, 15, 16},
    {2, 4, 6, 13},
    {6, 12, 14, 19},
    {4, 9, 11, 16},
    {0, 6, 10, 17},
    {1, 11, 17, 18},
    {5, 8, 9, 17},
    {0, 7, 9, 12},
    {1, 13, 14, 15},
    {4, 7, 8, 14},
    {0, 3, 5, 11}]

theorem hasOrder_four_20 : HasOrder 4 20 := by
  apply hasOrder_of_validRows rows20
  unfold ValidRows rows20
  decide

private def rows21 : Fin 21 → Finset (Fin 21) :=
  ![{4, 6, 10, 12},
    {9, 12, 14, 20},
    {13, 14, 17, 19},
    {15, 18, 19, 20},
    {0, 6, 17, 18},
    {7, 9, 10, 15},
    {0, 4, 9, 11},
    {5, 10, 11, 16},
    {12, 13, 15, 16},
    {1, 5, 6, 19},
    {0, 5, 7, 13},
    {6, 7, 14, 16},
    {0, 1, 8, 15},
    {2, 8, 10, 19},
    {1, 2, 11, 20},
    {3, 5, 8, 12},
    {7, 8, 11, 17},
    {2, 4, 16, 18},
    {3, 4, 17, 20},
    {2, 3, 9, 13},
    {1, 3, 14, 18}]

theorem hasOrder_four_21 : HasOrder 4 21 := by
  apply hasOrder_of_validRows rows21
  unfold ValidRows rows21
  decide

private def rows22 : Fin 22 → Finset (Fin 22) :=
  ![{9, 10, 15, 16},
    {2, 6, 10, 20},
    {1, 4, 11, 12},
    {5, 7, 10, 13},
    {2, 8, 12, 13},
    {3, 12, 14, 17},
    {1, 7, 9, 21},
    {3, 6, 18, 21},
    {4, 14, 16, 19},
    {0, 6, 13, 15},
    {0, 1, 3, 19},
    {2, 15, 19, 21},
    {2, 4, 5, 18},
    {3, 4, 9, 20},
    {5, 8, 16, 17},
    {0, 9, 11, 17},
    {0, 8, 14, 21},
    {5, 14, 15, 20},
    {7, 12, 19, 20},
    {8, 10, 11, 18},
    {1, 13, 17, 18},
    {6, 7, 11, 16}]

theorem hasOrder_four_22 : HasOrder 4 22 := by
  apply hasOrder_of_validRows rows22
  unfold ValidRows rows22
  decide

private def rows23 : Fin 23 → Finset (Fin 23) :=
  ![{9, 11, 12, 13},
    {3, 8, 13, 22},
    {7, 13, 16, 17},
    {1, 5, 11, 18},
    {14, 15, 17, 20},
    {3, 15, 16, 18},
    {9, 10, 16, 19},
    {2, 11, 19, 21},
    {1, 17, 21, 22},
    {0, 6, 11, 17},
    {6, 14, 19, 22},
    {0, 3, 7, 9},
    {0, 13, 19, 20},
    {0, 1, 2, 12},
    {4, 10, 15, 22},
    {4, 5, 14, 16},
    {2, 5, 6, 15},
    {2, 4, 8, 9},
    {3, 5, 20, 21},
    {6, 7, 10, 12},
    {4, 12, 18, 21},
    {7, 8, 18, 20},
    {1, 8, 10, 14}]

theorem hasOrder_four_23 : HasOrder 4 23 := by
  apply hasOrder_of_validRows rows23
  unfold ValidRows rows23
  decide

private def rows24 : Fin 24 → Finset (Fin 24) :=
  ![{3, 11, 13, 19},
    {5, 15, 17, 18},
    {8, 15, 19, 23},
    {0, 9, 21, 23},
    {8, 11, 18, 22},
    {1, 11, 12, 16},
    {7, 15, 21, 22},
    {6, 8, 17, 21},
    {2, 4, 7, 11},
    {3, 14, 16, 21},
    {16, 17, 20, 23},
    {0, 4, 5, 8},
    {5, 13, 14, 22},
    {0, 12, 14, 19},
    {9, 12, 13, 18},
    {1, 2, 6, 23},
    {5, 9, 10, 20},
    {1, 7, 10, 18},
    {1, 4, 14, 17},
    {0, 2, 13, 20},
    {10, 16, 19, 22},
    {3, 6, 7, 9},
    {4, 6, 12, 20},
    {2, 3, 10, 15}]

theorem hasOrder_four_24 : HasOrder 4 24 := by
  apply hasOrder_of_validRows rows24
  unfold ValidRows rows24
  decide

end W68RegularOrder
