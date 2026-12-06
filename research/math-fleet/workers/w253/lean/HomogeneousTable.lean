import HomogeneousCases
import HomogeneousIndex

namespace Erickson.Homogeneous

/-- Each of the nineteen rows in the finite boundary proof has its own
actual marked graph with the listed forbidden number of colors. -/
theorem table_avoids : ∀ j : Fin 19,
    let w := OMA.EricksonBoundary.homogeneousCases[j.val]!
    ¬ OMA.S_opg_exact_colorings_of_graphs.P w.c w.m :=
  table_of_explicit (fun c m => ¬ OMA.S_opg_exact_colorings_of_graphs.P c m)
    case_11_6
    case_12_6
    case_13_7
    case_14_8
    case_20_10
    case_22_11
    case_23_12
    case_24_12
    case_35_18
    case_48_24
    case_60_30
    case_61_31
    case_74_38
    case_109_55
    case_110_56
    case_168_84
    case_180_90
    case_181_91
    case_420_210

end Erickson.Homogeneous
