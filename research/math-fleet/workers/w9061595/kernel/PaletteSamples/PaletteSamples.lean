import EnumPalette

namespace EFL11.PaletteCheck
open EFL11.Cyclic
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem sample_0_0 : hasPalette (decodeState []) :=
  paletteOK_sound _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [] (by decide +kernel)

theorem sample_1_0 : hasPalette (decodeState [164]) :=
  paletteOK_sound _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [7] (by decide +kernel)

theorem sample_3_0 : hasPalette (decodeState [81, 148, 161]) :=
  paletteOK_sound _ [7, 8, 6, 0, 5, 4, 10, 1, 2, 3, 9] [0, 8, 4] (by decide +kernel)

theorem sample_7_0 : hasPalette (decodeState [0, 58, 85, 130, 141, 149, 159]) :=
  paletteOK_sound _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [2, 1, 4, 10, 3, 0, 5] (by decide +kernel)

theorem sample_17_1 : hasPalette (decodeState [23, 25, 32, 40, 51, 53, 66, 75, 82, 90, 100, 120, 127, 133, 143, 151, 160]) :=
  paletteOK_sound _ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] [3, 0, 4, 5, 4, 2, 7, 3, 0, 6, 5, 4, 1, 3, 7, 2, 6] (by decide +kernel)

#print axioms sample_17_1
end EFL11.PaletteCheck
