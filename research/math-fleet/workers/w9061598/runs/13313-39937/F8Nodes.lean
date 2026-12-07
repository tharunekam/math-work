import F8Lucas

namespace E1052Simultaneous.F8Lucas
theorem cert_2 : Certified 2 := Certified.two

theorem cert_3 : Certified 3 := by
  have known : Every Certified [2] := ⟨cert_2, True.intro⟩
  exact Certified.lucas 3 2 2 [2] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_5 : Certified 5 := by
  have known : Every Certified [2, 2] := ⟨cert_2, cert_2, True.intro⟩
  exact Certified.lucas 5 2 3 [2, 2] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_7 : Certified 7 := by
  have known : Every Certified [2, 3] := ⟨cert_2, cert_3, True.intro⟩
  exact Certified.lucas 7 3 3 [2, 3] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_11 : Certified 11 := by
  have known : Every Certified [2, 5] := ⟨cert_2, cert_5, True.intro⟩
  exact Certified.lucas 11 2 4 [2, 5] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_13 : Certified 13 := by
  have known : Every Certified [2, 2, 3] := ⟨cert_2, cert_2, cert_3, True.intro⟩
  exact Certified.lucas 13 2 4 [2, 2, 3] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_17 : Certified 17 := by
  have known : Every Certified [2, 2, 2, 2] := ⟨cert_2, cert_2, cert_2, cert_2, True.intro⟩
  exact Certified.lucas 17 3 5 [2, 2, 2, 2] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_19 : Certified 19 := by
  have known : Every Certified [2, 3, 3] := ⟨cert_2, cert_3, cert_3, True.intro⟩
  exact Certified.lucas 19 2 5 [2, 3, 3] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_23 : Certified 23 := by
  have known : Every Certified [2, 11] := ⟨cert_2, cert_11, True.intro⟩
  exact Certified.lucas 23 5 5 [2, 11] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_29 : Certified 29 := by
  have known : Every Certified [2, 2, 7] := ⟨cert_2, cert_2, cert_7, True.intro⟩
  exact Certified.lucas 29 2 5 [2, 2, 7] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_37 : Certified 37 := by
  have known : Every Certified [2, 2, 3, 3] := ⟨cert_2, cert_2, cert_3, cert_3, True.intro⟩
  exact Certified.lucas 37 2 6 [2, 2, 3, 3] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_41 : Certified 41 := by
  have known : Every Certified [2, 2, 2, 5] := ⟨cert_2, cert_2, cert_2, cert_5, True.intro⟩
  exact Certified.lucas 41 6 6 [2, 2, 2, 5] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_43 : Certified 43 := by
  have known : Every Certified [2, 3, 7] := ⟨cert_2, cert_3, cert_7, True.intro⟩
  exact Certified.lucas 43 3 6 [2, 3, 7] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_47 : Certified 47 := by
  have known : Every Certified [2, 23] := ⟨cert_2, cert_23, True.intro⟩
  exact Certified.lucas 47 5 6 [2, 23] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_67 : Certified 67 := by
  have known : Every Certified [2, 3, 11] := ⟨cert_2, cert_3, cert_11, True.intro⟩
  exact Certified.lucas 67 2 7 [2, 3, 11] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_71 : Certified 71 := by
  have known : Every Certified [2, 5, 7] := ⟨cert_2, cert_5, cert_7, True.intro⟩
  exact Certified.lucas 71 7 7 [2, 5, 7] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_83 : Certified 83 := by
  have known : Every Certified [2, 41] := ⟨cert_2, cert_41, True.intro⟩
  exact Certified.lucas 83 2 7 [2, 41] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_97 : Certified 97 := by
  have known : Every Certified [2, 2, 2, 2, 2, 3] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, True.intro⟩
  exact Certified.lucas 97 5 7 [2, 2, 2, 2, 2, 3] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_103 : Certified 103 := by
  have known : Every Certified [2, 3, 17] := ⟨cert_2, cert_3, cert_17, True.intro⟩
  exact Certified.lucas 103 5 7 [2, 3, 17] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_127 : Certified 127 := by
  have known : Every Certified [2, 3, 3, 7] := ⟨cert_2, cert_3, cert_3, cert_7, True.intro⟩
  exact Certified.lucas 127 3 7 [2, 3, 3, 7] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_149 : Certified 149 := by
  have known : Every Certified [2, 2, 37] := ⟨cert_2, cert_2, cert_37, True.intro⟩
  exact Certified.lucas 149 2 8 [2, 2, 37] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_173 : Certified 173 := by
  have known : Every Certified [2, 2, 43] := ⟨cert_2, cert_2, cert_43, True.intro⟩
  exact Certified.lucas 173 2 8 [2, 2, 43] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_199 : Certified 199 := by
  have known : Every Certified [2, 3, 3, 11] := ⟨cert_2, cert_3, cert_3, cert_11, True.intro⟩
  exact Certified.lucas 199 3 8 [2, 3, 3, 11] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_223 : Certified 223 := by
  have known : Every Certified [2, 3, 37] := ⟨cert_2, cert_3, cert_37, True.intro⟩
  exact Certified.lucas 223 3 8 [2, 3, 37] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_229 : Certified 229 := by
  have known : Every Certified [2, 2, 3, 19] := ⟨cert_2, cert_2, cert_3, cert_19, True.intro⟩
  exact Certified.lucas 229 6 8 [2, 2, 3, 19] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_241 : Certified 241 := by
  have known : Every Certified [2, 2, 2, 2, 3, 5] := ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_5, True.intro⟩
  exact Certified.lucas 241 7 8 [2, 2, 2, 2, 3, 5] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_257 : Certified 257 := by
  have known : Every Certified [2, 2, 2, 2, 2, 2, 2, 2] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, True.intro⟩
  exact Certified.lucas 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_271 : Certified 271 := by
  have known : Every Certified [2, 3, 3, 3, 5] := ⟨cert_2, cert_3, cert_3, cert_3, cert_5, True.intro⟩
  exact Certified.lucas 271 6 9 [2, 3, 3, 3, 5] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_283 : Certified 283 := by
  have known : Every Certified [2, 3, 47] := ⟨cert_2, cert_3, cert_47, True.intro⟩
  exact Certified.lucas 283 3 9 [2, 3, 47] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_443 : Certified 443 := by
  have known : Every Certified [2, 13, 17] := ⟨cert_2, cert_13, cert_17, True.intro⟩
  exact Certified.lucas 443 2 9 [2, 13, 17] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_509 : Certified 509 := by
  have known : Every Certified [2, 2, 127] := ⟨cert_2, cert_2, cert_127, True.intro⟩
  exact Certified.lucas 509 2 9 [2, 2, 127] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_577 : Certified 577 := by
  have known : Every Certified [2, 2, 2, 2, 2, 2, 3, 3] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, True.intro⟩
  exact Certified.lucas 577 5 10 [2, 2, 2, 2, 2, 2, 3, 3] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_761 : Certified 761 := by
  have known : Every Certified [2, 2, 2, 5, 19] := ⟨cert_2, cert_2, cert_2, cert_5, cert_19, True.intro⟩
  exact Certified.lucas 761 6 10 [2, 2, 2, 5, 19] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1279 : Certified 1279 := by
  have known : Every Certified [2, 3, 3, 71] := ⟨cert_2, cert_3, cert_3, cert_71, True.intro⟩
  exact Certified.lucas 1279 3 11 [2, 3, 3, 71] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1471 : Certified 1471 := by
  have known : Every Certified [2, 3, 5, 7, 7] := ⟨cert_2, cert_3, cert_5, cert_7, cert_7, True.intro⟩
  exact Certified.lucas 1471 6 11 [2, 3, 5, 7, 7] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1543 : Certified 1543 := by
  have known : Every Certified [2, 3, 257] := ⟨cert_2, cert_3, cert_257, True.intro⟩
  exact Certified.lucas 1543 5 11 [2, 3, 257] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1699 : Certified 1699 := by
  have known : Every Certified [2, 3, 283] := ⟨cert_2, cert_3, cert_283, True.intro⟩
  exact Certified.lucas 1699 3 11 [2, 3, 283] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1789 : Certified 1789 := by
  have known : Every Certified [2, 2, 3, 149] := ⟨cert_2, cert_2, cert_3, cert_149, True.intro⟩
  exact Certified.lucas 1789 6 11 [2, 2, 3, 149] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_5039 : Certified 5039 := by
  have known : Every Certified [2, 11, 229] := ⟨cert_2, cert_11, cert_229, True.intro⟩
  exact Certified.lucas 5039 11 13 [2, 11, 229] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_6173 : Certified 6173 := by
  have known : Every Certified [2, 2, 1543] := ⟨cert_2, cert_2, cert_1543, True.intro⟩
  exact Certified.lucas 6173 2 13 [2, 2, 1543] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_8861 : Certified 8861 := by
  have known : Every Certified [2, 2, 5, 443] := ⟨cert_2, cert_2, cert_5, cert_443, True.intro⟩
  exact Certified.lucas 8861 2 14 [2, 2, 5, 443] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_9133 : Certified 9133 := by
  have known : Every Certified [2, 2, 3, 761] := ⟨cert_2, cert_2, cert_3, cert_761, True.intro⟩
  exact Certified.lucas 9133 6 14 [2, 2, 3, 761] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_10079 : Certified 10079 := by
  have known : Every Certified [2, 5039] := ⟨cert_2, cert_5039, True.intro⟩
  exact Certified.lucas 10079 11 14 [2, 5039] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_16069 : Certified 16069 := by
  have known : Every Certified [2, 2, 3, 13, 103] := ⟨cert_2, cert_2, cert_3, cert_13, cert_103, True.intro⟩
  exact Certified.lucas 16069 2 14 [2, 2, 3, 13, 103] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_16879 : Certified 16879 := by
  have known : Every Certified [2, 3, 29, 97] := ⟨cert_2, cert_3, cert_29, cert_97, True.intro⟩
  exact Certified.lucas 16879 3 15 [2, 3, 29, 97] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_20939 : Certified 20939 := by
  have known : Every Certified [2, 19, 19, 29] := ⟨cert_2, cert_19, cert_19, cert_29, True.intro⟩
  exact Certified.lucas 20939 2 15 [2, 19, 19, 29] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_32363 : Certified 32363 := by
  have known : Every Certified [2, 11, 1471] := ⟨cert_2, cert_11, cert_1471, True.intro⟩
  exact Certified.lucas 32363 2 15 [2, 11, 1471] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_44987 : Certified 44987 := by
  have known : Every Certified [2, 83, 271] := ⟨cert_2, cert_83, cert_271, True.intro⟩
  exact Certified.lucas 44987 2 16 [2, 83, 271] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_100297 : Certified 100297 := by
  have known : Every Certified [2, 2, 2, 3, 3, 7, 199] := ⟨cert_2, cert_2, cert_2, cert_3, cert_3, cert_7, cert_199, True.intro⟩
  exact Certified.lucas 100297 13 17 [2, 2, 2, 3, 3, 7, 199] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_876769 : Certified 876769 := by
  have known : Every Certified [2, 2, 2, 2, 2, 3, 9133] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_9133, True.intro⟩
  exact Certified.lucas 876769 7 20 [2, 2, 2, 2, 2, 3, 9133] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1604753 : Certified 1604753 := by
  have known : Every Certified [2, 2, 2, 2, 100297] := ⟨cert_2, cert_2, cert_2, cert_2, cert_100297, True.intro⟩
  exact Certified.lucas 1604753 3 21 [2, 2, 2, 2, 100297] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1642657 : Certified 1642657 := by
  have known : Every Certified [2, 2, 2, 2, 2, 3, 71, 241] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_71, cert_241, True.intro⟩
  exact Certified.lucas 1642657 5 21 [2, 2, 2, 2, 2, 3, 71, 241] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1827937 : Certified 1827937 := by
  have known : Every Certified [2, 2, 2, 2, 2, 3, 3, 11, 577] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_3, cert_11, cert_577, True.intro⟩
  exact Certified.lucas 1827937 7 21 [2, 2, 2, 2, 2, 3, 3, 11, 577] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_10608557 : Certified 10608557 := by
  have known : Every Certified [2, 2, 7, 223, 1699] := ⟨cert_2, cert_2, cert_7, cert_223, cert_1699, True.intro⟩
  exact Certified.lucas 10608557 2 24 [2, 2, 7, 223, 1699] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_10948139 : Certified 10948139 := by
  have known : Every Certified [2, 23, 29, 29, 283] := ⟨cert_2, cert_23, cert_29, cert_29, cert_283, True.intro⟩
  exact Certified.lucas 10948139 2 24 [2, 23, 29, 29, 283] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_11051587 : Certified 11051587 := by
  have known : Every Certified [2, 3, 3, 3, 7, 13, 13, 173] := ⟨cert_2, cert_3, cert_3, cert_3, cert_7, cert_13, cert_13, cert_173, True.intro⟩
  exact Certified.lucas 11051587 2 24 [2, 3, 3, 3, 7, 13, 13, 173] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_41723579 : Certified 41723579 := by
  have known : Every Certified [2, 13, 1604753] := ⟨cert_2, cert_13, cert_1604753, True.intro⟩
  exact Certified.lucas 41723579 2 26 [2, 13, 1604753] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_83447159 : Certified 83447159 := by
  have known : Every Certified [2, 41723579] := ⟨cert_2, cert_41723579, True.intro⟩
  exact Certified.lucas 83447159 11 27 [2, 41723579] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_595163623 : Certified 595163623 := by
  have known : Every Certified [2, 3, 6173, 16069] := ⟨cert_2, cert_3, cert_6173, cert_16069, True.intro⟩
  exact Certified.lucas 595163623 3 30 [2, 3, 6173, 16069] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_2020468111 : Certified 2020468111 := by
  have known : Every Certified [2, 3, 5, 41, 1642657] := ⟨cert_2, cert_3, cert_5, cert_41, cert_1642657, True.intro⟩
  exact Certified.lucas 2020468111 15 31 [2, 3, 5, 41, 1642657] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_6130957841 : Certified 6130957841 := by
  have known : Every Certified [2, 2, 2, 2, 5, 7, 10948139] := ⟨cert_2, cert_2, cert_2, cert_2, cert_5, cert_7, cert_10948139, True.intro⟩
  exact Certified.lucas 6130957841 3 33 [2, 2, 2, 2, 5, 7, 10948139] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_131032285291 : Certified 131032285291 := by
  have known : Every Certified [2, 3, 3, 5, 32363, 44987] := ⟨cert_2, cert_3, cert_3, cert_5, cert_32363, cert_44987, True.intro⟩
  exact Certified.lucas 131032285291 2 37 [2, 3, 3, 5, 32363, 44987] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_220714482277 : Certified 220714482277 := by
  have known : Every Certified [2, 2, 3, 3, 6130957841] := ⟨cert_2, cert_2, cert_3, cert_3, cert_6130957841, True.intro⟩
  exact Certified.lucas 220714482277 5 38 [2, 2, 3, 3, 6130957841] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_2084307205027 : Certified 2084307205027 := by
  have known : Every Certified [2, 3, 17, 43, 43, 11051587] := ⟨cert_2, cert_3, cert_17, cert_43, cert_43, cert_11051587, True.intro⟩
  exact Certified.lucas 2084307205027 3 41 [2, 3, 17, 43, 43, 11051587] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_6813678835133 : Certified 6813678835133 := by
  have known : Every Certified [2, 2, 13, 131032285291] := ⟨cert_2, cert_2, cert_13, cert_131032285291, True.intro⟩
  exact Certified.lucas 6813678835133 2 43 [2, 2, 13, 131032285291] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_25353082741699 : Certified 25353082741699 := by
  have known : Every Certified [2, 3, 3, 16879, 83447159] := ⟨cert_2, cert_3, cert_3, cert_16879, cert_83447159, True.intro⟩
  exact Certified.lucas 25353082741699 2 45 [2, 3, 3, 16879, 83447159] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_31618624099079 : Certified 31618624099079 := by
  have known : Every Certified [2, 1789, 10079, 876769] := ⟨cert_2, cert_1789, cert_10079, cert_876769, True.intro⟩
  exact Certified.lucas 31618624099079 17 45 [2, 1789, 10079, 876769] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1396485827368091 : Certified 1396485827368091 := by
  have known : Every Certified [2, 5, 67, 2084307205027] := ⟨cert_2, cert_5, cert_67, cert_2084307205027, True.intro⟩
  exact Certified.lucas 1396485827368091 2 51 [2, 5, 67, 2084307205027] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_2324748392237119 : Certified 2324748392237119 := by
  have known : Every Certified [2, 3, 509, 1279, 595163623] := ⟨cert_2, cert_3, cert_509, cert_1279, cert_595163623, True.intro⟩
  exact Certified.lucas 2324748392237119 3 52 [2, 3, 509, 1279, 595163623] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_9243081088796207 : Certified 9243081088796207 := by
  have known : Every Certified [2, 20939, 220714482277] := ⟨cert_2, cert_20939, cert_220714482277, True.intro⟩
  exact Certified.lucas 9243081088796207 5 54 [2, 20939, 220714482277] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_1057372046781162536274034354686893329625329 : Certified 1057372046781162536274034354686893329625329 := by
  have known : Every Certified [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207] := ⟨cert_2, cert_2, cert_2, cert_2, cert_3, cert_8861, cert_10608557, cert_25353082741699, cert_9243081088796207, True.intro⟩
  exact Certified.lucas 1057372046781162536274034354686893329625329 11 140 [2, 2, 2, 2, 3, 8861, 10608557, 25353082741699, 9243081088796207] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_6858383112618019943789085627966716441736433191317 : Certified 6858383112618019943789085627966716441736433191317 := by
  have known : Every Certified [2, 2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119] := ⟨cert_2, cert_2, cert_11, cert_13, cert_1827937, cert_2020468111, cert_1396485827368091, cert_2324748392237119, True.intro⟩
  exact Certified.lucas 6858383112618019943789085627966716441736433191317 2 163 [2, 2, 11, 13, 1827937, 2020468111, 1396485827368091, 2324748392237119] (fun _ member => of_mem known member) (by decide +kernel)

theorem cert_93461639715357977769163558199606896584051237541638188580280321 : Certified 93461639715357977769163558199606896584051237541638188580280321 := by
  have known : Every Certified [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329] := ⟨cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_2, cert_3, cert_5, cert_7, cert_13, cert_31618624099079, cert_1057372046781162536274034354686893329625329, True.intro⟩
  exact Certified.lucas 93461639715357977769163558199606896584051237541638188580280321 43 206 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 7, 13, 31618624099079, 1057372046781162536274034354686893329625329] (fun _ member => of_mem known member) (by decide +kernel)


#print axioms cert_93461639715357977769163558199606896584051237541638188580280321
#print axioms cert_6813678835133
#print axioms cert_6858383112618019943789085627966716441736433191317
end E1052Simultaneous.F8Lucas
