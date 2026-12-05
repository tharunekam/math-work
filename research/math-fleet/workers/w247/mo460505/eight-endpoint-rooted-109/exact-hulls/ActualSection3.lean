prelude
import RowClosure
import Case3
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk3_0 : SectionCertificate sec3 0 := True.intro
private theorem chunk3_1 : SectionCertificate sec3 1 := ⟨chunk3_0, by decide +kernel⟩
private theorem chunk3_2 : SectionCertificate sec3 2 := ⟨chunk3_1, by decide +kernel⟩
private theorem chunk3_3 : SectionCertificate sec3 3 := ⟨chunk3_2, by decide +kernel⟩
private theorem chunk3_4 : SectionCertificate sec3 4 := ⟨chunk3_3, by decide +kernel⟩
private theorem chunk3_5 : SectionCertificate sec3 5 := ⟨chunk3_4, by decide +kernel⟩
private theorem chunk3_6 : SectionCertificate sec3 6 := ⟨chunk3_5, by decide +kernel⟩
private theorem chunk3_7 : SectionCertificate sec3 7 := ⟨chunk3_6, by decide +kernel⟩
private theorem chunk3_8 : SectionCertificate sec3 8 := ⟨chunk3_7, by decide +kernel⟩
private theorem chunk3_9 : SectionCertificate sec3 9 := ⟨chunk3_8, by decide +kernel⟩
private theorem chunk3_10 : SectionCertificate sec3 10 := ⟨chunk3_9, by decide +kernel⟩
private theorem chunk3_11 : SectionCertificate sec3 11 := ⟨chunk3_10, by decide +kernel⟩
private theorem chunk3_12 : SectionCertificate sec3 12 := ⟨chunk3_11, by decide +kernel⟩
private theorem chunk3_13 : SectionCertificate sec3 13 := ⟨chunk3_12, by decide +kernel⟩
private theorem chunk3_14 : SectionCertificate sec3 14 := ⟨chunk3_13, by decide +kernel⟩
private theorem chunk3_15 : SectionCertificate sec3 15 := ⟨chunk3_14, by decide +kernel⟩
private theorem chunk3_16 : SectionCertificate sec3 16 := ⟨chunk3_15, by decide +kernel⟩
private theorem chunk3_17 : SectionCertificate sec3 17 := ⟨chunk3_16, by decide +kernel⟩
private theorem chunk3_18 : SectionCertificate sec3 18 := ⟨chunk3_17, by decide +kernel⟩
private theorem chunk3_19 : SectionCertificate sec3 19 := ⟨chunk3_18, by decide +kernel⟩
private theorem chunk3_20 : SectionCertificate sec3 20 := ⟨chunk3_19, by decide +kernel⟩
private theorem chunk3_21 : SectionCertificate sec3 21 := ⟨chunk3_20, by decide +kernel⟩
private theorem chunk3_22 : SectionCertificate sec3 22 := ⟨chunk3_21, by decide +kernel⟩
private theorem chunk3_23 : SectionCertificate sec3 23 := ⟨chunk3_22, by decide +kernel⟩
private theorem chunk3_24 : SectionCertificate sec3 24 := ⟨chunk3_23, by decide +kernel⟩
private theorem chunk3_25 : SectionCertificate sec3 25 := ⟨chunk3_24, by decide +kernel⟩
private theorem chunk3_26 : SectionCertificate sec3 26 := ⟨chunk3_25, by decide +kernel⟩
private theorem chunk3_27 : SectionCertificate sec3 27 := ⟨chunk3_26, by decide +kernel⟩
private theorem chunk3_28 : SectionCertificate sec3 28 := ⟨chunk3_27, by decide +kernel⟩
private theorem chunk3_29 : SectionCertificate sec3 29 := ⟨chunk3_28, by decide +kernel⟩
private theorem chunk3_30 : SectionCertificate sec3 30 := ⟨chunk3_29, by decide +kernel⟩
private theorem chunk3_31 : SectionCertificate sec3 31 := ⟨chunk3_30, by decide +kernel⟩
private theorem chunk3_32 : SectionCertificate sec3 32 := ⟨chunk3_31, by decide +kernel⟩
private theorem chunk3_33 : SectionCertificate sec3 33 := ⟨chunk3_32, by decide +kernel⟩
private theorem chunk3_34 : SectionCertificate sec3 34 := ⟨chunk3_33, by decide +kernel⟩
private theorem chunk3_35 : SectionCertificate sec3 35 := ⟨chunk3_34, by decide +kernel⟩
private theorem chunk3_36 : SectionCertificate sec3 36 := ⟨chunk3_35, by decide +kernel⟩
private theorem chunk3_37 : SectionCertificate sec3 37 := ⟨chunk3_36, by decide +kernel⟩
private theorem chunk3_38 : SectionCertificate sec3 38 := ⟨chunk3_37, by decide +kernel⟩
private theorem chunk3_39 : SectionCertificate sec3 39 := ⟨chunk3_38, by decide +kernel⟩
private theorem chunk3_40 : SectionCertificate sec3 40 := ⟨chunk3_39, by decide +kernel⟩
private theorem chunk3_41 : SectionCertificate sec3 41 := ⟨chunk3_40, by decide +kernel⟩
private theorem chunk3_42 : SectionCertificate sec3 42 := ⟨chunk3_41, by decide +kernel⟩
private theorem chunk3_43 : SectionCertificate sec3 43 := ⟨chunk3_42, by decide +kernel⟩
private theorem chunk3_44 : SectionCertificate sec3 44 := ⟨chunk3_43, by decide +kernel⟩
private theorem chunk3_45 : SectionCertificate sec3 45 := ⟨chunk3_44, by decide +kernel⟩
private theorem chunk3_46 : SectionCertificate sec3 46 := ⟨chunk3_45, by decide +kernel⟩
private theorem chunk3_47 : SectionCertificate sec3 47 := ⟨chunk3_46, by decide +kernel⟩
private theorem chunk3_48 : SectionCertificate sec3 48 := ⟨chunk3_47, by decide +kernel⟩
private theorem chunk3_49 : SectionCertificate sec3 49 := ⟨chunk3_48, by decide +kernel⟩
private theorem chunk3_50 : SectionCertificate sec3 50 := ⟨chunk3_49, by decide +kernel⟩
private theorem chunk3_51 : SectionCertificate sec3 51 := ⟨chunk3_50, by decide +kernel⟩
private theorem chunk3_52 : SectionCertificate sec3 52 := ⟨chunk3_51, by decide +kernel⟩
private theorem chunk3_53 : SectionCertificate sec3 53 := ⟨chunk3_52, by decide +kernel⟩
private theorem chunk3_54 : SectionCertificate sec3 54 := ⟨chunk3_53, by decide +kernel⟩
private theorem chunk3_55 : SectionCertificate sec3 55 := ⟨chunk3_54, by decide +kernel⟩
private theorem chunk3_56 : SectionCertificate sec3 56 := ⟨chunk3_55, by decide +kernel⟩
private theorem chunk3_57 : SectionCertificate sec3 57 := ⟨chunk3_56, by decide +kernel⟩
private theorem chunk3_58 : SectionCertificate sec3 58 := ⟨chunk3_57, by decide +kernel⟩
private theorem chunk3_59 : SectionCertificate sec3 59 := ⟨chunk3_58, by decide +kernel⟩
private theorem chunk3_60 : SectionCertificate sec3 60 := ⟨chunk3_59, by decide +kernel⟩
private theorem chunk3_61 : SectionCertificate sec3 61 := ⟨chunk3_60, by decide +kernel⟩
private theorem chunk3_62 : SectionCertificate sec3 62 := ⟨chunk3_61, by decide +kernel⟩
private theorem chunk3_63 : SectionCertificate sec3 63 := ⟨chunk3_62, by decide +kernel⟩
private theorem chunk3_64 : SectionCertificate sec3 64 := ⟨chunk3_63, by decide +kernel⟩
private theorem chunk3_65 : SectionCertificate sec3 65 := ⟨chunk3_64, by decide +kernel⟩
private theorem chunk3_66 : SectionCertificate sec3 66 := ⟨chunk3_65, by decide +kernel⟩
private theorem chunk3_67 : SectionCertificate sec3 67 := ⟨chunk3_66, by decide +kernel⟩
private theorem chunk3_68 : SectionCertificate sec3 68 := ⟨chunk3_67, by decide +kernel⟩
private theorem chunk3_69 : SectionCertificate sec3 69 := ⟨chunk3_68, by decide +kernel⟩
private theorem chunk3_70 : SectionCertificate sec3 70 := ⟨chunk3_69, by decide +kernel⟩
private theorem chunk3_71 : SectionCertificate sec3 71 := ⟨chunk3_70, by decide +kernel⟩
private theorem chunk3_72 : SectionCertificate sec3 72 := ⟨chunk3_71, by decide +kernel⟩
private theorem chunk3_73 : SectionCertificate sec3 73 := ⟨chunk3_72, by decide +kernel⟩
private theorem chunk3_74 : SectionCertificate sec3 74 := ⟨chunk3_73, by decide +kernel⟩
private theorem chunk3_75 : SectionCertificate sec3 75 := ⟨chunk3_74, by decide +kernel⟩
private theorem chunk3_76 : SectionCertificate sec3 76 := ⟨chunk3_75, by decide +kernel⟩
private theorem chunk3_77 : SectionCertificate sec3 77 := ⟨chunk3_76, by decide +kernel⟩
private theorem chunk3_78 : SectionCertificate sec3 78 := ⟨chunk3_77, by decide +kernel⟩
private theorem chunk3_79 : SectionCertificate sec3 79 := ⟨chunk3_78, by decide +kernel⟩
private theorem chunk3_80 : SectionCertificate sec3 80 := ⟨chunk3_79, by decide +kernel⟩
private theorem chunk3_81 : SectionCertificate sec3 81 := ⟨chunk3_80, by decide +kernel⟩
private theorem chunk3_82 : SectionCertificate sec3 82 := ⟨chunk3_81, by decide +kernel⟩
private theorem chunk3_83 : SectionCertificate sec3 83 := ⟨chunk3_82, by decide +kernel⟩
private theorem chunk3_84 : SectionCertificate sec3 84 := ⟨chunk3_83, by decide +kernel⟩
private theorem chunk3_85 : SectionCertificate sec3 85 := ⟨chunk3_84, by decide +kernel⟩
private theorem chunk3_86 : SectionCertificate sec3 86 := ⟨chunk3_85, by decide +kernel⟩
private theorem chunk3_87 : SectionCertificate sec3 87 := ⟨chunk3_86, by decide +kernel⟩
private theorem chunk3_88 : SectionCertificate sec3 88 := ⟨chunk3_87, by decide +kernel⟩
private theorem chunk3_89 : SectionCertificate sec3 89 := ⟨chunk3_88, by decide +kernel⟩
private theorem chunk3_90 : SectionCertificate sec3 90 := ⟨chunk3_89, by decide +kernel⟩
private theorem chunk3_91 : SectionCertificate sec3 91 := ⟨chunk3_90, by decide +kernel⟩
private theorem chunk3_92 : SectionCertificate sec3 92 := ⟨chunk3_91, by decide +kernel⟩
private theorem chunk3_93 : SectionCertificate sec3 93 := ⟨chunk3_92, by decide +kernel⟩
private theorem chunk3_94 : SectionCertificate sec3 94 := ⟨chunk3_93, by decide +kernel⟩
private theorem chunk3_95 : SectionCertificate sec3 95 := ⟨chunk3_94, by decide +kernel⟩
private theorem chunk3_96 : SectionCertificate sec3 96 := ⟨chunk3_95, by decide +kernel⟩
private theorem chunk3_97 : SectionCertificate sec3 97 := ⟨chunk3_96, by decide +kernel⟩
private theorem chunk3_98 : SectionCertificate sec3 98 := ⟨chunk3_97, by decide +kernel⟩
private theorem chunk3_99 : SectionCertificate sec3 99 := ⟨chunk3_98, by decide +kernel⟩
private theorem chunk3_100 : SectionCertificate sec3 100 := ⟨chunk3_99, by decide +kernel⟩
private theorem chunk3_101 : SectionCertificate sec3 101 := ⟨chunk3_100, by decide +kernel⟩
private theorem chunk3_102 : SectionCertificate sec3 102 := ⟨chunk3_101, by decide +kernel⟩
private theorem chunk3_103 : SectionCertificate sec3 103 := ⟨chunk3_102, by decide +kernel⟩
private theorem chunk3_104 : SectionCertificate sec3 104 := ⟨chunk3_103, by decide +kernel⟩
private theorem chunk3_105 : SectionCertificate sec3 105 := ⟨chunk3_104, by decide +kernel⟩
private theorem chunk3_106 : SectionCertificate sec3 106 := ⟨chunk3_105, by decide +kernel⟩
private theorem chunk3_107 : SectionCertificate sec3 107 := ⟨chunk3_106, by decide +kernel⟩
private theorem chunk3_108 : SectionCertificate sec3 108 := ⟨chunk3_107, by decide +kernel⟩
private theorem chunk3_109 : SectionCertificate sec3 109 := ⟨chunk3_108, by decide +kernel⟩
private theorem chunk3_110 : SectionCertificate sec3 110 := ⟨chunk3_109, by decide +kernel⟩
private theorem chunk3_111 : SectionCertificate sec3 111 := ⟨chunk3_110, by decide +kernel⟩
private theorem chunk3_112 : SectionCertificate sec3 112 := ⟨chunk3_111, by decide +kernel⟩
private theorem chunk3_113 : SectionCertificate sec3 113 := ⟨chunk3_112, by decide +kernel⟩
private theorem chunk3_114 : SectionCertificate sec3 114 := ⟨chunk3_113, by decide +kernel⟩
private theorem chunk3_115 : SectionCertificate sec3 115 := ⟨chunk3_114, by decide +kernel⟩
private theorem chunk3_116 : SectionCertificate sec3 116 := ⟨chunk3_115, by decide +kernel⟩
private theorem chunk3_117 : SectionCertificate sec3 117 := ⟨chunk3_116, by decide +kernel⟩
private theorem chunk3_118 : SectionCertificate sec3 118 := ⟨chunk3_117, by decide +kernel⟩
private theorem chunk3_119 : SectionCertificate sec3 119 := ⟨chunk3_118, by decide +kernel⟩
private theorem chunk3_120 : SectionCertificate sec3 120 := ⟨chunk3_119, by decide +kernel⟩
private theorem chunk3_121 : SectionCertificate sec3 121 := ⟨chunk3_120, by decide +kernel⟩
private theorem chunk3_122 : SectionCertificate sec3 122 := ⟨chunk3_121, by decide +kernel⟩
private theorem chunk3_123 : SectionCertificate sec3 123 := ⟨chunk3_122, by decide +kernel⟩
private theorem chunk3_124 : SectionCertificate sec3 124 := ⟨chunk3_123, by decide +kernel⟩
private theorem chunk3_125 : SectionCertificate sec3 125 := ⟨chunk3_124, by decide +kernel⟩
private theorem chunk3_126 : SectionCertificate sec3 126 := ⟨chunk3_125, by decide +kernel⟩
private theorem chunk3_127 : SectionCertificate sec3 127 := ⟨chunk3_126, by decide +kernel⟩
private theorem chunk3_128 : SectionCertificate sec3 128 := ⟨chunk3_127, by decide +kernel⟩
private theorem chunk3_129 : SectionCertificate sec3 129 := ⟨chunk3_128, by decide +kernel⟩
private theorem chunk3_130 : SectionCertificate sec3 130 := ⟨chunk3_129, by decide +kernel⟩
private theorem chunk3_131 : SectionCertificate sec3 131 := ⟨chunk3_130, by decide +kernel⟩
private theorem chunk3_132 : SectionCertificate sec3 132 := ⟨chunk3_131, by decide +kernel⟩
private theorem chunk3_133 : SectionCertificate sec3 133 := ⟨chunk3_132, by decide +kernel⟩
private theorem chunk3_134 : SectionCertificate sec3 134 := ⟨chunk3_133, by decide +kernel⟩
private theorem chunk3_135 : SectionCertificate sec3 135 := ⟨chunk3_134, by decide +kernel⟩
private theorem chunk3_136 : SectionCertificate sec3 136 := ⟨chunk3_135, by decide +kernel⟩
private theorem chunk3_137 : SectionCertificate sec3 137 := ⟨chunk3_136, by decide +kernel⟩
private theorem chunk3_138 : SectionCertificate sec3 138 := ⟨chunk3_137, by decide +kernel⟩
private theorem chunk3_139 : SectionCertificate sec3 139 := ⟨chunk3_138, by decide +kernel⟩
private theorem chunk3_140 : SectionCertificate sec3 140 := ⟨chunk3_139, by decide +kernel⟩
private theorem chunk3_141 : SectionCertificate sec3 141 := ⟨chunk3_140, by decide +kernel⟩

theorem closedActualSection3 : ClosedInTable (fun x => x ∈ sec3) := closedInTableOfCertificate chunk3_141

theorem generateActual3 {P : Nat → Prop} (closed : ClosedInTable P) (p1 : P 1) (p4 : P 4) (p6 : P 6) :
    ∀ x ∈ sec3, P x := by
  have p9 : P 9 := (closed 4 (by decide +kernel) 3 (by decide +kernel)).1 p1 p4
  have p17 : P 17 := (closed 4 (by decide +kernel) 5 (by decide +kernel)).1 p1 p6
  have p29 : P 29 := (closed 16 (by decide +kernel) 4 (by decide +kernel)).1 p4 p6
  have p34 : P 34 := (closed 5 (by decide +kernel) 2 (by decide +kernel)).1 p1 p29
  have p67 : P 67 := (closed 16 (by decide +kernel) 10 (by decide +kernel)).1 p4 p17
  have p69 : P 69 := (closed 33 (by decide +kernel) 8 (by decide +kernel)).1 p9 p17
  have p32 : P 32 := (closed 34 (by decide +kernel) 1 (by decide +kernel)).1 p9 p29
  have p71 : P 71 := (closed 55 (by decide +kernel) 2 (by decide +kernel)).1 p17 p29
  have p73 : P 73 := (closed 17 (by decide +kernel) 6 (by decide +kernel)).1 p4 p34
  have p75 : P 75 := (closed 17 (by decide +kernel) 4 (by decide +kernel)).1 p4 p32
  intro x hx
  simp only [sec3,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection3
#print axioms generateActual3
end W247.Cube
