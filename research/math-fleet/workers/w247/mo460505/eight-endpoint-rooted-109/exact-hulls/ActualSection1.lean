prelude
import RowClosure
import Case1
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk1_0 : SectionCertificate sec1 0 := True.intro
private theorem chunk1_1 : SectionCertificate sec1 1 := ⟨chunk1_0, by decide +kernel⟩
private theorem chunk1_2 : SectionCertificate sec1 2 := ⟨chunk1_1, by decide +kernel⟩
private theorem chunk1_3 : SectionCertificate sec1 3 := ⟨chunk1_2, by decide +kernel⟩
private theorem chunk1_4 : SectionCertificate sec1 4 := ⟨chunk1_3, by decide +kernel⟩
private theorem chunk1_5 : SectionCertificate sec1 5 := ⟨chunk1_4, by decide +kernel⟩
private theorem chunk1_6 : SectionCertificate sec1 6 := ⟨chunk1_5, by decide +kernel⟩
private theorem chunk1_7 : SectionCertificate sec1 7 := ⟨chunk1_6, by decide +kernel⟩
private theorem chunk1_8 : SectionCertificate sec1 8 := ⟨chunk1_7, by decide +kernel⟩
private theorem chunk1_9 : SectionCertificate sec1 9 := ⟨chunk1_8, by decide +kernel⟩
private theorem chunk1_10 : SectionCertificate sec1 10 := ⟨chunk1_9, by decide +kernel⟩
private theorem chunk1_11 : SectionCertificate sec1 11 := ⟨chunk1_10, by decide +kernel⟩
private theorem chunk1_12 : SectionCertificate sec1 12 := ⟨chunk1_11, by decide +kernel⟩
private theorem chunk1_13 : SectionCertificate sec1 13 := ⟨chunk1_12, by decide +kernel⟩
private theorem chunk1_14 : SectionCertificate sec1 14 := ⟨chunk1_13, by decide +kernel⟩
private theorem chunk1_15 : SectionCertificate sec1 15 := ⟨chunk1_14, by decide +kernel⟩
private theorem chunk1_16 : SectionCertificate sec1 16 := ⟨chunk1_15, by decide +kernel⟩
private theorem chunk1_17 : SectionCertificate sec1 17 := ⟨chunk1_16, by decide +kernel⟩
private theorem chunk1_18 : SectionCertificate sec1 18 := ⟨chunk1_17, by decide +kernel⟩
private theorem chunk1_19 : SectionCertificate sec1 19 := ⟨chunk1_18, by decide +kernel⟩
private theorem chunk1_20 : SectionCertificate sec1 20 := ⟨chunk1_19, by decide +kernel⟩
private theorem chunk1_21 : SectionCertificate sec1 21 := ⟨chunk1_20, by decide +kernel⟩
private theorem chunk1_22 : SectionCertificate sec1 22 := ⟨chunk1_21, by decide +kernel⟩
private theorem chunk1_23 : SectionCertificate sec1 23 := ⟨chunk1_22, by decide +kernel⟩
private theorem chunk1_24 : SectionCertificate sec1 24 := ⟨chunk1_23, by decide +kernel⟩
private theorem chunk1_25 : SectionCertificate sec1 25 := ⟨chunk1_24, by decide +kernel⟩
private theorem chunk1_26 : SectionCertificate sec1 26 := ⟨chunk1_25, by decide +kernel⟩
private theorem chunk1_27 : SectionCertificate sec1 27 := ⟨chunk1_26, by decide +kernel⟩
private theorem chunk1_28 : SectionCertificate sec1 28 := ⟨chunk1_27, by decide +kernel⟩
private theorem chunk1_29 : SectionCertificate sec1 29 := ⟨chunk1_28, by decide +kernel⟩
private theorem chunk1_30 : SectionCertificate sec1 30 := ⟨chunk1_29, by decide +kernel⟩
private theorem chunk1_31 : SectionCertificate sec1 31 := ⟨chunk1_30, by decide +kernel⟩
private theorem chunk1_32 : SectionCertificate sec1 32 := ⟨chunk1_31, by decide +kernel⟩
private theorem chunk1_33 : SectionCertificate sec1 33 := ⟨chunk1_32, by decide +kernel⟩
private theorem chunk1_34 : SectionCertificate sec1 34 := ⟨chunk1_33, by decide +kernel⟩
private theorem chunk1_35 : SectionCertificate sec1 35 := ⟨chunk1_34, by decide +kernel⟩
private theorem chunk1_36 : SectionCertificate sec1 36 := ⟨chunk1_35, by decide +kernel⟩
private theorem chunk1_37 : SectionCertificate sec1 37 := ⟨chunk1_36, by decide +kernel⟩
private theorem chunk1_38 : SectionCertificate sec1 38 := ⟨chunk1_37, by decide +kernel⟩
private theorem chunk1_39 : SectionCertificate sec1 39 := ⟨chunk1_38, by decide +kernel⟩
private theorem chunk1_40 : SectionCertificate sec1 40 := ⟨chunk1_39, by decide +kernel⟩
private theorem chunk1_41 : SectionCertificate sec1 41 := ⟨chunk1_40, by decide +kernel⟩
private theorem chunk1_42 : SectionCertificate sec1 42 := ⟨chunk1_41, by decide +kernel⟩
private theorem chunk1_43 : SectionCertificate sec1 43 := ⟨chunk1_42, by decide +kernel⟩
private theorem chunk1_44 : SectionCertificate sec1 44 := ⟨chunk1_43, by decide +kernel⟩
private theorem chunk1_45 : SectionCertificate sec1 45 := ⟨chunk1_44, by decide +kernel⟩
private theorem chunk1_46 : SectionCertificate sec1 46 := ⟨chunk1_45, by decide +kernel⟩
private theorem chunk1_47 : SectionCertificate sec1 47 := ⟨chunk1_46, by decide +kernel⟩
private theorem chunk1_48 : SectionCertificate sec1 48 := ⟨chunk1_47, by decide +kernel⟩
private theorem chunk1_49 : SectionCertificate sec1 49 := ⟨chunk1_48, by decide +kernel⟩
private theorem chunk1_50 : SectionCertificate sec1 50 := ⟨chunk1_49, by decide +kernel⟩
private theorem chunk1_51 : SectionCertificate sec1 51 := ⟨chunk1_50, by decide +kernel⟩
private theorem chunk1_52 : SectionCertificate sec1 52 := ⟨chunk1_51, by decide +kernel⟩
private theorem chunk1_53 : SectionCertificate sec1 53 := ⟨chunk1_52, by decide +kernel⟩
private theorem chunk1_54 : SectionCertificate sec1 54 := ⟨chunk1_53, by decide +kernel⟩
private theorem chunk1_55 : SectionCertificate sec1 55 := ⟨chunk1_54, by decide +kernel⟩
private theorem chunk1_56 : SectionCertificate sec1 56 := ⟨chunk1_55, by decide +kernel⟩
private theorem chunk1_57 : SectionCertificate sec1 57 := ⟨chunk1_56, by decide +kernel⟩
private theorem chunk1_58 : SectionCertificate sec1 58 := ⟨chunk1_57, by decide +kernel⟩
private theorem chunk1_59 : SectionCertificate sec1 59 := ⟨chunk1_58, by decide +kernel⟩
private theorem chunk1_60 : SectionCertificate sec1 60 := ⟨chunk1_59, by decide +kernel⟩
private theorem chunk1_61 : SectionCertificate sec1 61 := ⟨chunk1_60, by decide +kernel⟩
private theorem chunk1_62 : SectionCertificate sec1 62 := ⟨chunk1_61, by decide +kernel⟩
private theorem chunk1_63 : SectionCertificate sec1 63 := ⟨chunk1_62, by decide +kernel⟩
private theorem chunk1_64 : SectionCertificate sec1 64 := ⟨chunk1_63, by decide +kernel⟩
private theorem chunk1_65 : SectionCertificate sec1 65 := ⟨chunk1_64, by decide +kernel⟩
private theorem chunk1_66 : SectionCertificate sec1 66 := ⟨chunk1_65, by decide +kernel⟩
private theorem chunk1_67 : SectionCertificate sec1 67 := ⟨chunk1_66, by decide +kernel⟩
private theorem chunk1_68 : SectionCertificate sec1 68 := ⟨chunk1_67, by decide +kernel⟩
private theorem chunk1_69 : SectionCertificate sec1 69 := ⟨chunk1_68, by decide +kernel⟩
private theorem chunk1_70 : SectionCertificate sec1 70 := ⟨chunk1_69, by decide +kernel⟩
private theorem chunk1_71 : SectionCertificate sec1 71 := ⟨chunk1_70, by decide +kernel⟩
private theorem chunk1_72 : SectionCertificate sec1 72 := ⟨chunk1_71, by decide +kernel⟩
private theorem chunk1_73 : SectionCertificate sec1 73 := ⟨chunk1_72, by decide +kernel⟩
private theorem chunk1_74 : SectionCertificate sec1 74 := ⟨chunk1_73, by decide +kernel⟩
private theorem chunk1_75 : SectionCertificate sec1 75 := ⟨chunk1_74, by decide +kernel⟩
private theorem chunk1_76 : SectionCertificate sec1 76 := ⟨chunk1_75, by decide +kernel⟩
private theorem chunk1_77 : SectionCertificate sec1 77 := ⟨chunk1_76, by decide +kernel⟩
private theorem chunk1_78 : SectionCertificate sec1 78 := ⟨chunk1_77, by decide +kernel⟩
private theorem chunk1_79 : SectionCertificate sec1 79 := ⟨chunk1_78, by decide +kernel⟩
private theorem chunk1_80 : SectionCertificate sec1 80 := ⟨chunk1_79, by decide +kernel⟩
private theorem chunk1_81 : SectionCertificate sec1 81 := ⟨chunk1_80, by decide +kernel⟩
private theorem chunk1_82 : SectionCertificate sec1 82 := ⟨chunk1_81, by decide +kernel⟩
private theorem chunk1_83 : SectionCertificate sec1 83 := ⟨chunk1_82, by decide +kernel⟩
private theorem chunk1_84 : SectionCertificate sec1 84 := ⟨chunk1_83, by decide +kernel⟩
private theorem chunk1_85 : SectionCertificate sec1 85 := ⟨chunk1_84, by decide +kernel⟩
private theorem chunk1_86 : SectionCertificate sec1 86 := ⟨chunk1_85, by decide +kernel⟩
private theorem chunk1_87 : SectionCertificate sec1 87 := ⟨chunk1_86, by decide +kernel⟩
private theorem chunk1_88 : SectionCertificate sec1 88 := ⟨chunk1_87, by decide +kernel⟩
private theorem chunk1_89 : SectionCertificate sec1 89 := ⟨chunk1_88, by decide +kernel⟩
private theorem chunk1_90 : SectionCertificate sec1 90 := ⟨chunk1_89, by decide +kernel⟩
private theorem chunk1_91 : SectionCertificate sec1 91 := ⟨chunk1_90, by decide +kernel⟩
private theorem chunk1_92 : SectionCertificate sec1 92 := ⟨chunk1_91, by decide +kernel⟩
private theorem chunk1_93 : SectionCertificate sec1 93 := ⟨chunk1_92, by decide +kernel⟩
private theorem chunk1_94 : SectionCertificate sec1 94 := ⟨chunk1_93, by decide +kernel⟩
private theorem chunk1_95 : SectionCertificate sec1 95 := ⟨chunk1_94, by decide +kernel⟩
private theorem chunk1_96 : SectionCertificate sec1 96 := ⟨chunk1_95, by decide +kernel⟩
private theorem chunk1_97 : SectionCertificate sec1 97 := ⟨chunk1_96, by decide +kernel⟩
private theorem chunk1_98 : SectionCertificate sec1 98 := ⟨chunk1_97, by decide +kernel⟩
private theorem chunk1_99 : SectionCertificate sec1 99 := ⟨chunk1_98, by decide +kernel⟩
private theorem chunk1_100 : SectionCertificate sec1 100 := ⟨chunk1_99, by decide +kernel⟩
private theorem chunk1_101 : SectionCertificate sec1 101 := ⟨chunk1_100, by decide +kernel⟩
private theorem chunk1_102 : SectionCertificate sec1 102 := ⟨chunk1_101, by decide +kernel⟩
private theorem chunk1_103 : SectionCertificate sec1 103 := ⟨chunk1_102, by decide +kernel⟩
private theorem chunk1_104 : SectionCertificate sec1 104 := ⟨chunk1_103, by decide +kernel⟩
private theorem chunk1_105 : SectionCertificate sec1 105 := ⟨chunk1_104, by decide +kernel⟩
private theorem chunk1_106 : SectionCertificate sec1 106 := ⟨chunk1_105, by decide +kernel⟩
private theorem chunk1_107 : SectionCertificate sec1 107 := ⟨chunk1_106, by decide +kernel⟩
private theorem chunk1_108 : SectionCertificate sec1 108 := ⟨chunk1_107, by decide +kernel⟩
private theorem chunk1_109 : SectionCertificate sec1 109 := ⟨chunk1_108, by decide +kernel⟩
private theorem chunk1_110 : SectionCertificate sec1 110 := ⟨chunk1_109, by decide +kernel⟩
private theorem chunk1_111 : SectionCertificate sec1 111 := ⟨chunk1_110, by decide +kernel⟩
private theorem chunk1_112 : SectionCertificate sec1 112 := ⟨chunk1_111, by decide +kernel⟩
private theorem chunk1_113 : SectionCertificate sec1 113 := ⟨chunk1_112, by decide +kernel⟩
private theorem chunk1_114 : SectionCertificate sec1 114 := ⟨chunk1_113, by decide +kernel⟩
private theorem chunk1_115 : SectionCertificate sec1 115 := ⟨chunk1_114, by decide +kernel⟩
private theorem chunk1_116 : SectionCertificate sec1 116 := ⟨chunk1_115, by decide +kernel⟩
private theorem chunk1_117 : SectionCertificate sec1 117 := ⟨chunk1_116, by decide +kernel⟩
private theorem chunk1_118 : SectionCertificate sec1 118 := ⟨chunk1_117, by decide +kernel⟩
private theorem chunk1_119 : SectionCertificate sec1 119 := ⟨chunk1_118, by decide +kernel⟩
private theorem chunk1_120 : SectionCertificate sec1 120 := ⟨chunk1_119, by decide +kernel⟩
private theorem chunk1_121 : SectionCertificate sec1 121 := ⟨chunk1_120, by decide +kernel⟩
private theorem chunk1_122 : SectionCertificate sec1 122 := ⟨chunk1_121, by decide +kernel⟩
private theorem chunk1_123 : SectionCertificate sec1 123 := ⟨chunk1_122, by decide +kernel⟩
private theorem chunk1_124 : SectionCertificate sec1 124 := ⟨chunk1_123, by decide +kernel⟩
private theorem chunk1_125 : SectionCertificate sec1 125 := ⟨chunk1_124, by decide +kernel⟩
private theorem chunk1_126 : SectionCertificate sec1 126 := ⟨chunk1_125, by decide +kernel⟩
private theorem chunk1_127 : SectionCertificate sec1 127 := ⟨chunk1_126, by decide +kernel⟩
private theorem chunk1_128 : SectionCertificate sec1 128 := ⟨chunk1_127, by decide +kernel⟩
private theorem chunk1_129 : SectionCertificate sec1 129 := ⟨chunk1_128, by decide +kernel⟩
private theorem chunk1_130 : SectionCertificate sec1 130 := ⟨chunk1_129, by decide +kernel⟩
private theorem chunk1_131 : SectionCertificate sec1 131 := ⟨chunk1_130, by decide +kernel⟩
private theorem chunk1_132 : SectionCertificate sec1 132 := ⟨chunk1_131, by decide +kernel⟩
private theorem chunk1_133 : SectionCertificate sec1 133 := ⟨chunk1_132, by decide +kernel⟩
private theorem chunk1_134 : SectionCertificate sec1 134 := ⟨chunk1_133, by decide +kernel⟩
private theorem chunk1_135 : SectionCertificate sec1 135 := ⟨chunk1_134, by decide +kernel⟩
private theorem chunk1_136 : SectionCertificate sec1 136 := ⟨chunk1_135, by decide +kernel⟩
private theorem chunk1_137 : SectionCertificate sec1 137 := ⟨chunk1_136, by decide +kernel⟩
private theorem chunk1_138 : SectionCertificate sec1 138 := ⟨chunk1_137, by decide +kernel⟩
private theorem chunk1_139 : SectionCertificate sec1 139 := ⟨chunk1_138, by decide +kernel⟩
private theorem chunk1_140 : SectionCertificate sec1 140 := ⟨chunk1_139, by decide +kernel⟩
private theorem chunk1_141 : SectionCertificate sec1 141 := ⟨chunk1_140, by decide +kernel⟩

theorem closedActualSection1 : ClosedInTable (fun x => x ∈ sec1) := closedInTableOfCertificate chunk1_141

theorem generateActual1 {P : Nat → Prop} (closed : ClosedInTable P) (p1 : P 1) (p3 : P 3) (p6 : P 6) :
    ∀ x ∈ sec1, P x := by
  have p7 : P 7 := (closed 4 (by decide +kernel) 2 (by decide +kernel)).1 p1 p3
  have p17 : P 17 := (closed 4 (by decide +kernel) 5 (by decide +kernel)).1 p1 p6
  have p25 : P 25 := (closed 12 (by decide +kernel) 5 (by decide +kernel)).1 p3 p6
  have p45 : P 45 := (closed 4 (by decide +kernel) 14 (by decide +kernel)).1 p1 p25
  have p47 : P 47 := (closed 12 (by decide +kernel) 11 (by decide +kernel)).1 p3 p17
  have p49 : P 49 := (closed 28 (by decide +kernel) 0 (by decide +kernel)).1 p7 p17
  have p40 : P 40 := (closed 28 (by decide +kernel) 6 (by decide +kernel)).1 p7 p25
  have p51 : P 51 := (closed 55 (by decide +kernel) 0 (by decide +kernel)).1 p17 p25
  have p53 : P 53 := (closed 13 (by decide +kernel) 12 (by decide +kernel)).1 p3 p45
  have p36 : P 36 := (closed 13 (by decide +kernel) 7 (by decide +kernel)).2.1 p3 p40
  intro x hx
  simp only [sec1,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection1
#print axioms generateActual1
end W247.Cube
