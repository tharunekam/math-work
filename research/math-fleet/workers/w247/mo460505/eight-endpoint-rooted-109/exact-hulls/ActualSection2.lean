prelude
import RowClosure
import Case2
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk2_0 : SectionCertificate sec2 0 := True.intro
private theorem chunk2_1 : SectionCertificate sec2 1 := ⟨chunk2_0, by decide +kernel⟩
private theorem chunk2_2 : SectionCertificate sec2 2 := ⟨chunk2_1, by decide +kernel⟩
private theorem chunk2_3 : SectionCertificate sec2 3 := ⟨chunk2_2, by decide +kernel⟩
private theorem chunk2_4 : SectionCertificate sec2 4 := ⟨chunk2_3, by decide +kernel⟩
private theorem chunk2_5 : SectionCertificate sec2 5 := ⟨chunk2_4, by decide +kernel⟩
private theorem chunk2_6 : SectionCertificate sec2 6 := ⟨chunk2_5, by decide +kernel⟩
private theorem chunk2_7 : SectionCertificate sec2 7 := ⟨chunk2_6, by decide +kernel⟩
private theorem chunk2_8 : SectionCertificate sec2 8 := ⟨chunk2_7, by decide +kernel⟩
private theorem chunk2_9 : SectionCertificate sec2 9 := ⟨chunk2_8, by decide +kernel⟩
private theorem chunk2_10 : SectionCertificate sec2 10 := ⟨chunk2_9, by decide +kernel⟩
private theorem chunk2_11 : SectionCertificate sec2 11 := ⟨chunk2_10, by decide +kernel⟩
private theorem chunk2_12 : SectionCertificate sec2 12 := ⟨chunk2_11, by decide +kernel⟩
private theorem chunk2_13 : SectionCertificate sec2 13 := ⟨chunk2_12, by decide +kernel⟩
private theorem chunk2_14 : SectionCertificate sec2 14 := ⟨chunk2_13, by decide +kernel⟩
private theorem chunk2_15 : SectionCertificate sec2 15 := ⟨chunk2_14, by decide +kernel⟩
private theorem chunk2_16 : SectionCertificate sec2 16 := ⟨chunk2_15, by decide +kernel⟩
private theorem chunk2_17 : SectionCertificate sec2 17 := ⟨chunk2_16, by decide +kernel⟩
private theorem chunk2_18 : SectionCertificate sec2 18 := ⟨chunk2_17, by decide +kernel⟩
private theorem chunk2_19 : SectionCertificate sec2 19 := ⟨chunk2_18, by decide +kernel⟩
private theorem chunk2_20 : SectionCertificate sec2 20 := ⟨chunk2_19, by decide +kernel⟩
private theorem chunk2_21 : SectionCertificate sec2 21 := ⟨chunk2_20, by decide +kernel⟩
private theorem chunk2_22 : SectionCertificate sec2 22 := ⟨chunk2_21, by decide +kernel⟩
private theorem chunk2_23 : SectionCertificate sec2 23 := ⟨chunk2_22, by decide +kernel⟩
private theorem chunk2_24 : SectionCertificate sec2 24 := ⟨chunk2_23, by decide +kernel⟩
private theorem chunk2_25 : SectionCertificate sec2 25 := ⟨chunk2_24, by decide +kernel⟩
private theorem chunk2_26 : SectionCertificate sec2 26 := ⟨chunk2_25, by decide +kernel⟩
private theorem chunk2_27 : SectionCertificate sec2 27 := ⟨chunk2_26, by decide +kernel⟩
private theorem chunk2_28 : SectionCertificate sec2 28 := ⟨chunk2_27, by decide +kernel⟩
private theorem chunk2_29 : SectionCertificate sec2 29 := ⟨chunk2_28, by decide +kernel⟩
private theorem chunk2_30 : SectionCertificate sec2 30 := ⟨chunk2_29, by decide +kernel⟩
private theorem chunk2_31 : SectionCertificate sec2 31 := ⟨chunk2_30, by decide +kernel⟩
private theorem chunk2_32 : SectionCertificate sec2 32 := ⟨chunk2_31, by decide +kernel⟩
private theorem chunk2_33 : SectionCertificate sec2 33 := ⟨chunk2_32, by decide +kernel⟩
private theorem chunk2_34 : SectionCertificate sec2 34 := ⟨chunk2_33, by decide +kernel⟩
private theorem chunk2_35 : SectionCertificate sec2 35 := ⟨chunk2_34, by decide +kernel⟩
private theorem chunk2_36 : SectionCertificate sec2 36 := ⟨chunk2_35, by decide +kernel⟩
private theorem chunk2_37 : SectionCertificate sec2 37 := ⟨chunk2_36, by decide +kernel⟩
private theorem chunk2_38 : SectionCertificate sec2 38 := ⟨chunk2_37, by decide +kernel⟩
private theorem chunk2_39 : SectionCertificate sec2 39 := ⟨chunk2_38, by decide +kernel⟩
private theorem chunk2_40 : SectionCertificate sec2 40 := ⟨chunk2_39, by decide +kernel⟩
private theorem chunk2_41 : SectionCertificate sec2 41 := ⟨chunk2_40, by decide +kernel⟩
private theorem chunk2_42 : SectionCertificate sec2 42 := ⟨chunk2_41, by decide +kernel⟩
private theorem chunk2_43 : SectionCertificate sec2 43 := ⟨chunk2_42, by decide +kernel⟩
private theorem chunk2_44 : SectionCertificate sec2 44 := ⟨chunk2_43, by decide +kernel⟩
private theorem chunk2_45 : SectionCertificate sec2 45 := ⟨chunk2_44, by decide +kernel⟩
private theorem chunk2_46 : SectionCertificate sec2 46 := ⟨chunk2_45, by decide +kernel⟩
private theorem chunk2_47 : SectionCertificate sec2 47 := ⟨chunk2_46, by decide +kernel⟩
private theorem chunk2_48 : SectionCertificate sec2 48 := ⟨chunk2_47, by decide +kernel⟩
private theorem chunk2_49 : SectionCertificate sec2 49 := ⟨chunk2_48, by decide +kernel⟩
private theorem chunk2_50 : SectionCertificate sec2 50 := ⟨chunk2_49, by decide +kernel⟩
private theorem chunk2_51 : SectionCertificate sec2 51 := ⟨chunk2_50, by decide +kernel⟩
private theorem chunk2_52 : SectionCertificate sec2 52 := ⟨chunk2_51, by decide +kernel⟩
private theorem chunk2_53 : SectionCertificate sec2 53 := ⟨chunk2_52, by decide +kernel⟩
private theorem chunk2_54 : SectionCertificate sec2 54 := ⟨chunk2_53, by decide +kernel⟩
private theorem chunk2_55 : SectionCertificate sec2 55 := ⟨chunk2_54, by decide +kernel⟩
private theorem chunk2_56 : SectionCertificate sec2 56 := ⟨chunk2_55, by decide +kernel⟩
private theorem chunk2_57 : SectionCertificate sec2 57 := ⟨chunk2_56, by decide +kernel⟩
private theorem chunk2_58 : SectionCertificate sec2 58 := ⟨chunk2_57, by decide +kernel⟩
private theorem chunk2_59 : SectionCertificate sec2 59 := ⟨chunk2_58, by decide +kernel⟩
private theorem chunk2_60 : SectionCertificate sec2 60 := ⟨chunk2_59, by decide +kernel⟩
private theorem chunk2_61 : SectionCertificate sec2 61 := ⟨chunk2_60, by decide +kernel⟩
private theorem chunk2_62 : SectionCertificate sec2 62 := ⟨chunk2_61, by decide +kernel⟩
private theorem chunk2_63 : SectionCertificate sec2 63 := ⟨chunk2_62, by decide +kernel⟩
private theorem chunk2_64 : SectionCertificate sec2 64 := ⟨chunk2_63, by decide +kernel⟩
private theorem chunk2_65 : SectionCertificate sec2 65 := ⟨chunk2_64, by decide +kernel⟩
private theorem chunk2_66 : SectionCertificate sec2 66 := ⟨chunk2_65, by decide +kernel⟩
private theorem chunk2_67 : SectionCertificate sec2 67 := ⟨chunk2_66, by decide +kernel⟩
private theorem chunk2_68 : SectionCertificate sec2 68 := ⟨chunk2_67, by decide +kernel⟩
private theorem chunk2_69 : SectionCertificate sec2 69 := ⟨chunk2_68, by decide +kernel⟩
private theorem chunk2_70 : SectionCertificate sec2 70 := ⟨chunk2_69, by decide +kernel⟩
private theorem chunk2_71 : SectionCertificate sec2 71 := ⟨chunk2_70, by decide +kernel⟩
private theorem chunk2_72 : SectionCertificate sec2 72 := ⟨chunk2_71, by decide +kernel⟩
private theorem chunk2_73 : SectionCertificate sec2 73 := ⟨chunk2_72, by decide +kernel⟩
private theorem chunk2_74 : SectionCertificate sec2 74 := ⟨chunk2_73, by decide +kernel⟩
private theorem chunk2_75 : SectionCertificate sec2 75 := ⟨chunk2_74, by decide +kernel⟩
private theorem chunk2_76 : SectionCertificate sec2 76 := ⟨chunk2_75, by decide +kernel⟩
private theorem chunk2_77 : SectionCertificate sec2 77 := ⟨chunk2_76, by decide +kernel⟩
private theorem chunk2_78 : SectionCertificate sec2 78 := ⟨chunk2_77, by decide +kernel⟩
private theorem chunk2_79 : SectionCertificate sec2 79 := ⟨chunk2_78, by decide +kernel⟩
private theorem chunk2_80 : SectionCertificate sec2 80 := ⟨chunk2_79, by decide +kernel⟩
private theorem chunk2_81 : SectionCertificate sec2 81 := ⟨chunk2_80, by decide +kernel⟩
private theorem chunk2_82 : SectionCertificate sec2 82 := ⟨chunk2_81, by decide +kernel⟩
private theorem chunk2_83 : SectionCertificate sec2 83 := ⟨chunk2_82, by decide +kernel⟩
private theorem chunk2_84 : SectionCertificate sec2 84 := ⟨chunk2_83, by decide +kernel⟩
private theorem chunk2_85 : SectionCertificate sec2 85 := ⟨chunk2_84, by decide +kernel⟩
private theorem chunk2_86 : SectionCertificate sec2 86 := ⟨chunk2_85, by decide +kernel⟩
private theorem chunk2_87 : SectionCertificate sec2 87 := ⟨chunk2_86, by decide +kernel⟩
private theorem chunk2_88 : SectionCertificate sec2 88 := ⟨chunk2_87, by decide +kernel⟩
private theorem chunk2_89 : SectionCertificate sec2 89 := ⟨chunk2_88, by decide +kernel⟩
private theorem chunk2_90 : SectionCertificate sec2 90 := ⟨chunk2_89, by decide +kernel⟩
private theorem chunk2_91 : SectionCertificate sec2 91 := ⟨chunk2_90, by decide +kernel⟩
private theorem chunk2_92 : SectionCertificate sec2 92 := ⟨chunk2_91, by decide +kernel⟩
private theorem chunk2_93 : SectionCertificate sec2 93 := ⟨chunk2_92, by decide +kernel⟩
private theorem chunk2_94 : SectionCertificate sec2 94 := ⟨chunk2_93, by decide +kernel⟩
private theorem chunk2_95 : SectionCertificate sec2 95 := ⟨chunk2_94, by decide +kernel⟩
private theorem chunk2_96 : SectionCertificate sec2 96 := ⟨chunk2_95, by decide +kernel⟩
private theorem chunk2_97 : SectionCertificate sec2 97 := ⟨chunk2_96, by decide +kernel⟩
private theorem chunk2_98 : SectionCertificate sec2 98 := ⟨chunk2_97, by decide +kernel⟩
private theorem chunk2_99 : SectionCertificate sec2 99 := ⟨chunk2_98, by decide +kernel⟩
private theorem chunk2_100 : SectionCertificate sec2 100 := ⟨chunk2_99, by decide +kernel⟩
private theorem chunk2_101 : SectionCertificate sec2 101 := ⟨chunk2_100, by decide +kernel⟩
private theorem chunk2_102 : SectionCertificate sec2 102 := ⟨chunk2_101, by decide +kernel⟩
private theorem chunk2_103 : SectionCertificate sec2 103 := ⟨chunk2_102, by decide +kernel⟩
private theorem chunk2_104 : SectionCertificate sec2 104 := ⟨chunk2_103, by decide +kernel⟩
private theorem chunk2_105 : SectionCertificate sec2 105 := ⟨chunk2_104, by decide +kernel⟩
private theorem chunk2_106 : SectionCertificate sec2 106 := ⟨chunk2_105, by decide +kernel⟩
private theorem chunk2_107 : SectionCertificate sec2 107 := ⟨chunk2_106, by decide +kernel⟩
private theorem chunk2_108 : SectionCertificate sec2 108 := ⟨chunk2_107, by decide +kernel⟩
private theorem chunk2_109 : SectionCertificate sec2 109 := ⟨chunk2_108, by decide +kernel⟩
private theorem chunk2_110 : SectionCertificate sec2 110 := ⟨chunk2_109, by decide +kernel⟩
private theorem chunk2_111 : SectionCertificate sec2 111 := ⟨chunk2_110, by decide +kernel⟩
private theorem chunk2_112 : SectionCertificate sec2 112 := ⟨chunk2_111, by decide +kernel⟩
private theorem chunk2_113 : SectionCertificate sec2 113 := ⟨chunk2_112, by decide +kernel⟩
private theorem chunk2_114 : SectionCertificate sec2 114 := ⟨chunk2_113, by decide +kernel⟩
private theorem chunk2_115 : SectionCertificate sec2 115 := ⟨chunk2_114, by decide +kernel⟩
private theorem chunk2_116 : SectionCertificate sec2 116 := ⟨chunk2_115, by decide +kernel⟩
private theorem chunk2_117 : SectionCertificate sec2 117 := ⟨chunk2_116, by decide +kernel⟩
private theorem chunk2_118 : SectionCertificate sec2 118 := ⟨chunk2_117, by decide +kernel⟩
private theorem chunk2_119 : SectionCertificate sec2 119 := ⟨chunk2_118, by decide +kernel⟩
private theorem chunk2_120 : SectionCertificate sec2 120 := ⟨chunk2_119, by decide +kernel⟩
private theorem chunk2_121 : SectionCertificate sec2 121 := ⟨chunk2_120, by decide +kernel⟩
private theorem chunk2_122 : SectionCertificate sec2 122 := ⟨chunk2_121, by decide +kernel⟩
private theorem chunk2_123 : SectionCertificate sec2 123 := ⟨chunk2_122, by decide +kernel⟩
private theorem chunk2_124 : SectionCertificate sec2 124 := ⟨chunk2_123, by decide +kernel⟩
private theorem chunk2_125 : SectionCertificate sec2 125 := ⟨chunk2_124, by decide +kernel⟩
private theorem chunk2_126 : SectionCertificate sec2 126 := ⟨chunk2_125, by decide +kernel⟩
private theorem chunk2_127 : SectionCertificate sec2 127 := ⟨chunk2_126, by decide +kernel⟩
private theorem chunk2_128 : SectionCertificate sec2 128 := ⟨chunk2_127, by decide +kernel⟩
private theorem chunk2_129 : SectionCertificate sec2 129 := ⟨chunk2_128, by decide +kernel⟩
private theorem chunk2_130 : SectionCertificate sec2 130 := ⟨chunk2_129, by decide +kernel⟩
private theorem chunk2_131 : SectionCertificate sec2 131 := ⟨chunk2_130, by decide +kernel⟩
private theorem chunk2_132 : SectionCertificate sec2 132 := ⟨chunk2_131, by decide +kernel⟩
private theorem chunk2_133 : SectionCertificate sec2 133 := ⟨chunk2_132, by decide +kernel⟩
private theorem chunk2_134 : SectionCertificate sec2 134 := ⟨chunk2_133, by decide +kernel⟩
private theorem chunk2_135 : SectionCertificate sec2 135 := ⟨chunk2_134, by decide +kernel⟩
private theorem chunk2_136 : SectionCertificate sec2 136 := ⟨chunk2_135, by decide +kernel⟩
private theorem chunk2_137 : SectionCertificate sec2 137 := ⟨chunk2_136, by decide +kernel⟩
private theorem chunk2_138 : SectionCertificate sec2 138 := ⟨chunk2_137, by decide +kernel⟩
private theorem chunk2_139 : SectionCertificate sec2 139 := ⟨chunk2_138, by decide +kernel⟩
private theorem chunk2_140 : SectionCertificate sec2 140 := ⟨chunk2_139, by decide +kernel⟩
private theorem chunk2_141 : SectionCertificate sec2 141 := ⟨chunk2_140, by decide +kernel⟩

theorem closedActualSection2 : ClosedInTable (fun x => x ∈ sec2) := closedInTableOfCertificate chunk2_141

theorem generateActual2 {P : Nat → Prop} (closed : ClosedInTable P) (p1 : P 1) (p4 : P 4) (p5 : P 5) :
    ∀ x ∈ sec2, P x := by
  have p9 : P 9 := (closed 4 (by decide +kernel) 3 (by decide +kernel)).1 p1 p4
  have p15 : P 15 := (closed 4 (by decide +kernel) 4 (by decide +kernel)).1 p1 p5
  have p27 : P 27 := (closed 16 (by decide +kernel) 3 (by decide +kernel)).1 p4 p5
  have p55 : P 55 := (closed 5 (by decide +kernel) 0 (by decide +kernel)).1 p1 p27
  have p57 : P 57 := (closed 16 (by decide +kernel) 8 (by decide +kernel)).1 p4 p15
  have p59 : P 59 := (closed 33 (by decide +kernel) 6 (by decide +kernel)).1 p9 p15
  have p44 : P 44 := (closed 33 (by decide +kernel) 15 (by decide +kernel)).1 p9 p27
  have p61 : P 61 := (closed 50 (by decide +kernel) 6 (by decide +kernel)).1 p15 p27
  have p63 : P 63 := (closed 18 (by decide +kernel) 8 (by decide +kernel)).1 p4 p55
  have p65 : P 65 := (closed 18 (by decide +kernel) 0 (by decide +kernel)).1 p4 p44
  intro x hx
  simp only [sec2,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection2
#print axioms generateActual2
end W247.Cube
