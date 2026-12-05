prelude
import RowClosure
import Case7
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk7_0 : SectionCertificate sec7 0 := True.intro
private theorem chunk7_1 : SectionCertificate sec7 1 := ⟨chunk7_0, by decide +kernel⟩
private theorem chunk7_2 : SectionCertificate sec7 2 := ⟨chunk7_1, by decide +kernel⟩
private theorem chunk7_3 : SectionCertificate sec7 3 := ⟨chunk7_2, by decide +kernel⟩
private theorem chunk7_4 : SectionCertificate sec7 4 := ⟨chunk7_3, by decide +kernel⟩
private theorem chunk7_5 : SectionCertificate sec7 5 := ⟨chunk7_4, by decide +kernel⟩
private theorem chunk7_6 : SectionCertificate sec7 6 := ⟨chunk7_5, by decide +kernel⟩
private theorem chunk7_7 : SectionCertificate sec7 7 := ⟨chunk7_6, by decide +kernel⟩
private theorem chunk7_8 : SectionCertificate sec7 8 := ⟨chunk7_7, by decide +kernel⟩
private theorem chunk7_9 : SectionCertificate sec7 9 := ⟨chunk7_8, by decide +kernel⟩
private theorem chunk7_10 : SectionCertificate sec7 10 := ⟨chunk7_9, by decide +kernel⟩
private theorem chunk7_11 : SectionCertificate sec7 11 := ⟨chunk7_10, by decide +kernel⟩
private theorem chunk7_12 : SectionCertificate sec7 12 := ⟨chunk7_11, by decide +kernel⟩
private theorem chunk7_13 : SectionCertificate sec7 13 := ⟨chunk7_12, by decide +kernel⟩
private theorem chunk7_14 : SectionCertificate sec7 14 := ⟨chunk7_13, by decide +kernel⟩
private theorem chunk7_15 : SectionCertificate sec7 15 := ⟨chunk7_14, by decide +kernel⟩
private theorem chunk7_16 : SectionCertificate sec7 16 := ⟨chunk7_15, by decide +kernel⟩
private theorem chunk7_17 : SectionCertificate sec7 17 := ⟨chunk7_16, by decide +kernel⟩
private theorem chunk7_18 : SectionCertificate sec7 18 := ⟨chunk7_17, by decide +kernel⟩
private theorem chunk7_19 : SectionCertificate sec7 19 := ⟨chunk7_18, by decide +kernel⟩
private theorem chunk7_20 : SectionCertificate sec7 20 := ⟨chunk7_19, by decide +kernel⟩
private theorem chunk7_21 : SectionCertificate sec7 21 := ⟨chunk7_20, by decide +kernel⟩
private theorem chunk7_22 : SectionCertificate sec7 22 := ⟨chunk7_21, by decide +kernel⟩
private theorem chunk7_23 : SectionCertificate sec7 23 := ⟨chunk7_22, by decide +kernel⟩
private theorem chunk7_24 : SectionCertificate sec7 24 := ⟨chunk7_23, by decide +kernel⟩
private theorem chunk7_25 : SectionCertificate sec7 25 := ⟨chunk7_24, by decide +kernel⟩
private theorem chunk7_26 : SectionCertificate sec7 26 := ⟨chunk7_25, by decide +kernel⟩
private theorem chunk7_27 : SectionCertificate sec7 27 := ⟨chunk7_26, by decide +kernel⟩
private theorem chunk7_28 : SectionCertificate sec7 28 := ⟨chunk7_27, by decide +kernel⟩
private theorem chunk7_29 : SectionCertificate sec7 29 := ⟨chunk7_28, by decide +kernel⟩
private theorem chunk7_30 : SectionCertificate sec7 30 := ⟨chunk7_29, by decide +kernel⟩
private theorem chunk7_31 : SectionCertificate sec7 31 := ⟨chunk7_30, by decide +kernel⟩
private theorem chunk7_32 : SectionCertificate sec7 32 := ⟨chunk7_31, by decide +kernel⟩
private theorem chunk7_33 : SectionCertificate sec7 33 := ⟨chunk7_32, by decide +kernel⟩
private theorem chunk7_34 : SectionCertificate sec7 34 := ⟨chunk7_33, by decide +kernel⟩
private theorem chunk7_35 : SectionCertificate sec7 35 := ⟨chunk7_34, by decide +kernel⟩
private theorem chunk7_36 : SectionCertificate sec7 36 := ⟨chunk7_35, by decide +kernel⟩
private theorem chunk7_37 : SectionCertificate sec7 37 := ⟨chunk7_36, by decide +kernel⟩
private theorem chunk7_38 : SectionCertificate sec7 38 := ⟨chunk7_37, by decide +kernel⟩
private theorem chunk7_39 : SectionCertificate sec7 39 := ⟨chunk7_38, by decide +kernel⟩
private theorem chunk7_40 : SectionCertificate sec7 40 := ⟨chunk7_39, by decide +kernel⟩
private theorem chunk7_41 : SectionCertificate sec7 41 := ⟨chunk7_40, by decide +kernel⟩
private theorem chunk7_42 : SectionCertificate sec7 42 := ⟨chunk7_41, by decide +kernel⟩
private theorem chunk7_43 : SectionCertificate sec7 43 := ⟨chunk7_42, by decide +kernel⟩
private theorem chunk7_44 : SectionCertificate sec7 44 := ⟨chunk7_43, by decide +kernel⟩
private theorem chunk7_45 : SectionCertificate sec7 45 := ⟨chunk7_44, by decide +kernel⟩
private theorem chunk7_46 : SectionCertificate sec7 46 := ⟨chunk7_45, by decide +kernel⟩
private theorem chunk7_47 : SectionCertificate sec7 47 := ⟨chunk7_46, by decide +kernel⟩
private theorem chunk7_48 : SectionCertificate sec7 48 := ⟨chunk7_47, by decide +kernel⟩
private theorem chunk7_49 : SectionCertificate sec7 49 := ⟨chunk7_48, by decide +kernel⟩
private theorem chunk7_50 : SectionCertificate sec7 50 := ⟨chunk7_49, by decide +kernel⟩
private theorem chunk7_51 : SectionCertificate sec7 51 := ⟨chunk7_50, by decide +kernel⟩
private theorem chunk7_52 : SectionCertificate sec7 52 := ⟨chunk7_51, by decide +kernel⟩
private theorem chunk7_53 : SectionCertificate sec7 53 := ⟨chunk7_52, by decide +kernel⟩
private theorem chunk7_54 : SectionCertificate sec7 54 := ⟨chunk7_53, by decide +kernel⟩
private theorem chunk7_55 : SectionCertificate sec7 55 := ⟨chunk7_54, by decide +kernel⟩
private theorem chunk7_56 : SectionCertificate sec7 56 := ⟨chunk7_55, by decide +kernel⟩
private theorem chunk7_57 : SectionCertificate sec7 57 := ⟨chunk7_56, by decide +kernel⟩
private theorem chunk7_58 : SectionCertificate sec7 58 := ⟨chunk7_57, by decide +kernel⟩
private theorem chunk7_59 : SectionCertificate sec7 59 := ⟨chunk7_58, by decide +kernel⟩
private theorem chunk7_60 : SectionCertificate sec7 60 := ⟨chunk7_59, by decide +kernel⟩
private theorem chunk7_61 : SectionCertificate sec7 61 := ⟨chunk7_60, by decide +kernel⟩
private theorem chunk7_62 : SectionCertificate sec7 62 := ⟨chunk7_61, by decide +kernel⟩
private theorem chunk7_63 : SectionCertificate sec7 63 := ⟨chunk7_62, by decide +kernel⟩
private theorem chunk7_64 : SectionCertificate sec7 64 := ⟨chunk7_63, by decide +kernel⟩
private theorem chunk7_65 : SectionCertificate sec7 65 := ⟨chunk7_64, by decide +kernel⟩
private theorem chunk7_66 : SectionCertificate sec7 66 := ⟨chunk7_65, by decide +kernel⟩
private theorem chunk7_67 : SectionCertificate sec7 67 := ⟨chunk7_66, by decide +kernel⟩
private theorem chunk7_68 : SectionCertificate sec7 68 := ⟨chunk7_67, by decide +kernel⟩
private theorem chunk7_69 : SectionCertificate sec7 69 := ⟨chunk7_68, by decide +kernel⟩
private theorem chunk7_70 : SectionCertificate sec7 70 := ⟨chunk7_69, by decide +kernel⟩
private theorem chunk7_71 : SectionCertificate sec7 71 := ⟨chunk7_70, by decide +kernel⟩
private theorem chunk7_72 : SectionCertificate sec7 72 := ⟨chunk7_71, by decide +kernel⟩
private theorem chunk7_73 : SectionCertificate sec7 73 := ⟨chunk7_72, by decide +kernel⟩
private theorem chunk7_74 : SectionCertificate sec7 74 := ⟨chunk7_73, by decide +kernel⟩
private theorem chunk7_75 : SectionCertificate sec7 75 := ⟨chunk7_74, by decide +kernel⟩
private theorem chunk7_76 : SectionCertificate sec7 76 := ⟨chunk7_75, by decide +kernel⟩
private theorem chunk7_77 : SectionCertificate sec7 77 := ⟨chunk7_76, by decide +kernel⟩
private theorem chunk7_78 : SectionCertificate sec7 78 := ⟨chunk7_77, by decide +kernel⟩
private theorem chunk7_79 : SectionCertificate sec7 79 := ⟨chunk7_78, by decide +kernel⟩
private theorem chunk7_80 : SectionCertificate sec7 80 := ⟨chunk7_79, by decide +kernel⟩
private theorem chunk7_81 : SectionCertificate sec7 81 := ⟨chunk7_80, by decide +kernel⟩
private theorem chunk7_82 : SectionCertificate sec7 82 := ⟨chunk7_81, by decide +kernel⟩
private theorem chunk7_83 : SectionCertificate sec7 83 := ⟨chunk7_82, by decide +kernel⟩
private theorem chunk7_84 : SectionCertificate sec7 84 := ⟨chunk7_83, by decide +kernel⟩
private theorem chunk7_85 : SectionCertificate sec7 85 := ⟨chunk7_84, by decide +kernel⟩
private theorem chunk7_86 : SectionCertificate sec7 86 := ⟨chunk7_85, by decide +kernel⟩
private theorem chunk7_87 : SectionCertificate sec7 87 := ⟨chunk7_86, by decide +kernel⟩
private theorem chunk7_88 : SectionCertificate sec7 88 := ⟨chunk7_87, by decide +kernel⟩
private theorem chunk7_89 : SectionCertificate sec7 89 := ⟨chunk7_88, by decide +kernel⟩
private theorem chunk7_90 : SectionCertificate sec7 90 := ⟨chunk7_89, by decide +kernel⟩
private theorem chunk7_91 : SectionCertificate sec7 91 := ⟨chunk7_90, by decide +kernel⟩
private theorem chunk7_92 : SectionCertificate sec7 92 := ⟨chunk7_91, by decide +kernel⟩
private theorem chunk7_93 : SectionCertificate sec7 93 := ⟨chunk7_92, by decide +kernel⟩
private theorem chunk7_94 : SectionCertificate sec7 94 := ⟨chunk7_93, by decide +kernel⟩
private theorem chunk7_95 : SectionCertificate sec7 95 := ⟨chunk7_94, by decide +kernel⟩
private theorem chunk7_96 : SectionCertificate sec7 96 := ⟨chunk7_95, by decide +kernel⟩
private theorem chunk7_97 : SectionCertificate sec7 97 := ⟨chunk7_96, by decide +kernel⟩
private theorem chunk7_98 : SectionCertificate sec7 98 := ⟨chunk7_97, by decide +kernel⟩
private theorem chunk7_99 : SectionCertificate sec7 99 := ⟨chunk7_98, by decide +kernel⟩
private theorem chunk7_100 : SectionCertificate sec7 100 := ⟨chunk7_99, by decide +kernel⟩
private theorem chunk7_101 : SectionCertificate sec7 101 := ⟨chunk7_100, by decide +kernel⟩
private theorem chunk7_102 : SectionCertificate sec7 102 := ⟨chunk7_101, by decide +kernel⟩
private theorem chunk7_103 : SectionCertificate sec7 103 := ⟨chunk7_102, by decide +kernel⟩
private theorem chunk7_104 : SectionCertificate sec7 104 := ⟨chunk7_103, by decide +kernel⟩
private theorem chunk7_105 : SectionCertificate sec7 105 := ⟨chunk7_104, by decide +kernel⟩
private theorem chunk7_106 : SectionCertificate sec7 106 := ⟨chunk7_105, by decide +kernel⟩
private theorem chunk7_107 : SectionCertificate sec7 107 := ⟨chunk7_106, by decide +kernel⟩
private theorem chunk7_108 : SectionCertificate sec7 108 := ⟨chunk7_107, by decide +kernel⟩
private theorem chunk7_109 : SectionCertificate sec7 109 := ⟨chunk7_108, by decide +kernel⟩
private theorem chunk7_110 : SectionCertificate sec7 110 := ⟨chunk7_109, by decide +kernel⟩
private theorem chunk7_111 : SectionCertificate sec7 111 := ⟨chunk7_110, by decide +kernel⟩
private theorem chunk7_112 : SectionCertificate sec7 112 := ⟨chunk7_111, by decide +kernel⟩
private theorem chunk7_113 : SectionCertificate sec7 113 := ⟨chunk7_112, by decide +kernel⟩
private theorem chunk7_114 : SectionCertificate sec7 114 := ⟨chunk7_113, by decide +kernel⟩
private theorem chunk7_115 : SectionCertificate sec7 115 := ⟨chunk7_114, by decide +kernel⟩
private theorem chunk7_116 : SectionCertificate sec7 116 := ⟨chunk7_115, by decide +kernel⟩
private theorem chunk7_117 : SectionCertificate sec7 117 := ⟨chunk7_116, by decide +kernel⟩
private theorem chunk7_118 : SectionCertificate sec7 118 := ⟨chunk7_117, by decide +kernel⟩
private theorem chunk7_119 : SectionCertificate sec7 119 := ⟨chunk7_118, by decide +kernel⟩
private theorem chunk7_120 : SectionCertificate sec7 120 := ⟨chunk7_119, by decide +kernel⟩
private theorem chunk7_121 : SectionCertificate sec7 121 := ⟨chunk7_120, by decide +kernel⟩
private theorem chunk7_122 : SectionCertificate sec7 122 := ⟨chunk7_121, by decide +kernel⟩
private theorem chunk7_123 : SectionCertificate sec7 123 := ⟨chunk7_122, by decide +kernel⟩
private theorem chunk7_124 : SectionCertificate sec7 124 := ⟨chunk7_123, by decide +kernel⟩
private theorem chunk7_125 : SectionCertificate sec7 125 := ⟨chunk7_124, by decide +kernel⟩
private theorem chunk7_126 : SectionCertificate sec7 126 := ⟨chunk7_125, by decide +kernel⟩
private theorem chunk7_127 : SectionCertificate sec7 127 := ⟨chunk7_126, by decide +kernel⟩
private theorem chunk7_128 : SectionCertificate sec7 128 := ⟨chunk7_127, by decide +kernel⟩
private theorem chunk7_129 : SectionCertificate sec7 129 := ⟨chunk7_128, by decide +kernel⟩
private theorem chunk7_130 : SectionCertificate sec7 130 := ⟨chunk7_129, by decide +kernel⟩
private theorem chunk7_131 : SectionCertificate sec7 131 := ⟨chunk7_130, by decide +kernel⟩
private theorem chunk7_132 : SectionCertificate sec7 132 := ⟨chunk7_131, by decide +kernel⟩
private theorem chunk7_133 : SectionCertificate sec7 133 := ⟨chunk7_132, by decide +kernel⟩
private theorem chunk7_134 : SectionCertificate sec7 134 := ⟨chunk7_133, by decide +kernel⟩
private theorem chunk7_135 : SectionCertificate sec7 135 := ⟨chunk7_134, by decide +kernel⟩
private theorem chunk7_136 : SectionCertificate sec7 136 := ⟨chunk7_135, by decide +kernel⟩
private theorem chunk7_137 : SectionCertificate sec7 137 := ⟨chunk7_136, by decide +kernel⟩
private theorem chunk7_138 : SectionCertificate sec7 138 := ⟨chunk7_137, by decide +kernel⟩
private theorem chunk7_139 : SectionCertificate sec7 139 := ⟨chunk7_138, by decide +kernel⟩
private theorem chunk7_140 : SectionCertificate sec7 140 := ⟨chunk7_139, by decide +kernel⟩
private theorem chunk7_141 : SectionCertificate sec7 141 := ⟨chunk7_140, by decide +kernel⟩

theorem closedActualSection7 : ClosedInTable (fun x => x ∈ sec7) := closedInTableOfCertificate chunk7_141

theorem generateActual7 {P : Nat → Prop} (closed : ClosedInTable P) (p2 : P 2) (p4 : P 4) (p6 : P 6) :
    ∀ x ∈ sec7, P x := by
  have p13 : P 13 := (closed 8 (by decide +kernel) 4 (by decide +kernel)).1 p2 p4
  have p21 : P 21 := (closed 8 (by decide +kernel) 6 (by decide +kernel)).1 p2 p6
  have p29 : P 29 := (closed 16 (by decide +kernel) 4 (by decide +kernel)).1 p4 p6
  have p109 : P 109 := (closed 9 (by decide +kernel) 3 (by decide +kernel)).1 p2 p29
  have p111 : P 111 := (closed 16 (by decide +kernel) 14 (by decide +kernel)).1 p4 p21
  have p113 : P 113 := (closed 44 (by decide +kernel) 8 (by decide +kernel)).1 p13 p21
  have p115 : P 115 := (closed 44 (by decide +kernel) 12 (by decide +kernel)).1 p13 p29
  have p42 : P 42 := (closed 64 (by decide +kernel) 4 (by decide +kernel)).1 p21 p29
  have p117 : P 117 := (closed 19 (by decide +kernel) 15 (by decide +kernel)).1 p4 p109
  have p119 : P 119 := (closed 20 (by decide +kernel) 1 (by decide +kernel)).1 p4 p115
  intro x hx
  simp only [sec7,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection7
#print axioms generateActual7
end W247.Cube
