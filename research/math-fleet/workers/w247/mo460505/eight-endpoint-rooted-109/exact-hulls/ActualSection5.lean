prelude
import RowClosure
import Case5
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk5_0 : SectionCertificate sec5 0 := True.intro
private theorem chunk5_1 : SectionCertificate sec5 1 := ⟨chunk5_0, by decide +kernel⟩
private theorem chunk5_2 : SectionCertificate sec5 2 := ⟨chunk5_1, by decide +kernel⟩
private theorem chunk5_3 : SectionCertificate sec5 3 := ⟨chunk5_2, by decide +kernel⟩
private theorem chunk5_4 : SectionCertificate sec5 4 := ⟨chunk5_3, by decide +kernel⟩
private theorem chunk5_5 : SectionCertificate sec5 5 := ⟨chunk5_4, by decide +kernel⟩
private theorem chunk5_6 : SectionCertificate sec5 6 := ⟨chunk5_5, by decide +kernel⟩
private theorem chunk5_7 : SectionCertificate sec5 7 := ⟨chunk5_6, by decide +kernel⟩
private theorem chunk5_8 : SectionCertificate sec5 8 := ⟨chunk5_7, by decide +kernel⟩
private theorem chunk5_9 : SectionCertificate sec5 9 := ⟨chunk5_8, by decide +kernel⟩
private theorem chunk5_10 : SectionCertificate sec5 10 := ⟨chunk5_9, by decide +kernel⟩
private theorem chunk5_11 : SectionCertificate sec5 11 := ⟨chunk5_10, by decide +kernel⟩
private theorem chunk5_12 : SectionCertificate sec5 12 := ⟨chunk5_11, by decide +kernel⟩
private theorem chunk5_13 : SectionCertificate sec5 13 := ⟨chunk5_12, by decide +kernel⟩
private theorem chunk5_14 : SectionCertificate sec5 14 := ⟨chunk5_13, by decide +kernel⟩
private theorem chunk5_15 : SectionCertificate sec5 15 := ⟨chunk5_14, by decide +kernel⟩
private theorem chunk5_16 : SectionCertificate sec5 16 := ⟨chunk5_15, by decide +kernel⟩
private theorem chunk5_17 : SectionCertificate sec5 17 := ⟨chunk5_16, by decide +kernel⟩
private theorem chunk5_18 : SectionCertificate sec5 18 := ⟨chunk5_17, by decide +kernel⟩
private theorem chunk5_19 : SectionCertificate sec5 19 := ⟨chunk5_18, by decide +kernel⟩
private theorem chunk5_20 : SectionCertificate sec5 20 := ⟨chunk5_19, by decide +kernel⟩
private theorem chunk5_21 : SectionCertificate sec5 21 := ⟨chunk5_20, by decide +kernel⟩
private theorem chunk5_22 : SectionCertificate sec5 22 := ⟨chunk5_21, by decide +kernel⟩
private theorem chunk5_23 : SectionCertificate sec5 23 := ⟨chunk5_22, by decide +kernel⟩
private theorem chunk5_24 : SectionCertificate sec5 24 := ⟨chunk5_23, by decide +kernel⟩
private theorem chunk5_25 : SectionCertificate sec5 25 := ⟨chunk5_24, by decide +kernel⟩
private theorem chunk5_26 : SectionCertificate sec5 26 := ⟨chunk5_25, by decide +kernel⟩
private theorem chunk5_27 : SectionCertificate sec5 27 := ⟨chunk5_26, by decide +kernel⟩
private theorem chunk5_28 : SectionCertificate sec5 28 := ⟨chunk5_27, by decide +kernel⟩
private theorem chunk5_29 : SectionCertificate sec5 29 := ⟨chunk5_28, by decide +kernel⟩
private theorem chunk5_30 : SectionCertificate sec5 30 := ⟨chunk5_29, by decide +kernel⟩
private theorem chunk5_31 : SectionCertificate sec5 31 := ⟨chunk5_30, by decide +kernel⟩
private theorem chunk5_32 : SectionCertificate sec5 32 := ⟨chunk5_31, by decide +kernel⟩
private theorem chunk5_33 : SectionCertificate sec5 33 := ⟨chunk5_32, by decide +kernel⟩
private theorem chunk5_34 : SectionCertificate sec5 34 := ⟨chunk5_33, by decide +kernel⟩
private theorem chunk5_35 : SectionCertificate sec5 35 := ⟨chunk5_34, by decide +kernel⟩
private theorem chunk5_36 : SectionCertificate sec5 36 := ⟨chunk5_35, by decide +kernel⟩
private theorem chunk5_37 : SectionCertificate sec5 37 := ⟨chunk5_36, by decide +kernel⟩
private theorem chunk5_38 : SectionCertificate sec5 38 := ⟨chunk5_37, by decide +kernel⟩
private theorem chunk5_39 : SectionCertificate sec5 39 := ⟨chunk5_38, by decide +kernel⟩
private theorem chunk5_40 : SectionCertificate sec5 40 := ⟨chunk5_39, by decide +kernel⟩
private theorem chunk5_41 : SectionCertificate sec5 41 := ⟨chunk5_40, by decide +kernel⟩
private theorem chunk5_42 : SectionCertificate sec5 42 := ⟨chunk5_41, by decide +kernel⟩
private theorem chunk5_43 : SectionCertificate sec5 43 := ⟨chunk5_42, by decide +kernel⟩
private theorem chunk5_44 : SectionCertificate sec5 44 := ⟨chunk5_43, by decide +kernel⟩
private theorem chunk5_45 : SectionCertificate sec5 45 := ⟨chunk5_44, by decide +kernel⟩
private theorem chunk5_46 : SectionCertificate sec5 46 := ⟨chunk5_45, by decide +kernel⟩
private theorem chunk5_47 : SectionCertificate sec5 47 := ⟨chunk5_46, by decide +kernel⟩
private theorem chunk5_48 : SectionCertificate sec5 48 := ⟨chunk5_47, by decide +kernel⟩
private theorem chunk5_49 : SectionCertificate sec5 49 := ⟨chunk5_48, by decide +kernel⟩
private theorem chunk5_50 : SectionCertificate sec5 50 := ⟨chunk5_49, by decide +kernel⟩
private theorem chunk5_51 : SectionCertificate sec5 51 := ⟨chunk5_50, by decide +kernel⟩
private theorem chunk5_52 : SectionCertificate sec5 52 := ⟨chunk5_51, by decide +kernel⟩
private theorem chunk5_53 : SectionCertificate sec5 53 := ⟨chunk5_52, by decide +kernel⟩
private theorem chunk5_54 : SectionCertificate sec5 54 := ⟨chunk5_53, by decide +kernel⟩
private theorem chunk5_55 : SectionCertificate sec5 55 := ⟨chunk5_54, by decide +kernel⟩
private theorem chunk5_56 : SectionCertificate sec5 56 := ⟨chunk5_55, by decide +kernel⟩
private theorem chunk5_57 : SectionCertificate sec5 57 := ⟨chunk5_56, by decide +kernel⟩
private theorem chunk5_58 : SectionCertificate sec5 58 := ⟨chunk5_57, by decide +kernel⟩
private theorem chunk5_59 : SectionCertificate sec5 59 := ⟨chunk5_58, by decide +kernel⟩
private theorem chunk5_60 : SectionCertificate sec5 60 := ⟨chunk5_59, by decide +kernel⟩
private theorem chunk5_61 : SectionCertificate sec5 61 := ⟨chunk5_60, by decide +kernel⟩
private theorem chunk5_62 : SectionCertificate sec5 62 := ⟨chunk5_61, by decide +kernel⟩
private theorem chunk5_63 : SectionCertificate sec5 63 := ⟨chunk5_62, by decide +kernel⟩
private theorem chunk5_64 : SectionCertificate sec5 64 := ⟨chunk5_63, by decide +kernel⟩
private theorem chunk5_65 : SectionCertificate sec5 65 := ⟨chunk5_64, by decide +kernel⟩
private theorem chunk5_66 : SectionCertificate sec5 66 := ⟨chunk5_65, by decide +kernel⟩
private theorem chunk5_67 : SectionCertificate sec5 67 := ⟨chunk5_66, by decide +kernel⟩
private theorem chunk5_68 : SectionCertificate sec5 68 := ⟨chunk5_67, by decide +kernel⟩
private theorem chunk5_69 : SectionCertificate sec5 69 := ⟨chunk5_68, by decide +kernel⟩
private theorem chunk5_70 : SectionCertificate sec5 70 := ⟨chunk5_69, by decide +kernel⟩
private theorem chunk5_71 : SectionCertificate sec5 71 := ⟨chunk5_70, by decide +kernel⟩
private theorem chunk5_72 : SectionCertificate sec5 72 := ⟨chunk5_71, by decide +kernel⟩
private theorem chunk5_73 : SectionCertificate sec5 73 := ⟨chunk5_72, by decide +kernel⟩
private theorem chunk5_74 : SectionCertificate sec5 74 := ⟨chunk5_73, by decide +kernel⟩
private theorem chunk5_75 : SectionCertificate sec5 75 := ⟨chunk5_74, by decide +kernel⟩
private theorem chunk5_76 : SectionCertificate sec5 76 := ⟨chunk5_75, by decide +kernel⟩
private theorem chunk5_77 : SectionCertificate sec5 77 := ⟨chunk5_76, by decide +kernel⟩
private theorem chunk5_78 : SectionCertificate sec5 78 := ⟨chunk5_77, by decide +kernel⟩
private theorem chunk5_79 : SectionCertificate sec5 79 := ⟨chunk5_78, by decide +kernel⟩
private theorem chunk5_80 : SectionCertificate sec5 80 := ⟨chunk5_79, by decide +kernel⟩
private theorem chunk5_81 : SectionCertificate sec5 81 := ⟨chunk5_80, by decide +kernel⟩
private theorem chunk5_82 : SectionCertificate sec5 82 := ⟨chunk5_81, by decide +kernel⟩
private theorem chunk5_83 : SectionCertificate sec5 83 := ⟨chunk5_82, by decide +kernel⟩
private theorem chunk5_84 : SectionCertificate sec5 84 := ⟨chunk5_83, by decide +kernel⟩
private theorem chunk5_85 : SectionCertificate sec5 85 := ⟨chunk5_84, by decide +kernel⟩
private theorem chunk5_86 : SectionCertificate sec5 86 := ⟨chunk5_85, by decide +kernel⟩
private theorem chunk5_87 : SectionCertificate sec5 87 := ⟨chunk5_86, by decide +kernel⟩
private theorem chunk5_88 : SectionCertificate sec5 88 := ⟨chunk5_87, by decide +kernel⟩
private theorem chunk5_89 : SectionCertificate sec5 89 := ⟨chunk5_88, by decide +kernel⟩
private theorem chunk5_90 : SectionCertificate sec5 90 := ⟨chunk5_89, by decide +kernel⟩
private theorem chunk5_91 : SectionCertificate sec5 91 := ⟨chunk5_90, by decide +kernel⟩
private theorem chunk5_92 : SectionCertificate sec5 92 := ⟨chunk5_91, by decide +kernel⟩
private theorem chunk5_93 : SectionCertificate sec5 93 := ⟨chunk5_92, by decide +kernel⟩
private theorem chunk5_94 : SectionCertificate sec5 94 := ⟨chunk5_93, by decide +kernel⟩
private theorem chunk5_95 : SectionCertificate sec5 95 := ⟨chunk5_94, by decide +kernel⟩
private theorem chunk5_96 : SectionCertificate sec5 96 := ⟨chunk5_95, by decide +kernel⟩
private theorem chunk5_97 : SectionCertificate sec5 97 := ⟨chunk5_96, by decide +kernel⟩
private theorem chunk5_98 : SectionCertificate sec5 98 := ⟨chunk5_97, by decide +kernel⟩
private theorem chunk5_99 : SectionCertificate sec5 99 := ⟨chunk5_98, by decide +kernel⟩
private theorem chunk5_100 : SectionCertificate sec5 100 := ⟨chunk5_99, by decide +kernel⟩
private theorem chunk5_101 : SectionCertificate sec5 101 := ⟨chunk5_100, by decide +kernel⟩
private theorem chunk5_102 : SectionCertificate sec5 102 := ⟨chunk5_101, by decide +kernel⟩
private theorem chunk5_103 : SectionCertificate sec5 103 := ⟨chunk5_102, by decide +kernel⟩
private theorem chunk5_104 : SectionCertificate sec5 104 := ⟨chunk5_103, by decide +kernel⟩
private theorem chunk5_105 : SectionCertificate sec5 105 := ⟨chunk5_104, by decide +kernel⟩
private theorem chunk5_106 : SectionCertificate sec5 106 := ⟨chunk5_105, by decide +kernel⟩
private theorem chunk5_107 : SectionCertificate sec5 107 := ⟨chunk5_106, by decide +kernel⟩
private theorem chunk5_108 : SectionCertificate sec5 108 := ⟨chunk5_107, by decide +kernel⟩
private theorem chunk5_109 : SectionCertificate sec5 109 := ⟨chunk5_108, by decide +kernel⟩
private theorem chunk5_110 : SectionCertificate sec5 110 := ⟨chunk5_109, by decide +kernel⟩
private theorem chunk5_111 : SectionCertificate sec5 111 := ⟨chunk5_110, by decide +kernel⟩
private theorem chunk5_112 : SectionCertificate sec5 112 := ⟨chunk5_111, by decide +kernel⟩
private theorem chunk5_113 : SectionCertificate sec5 113 := ⟨chunk5_112, by decide +kernel⟩
private theorem chunk5_114 : SectionCertificate sec5 114 := ⟨chunk5_113, by decide +kernel⟩
private theorem chunk5_115 : SectionCertificate sec5 115 := ⟨chunk5_114, by decide +kernel⟩
private theorem chunk5_116 : SectionCertificate sec5 116 := ⟨chunk5_115, by decide +kernel⟩
private theorem chunk5_117 : SectionCertificate sec5 117 := ⟨chunk5_116, by decide +kernel⟩
private theorem chunk5_118 : SectionCertificate sec5 118 := ⟨chunk5_117, by decide +kernel⟩
private theorem chunk5_119 : SectionCertificate sec5 119 := ⟨chunk5_118, by decide +kernel⟩
private theorem chunk5_120 : SectionCertificate sec5 120 := ⟨chunk5_119, by decide +kernel⟩
private theorem chunk5_121 : SectionCertificate sec5 121 := ⟨chunk5_120, by decide +kernel⟩
private theorem chunk5_122 : SectionCertificate sec5 122 := ⟨chunk5_121, by decide +kernel⟩
private theorem chunk5_123 : SectionCertificate sec5 123 := ⟨chunk5_122, by decide +kernel⟩
private theorem chunk5_124 : SectionCertificate sec5 124 := ⟨chunk5_123, by decide +kernel⟩
private theorem chunk5_125 : SectionCertificate sec5 125 := ⟨chunk5_124, by decide +kernel⟩
private theorem chunk5_126 : SectionCertificate sec5 126 := ⟨chunk5_125, by decide +kernel⟩
private theorem chunk5_127 : SectionCertificate sec5 127 := ⟨chunk5_126, by decide +kernel⟩
private theorem chunk5_128 : SectionCertificate sec5 128 := ⟨chunk5_127, by decide +kernel⟩
private theorem chunk5_129 : SectionCertificate sec5 129 := ⟨chunk5_128, by decide +kernel⟩
private theorem chunk5_130 : SectionCertificate sec5 130 := ⟨chunk5_129, by decide +kernel⟩
private theorem chunk5_131 : SectionCertificate sec5 131 := ⟨chunk5_130, by decide +kernel⟩
private theorem chunk5_132 : SectionCertificate sec5 132 := ⟨chunk5_131, by decide +kernel⟩
private theorem chunk5_133 : SectionCertificate sec5 133 := ⟨chunk5_132, by decide +kernel⟩
private theorem chunk5_134 : SectionCertificate sec5 134 := ⟨chunk5_133, by decide +kernel⟩
private theorem chunk5_135 : SectionCertificate sec5 135 := ⟨chunk5_134, by decide +kernel⟩
private theorem chunk5_136 : SectionCertificate sec5 136 := ⟨chunk5_135, by decide +kernel⟩
private theorem chunk5_137 : SectionCertificate sec5 137 := ⟨chunk5_136, by decide +kernel⟩
private theorem chunk5_138 : SectionCertificate sec5 138 := ⟨chunk5_137, by decide +kernel⟩
private theorem chunk5_139 : SectionCertificate sec5 139 := ⟨chunk5_138, by decide +kernel⟩
private theorem chunk5_140 : SectionCertificate sec5 140 := ⟨chunk5_139, by decide +kernel⟩
private theorem chunk5_141 : SectionCertificate sec5 141 := ⟨chunk5_140, by decide +kernel⟩

theorem closedActualSection5 : ClosedInTable (fun x => x ∈ sec5) := closedInTableOfCertificate chunk5_141

theorem generateActual5 {P : Nat → Prop} (closed : ClosedInTable P) (p2 : P 2) (p3 : P 3) (p6 : P 6) :
    ∀ x ∈ sec5, P x := by
  have p11 : P 11 := (closed 8 (by decide +kernel) 3 (by decide +kernel)).1 p2 p3
  have p21 : P 21 := (closed 8 (by decide +kernel) 6 (by decide +kernel)).1 p2 p6
  have p25 : P 25 := (closed 12 (by decide +kernel) 5 (by decide +kernel)).1 p3 p6
  have p89 : P 89 := (closed 8 (by decide +kernel) 15 (by decide +kernel)).1 p2 p25
  have p91 : P 91 := (closed 12 (by decide +kernel) 15 (by decide +kernel)).1 p3 p21
  have p93 : P 93 := (closed 38 (by decide +kernel) 14 (by decide +kernel)).1 p11 p21
  have p95 : P 95 := (closed 39 (by decide +kernel) 2 (by decide +kernel)).1 p11 p25
  have p70 : P 70 := (closed 64 (by decide +kernel) 2 (by decide +kernel)).1 p21 p25
  have p97 : P 97 := (closed 15 (by decide +kernel) 8 (by decide +kernel)).1 p3 p89
  have p99 : P 99 := (closed 15 (by decide +kernel) 9 (by decide +kernel)).1 p3 p95
  intro x hx
  simp only [sec5,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection5
#print axioms generateActual5
end W247.Cube
