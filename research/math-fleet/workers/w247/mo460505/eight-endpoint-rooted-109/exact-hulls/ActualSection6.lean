prelude
import RowClosure
import Case6
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk6_0 : SectionCertificate sec6 0 := True.intro
private theorem chunk6_1 : SectionCertificate sec6 1 := ⟨chunk6_0, by decide +kernel⟩
private theorem chunk6_2 : SectionCertificate sec6 2 := ⟨chunk6_1, by decide +kernel⟩
private theorem chunk6_3 : SectionCertificate sec6 3 := ⟨chunk6_2, by decide +kernel⟩
private theorem chunk6_4 : SectionCertificate sec6 4 := ⟨chunk6_3, by decide +kernel⟩
private theorem chunk6_5 : SectionCertificate sec6 5 := ⟨chunk6_4, by decide +kernel⟩
private theorem chunk6_6 : SectionCertificate sec6 6 := ⟨chunk6_5, by decide +kernel⟩
private theorem chunk6_7 : SectionCertificate sec6 7 := ⟨chunk6_6, by decide +kernel⟩
private theorem chunk6_8 : SectionCertificate sec6 8 := ⟨chunk6_7, by decide +kernel⟩
private theorem chunk6_9 : SectionCertificate sec6 9 := ⟨chunk6_8, by decide +kernel⟩
private theorem chunk6_10 : SectionCertificate sec6 10 := ⟨chunk6_9, by decide +kernel⟩
private theorem chunk6_11 : SectionCertificate sec6 11 := ⟨chunk6_10, by decide +kernel⟩
private theorem chunk6_12 : SectionCertificate sec6 12 := ⟨chunk6_11, by decide +kernel⟩
private theorem chunk6_13 : SectionCertificate sec6 13 := ⟨chunk6_12, by decide +kernel⟩
private theorem chunk6_14 : SectionCertificate sec6 14 := ⟨chunk6_13, by decide +kernel⟩
private theorem chunk6_15 : SectionCertificate sec6 15 := ⟨chunk6_14, by decide +kernel⟩
private theorem chunk6_16 : SectionCertificate sec6 16 := ⟨chunk6_15, by decide +kernel⟩
private theorem chunk6_17 : SectionCertificate sec6 17 := ⟨chunk6_16, by decide +kernel⟩
private theorem chunk6_18 : SectionCertificate sec6 18 := ⟨chunk6_17, by decide +kernel⟩
private theorem chunk6_19 : SectionCertificate sec6 19 := ⟨chunk6_18, by decide +kernel⟩
private theorem chunk6_20 : SectionCertificate sec6 20 := ⟨chunk6_19, by decide +kernel⟩
private theorem chunk6_21 : SectionCertificate sec6 21 := ⟨chunk6_20, by decide +kernel⟩
private theorem chunk6_22 : SectionCertificate sec6 22 := ⟨chunk6_21, by decide +kernel⟩
private theorem chunk6_23 : SectionCertificate sec6 23 := ⟨chunk6_22, by decide +kernel⟩
private theorem chunk6_24 : SectionCertificate sec6 24 := ⟨chunk6_23, by decide +kernel⟩
private theorem chunk6_25 : SectionCertificate sec6 25 := ⟨chunk6_24, by decide +kernel⟩
private theorem chunk6_26 : SectionCertificate sec6 26 := ⟨chunk6_25, by decide +kernel⟩
private theorem chunk6_27 : SectionCertificate sec6 27 := ⟨chunk6_26, by decide +kernel⟩
private theorem chunk6_28 : SectionCertificate sec6 28 := ⟨chunk6_27, by decide +kernel⟩
private theorem chunk6_29 : SectionCertificate sec6 29 := ⟨chunk6_28, by decide +kernel⟩
private theorem chunk6_30 : SectionCertificate sec6 30 := ⟨chunk6_29, by decide +kernel⟩
private theorem chunk6_31 : SectionCertificate sec6 31 := ⟨chunk6_30, by decide +kernel⟩
private theorem chunk6_32 : SectionCertificate sec6 32 := ⟨chunk6_31, by decide +kernel⟩
private theorem chunk6_33 : SectionCertificate sec6 33 := ⟨chunk6_32, by decide +kernel⟩
private theorem chunk6_34 : SectionCertificate sec6 34 := ⟨chunk6_33, by decide +kernel⟩
private theorem chunk6_35 : SectionCertificate sec6 35 := ⟨chunk6_34, by decide +kernel⟩
private theorem chunk6_36 : SectionCertificate sec6 36 := ⟨chunk6_35, by decide +kernel⟩
private theorem chunk6_37 : SectionCertificate sec6 37 := ⟨chunk6_36, by decide +kernel⟩
private theorem chunk6_38 : SectionCertificate sec6 38 := ⟨chunk6_37, by decide +kernel⟩
private theorem chunk6_39 : SectionCertificate sec6 39 := ⟨chunk6_38, by decide +kernel⟩
private theorem chunk6_40 : SectionCertificate sec6 40 := ⟨chunk6_39, by decide +kernel⟩
private theorem chunk6_41 : SectionCertificate sec6 41 := ⟨chunk6_40, by decide +kernel⟩
private theorem chunk6_42 : SectionCertificate sec6 42 := ⟨chunk6_41, by decide +kernel⟩
private theorem chunk6_43 : SectionCertificate sec6 43 := ⟨chunk6_42, by decide +kernel⟩
private theorem chunk6_44 : SectionCertificate sec6 44 := ⟨chunk6_43, by decide +kernel⟩
private theorem chunk6_45 : SectionCertificate sec6 45 := ⟨chunk6_44, by decide +kernel⟩
private theorem chunk6_46 : SectionCertificate sec6 46 := ⟨chunk6_45, by decide +kernel⟩
private theorem chunk6_47 : SectionCertificate sec6 47 := ⟨chunk6_46, by decide +kernel⟩
private theorem chunk6_48 : SectionCertificate sec6 48 := ⟨chunk6_47, by decide +kernel⟩
private theorem chunk6_49 : SectionCertificate sec6 49 := ⟨chunk6_48, by decide +kernel⟩
private theorem chunk6_50 : SectionCertificate sec6 50 := ⟨chunk6_49, by decide +kernel⟩
private theorem chunk6_51 : SectionCertificate sec6 51 := ⟨chunk6_50, by decide +kernel⟩
private theorem chunk6_52 : SectionCertificate sec6 52 := ⟨chunk6_51, by decide +kernel⟩
private theorem chunk6_53 : SectionCertificate sec6 53 := ⟨chunk6_52, by decide +kernel⟩
private theorem chunk6_54 : SectionCertificate sec6 54 := ⟨chunk6_53, by decide +kernel⟩
private theorem chunk6_55 : SectionCertificate sec6 55 := ⟨chunk6_54, by decide +kernel⟩
private theorem chunk6_56 : SectionCertificate sec6 56 := ⟨chunk6_55, by decide +kernel⟩
private theorem chunk6_57 : SectionCertificate sec6 57 := ⟨chunk6_56, by decide +kernel⟩
private theorem chunk6_58 : SectionCertificate sec6 58 := ⟨chunk6_57, by decide +kernel⟩
private theorem chunk6_59 : SectionCertificate sec6 59 := ⟨chunk6_58, by decide +kernel⟩
private theorem chunk6_60 : SectionCertificate sec6 60 := ⟨chunk6_59, by decide +kernel⟩
private theorem chunk6_61 : SectionCertificate sec6 61 := ⟨chunk6_60, by decide +kernel⟩
private theorem chunk6_62 : SectionCertificate sec6 62 := ⟨chunk6_61, by decide +kernel⟩
private theorem chunk6_63 : SectionCertificate sec6 63 := ⟨chunk6_62, by decide +kernel⟩
private theorem chunk6_64 : SectionCertificate sec6 64 := ⟨chunk6_63, by decide +kernel⟩
private theorem chunk6_65 : SectionCertificate sec6 65 := ⟨chunk6_64, by decide +kernel⟩
private theorem chunk6_66 : SectionCertificate sec6 66 := ⟨chunk6_65, by decide +kernel⟩
private theorem chunk6_67 : SectionCertificate sec6 67 := ⟨chunk6_66, by decide +kernel⟩
private theorem chunk6_68 : SectionCertificate sec6 68 := ⟨chunk6_67, by decide +kernel⟩
private theorem chunk6_69 : SectionCertificate sec6 69 := ⟨chunk6_68, by decide +kernel⟩
private theorem chunk6_70 : SectionCertificate sec6 70 := ⟨chunk6_69, by decide +kernel⟩
private theorem chunk6_71 : SectionCertificate sec6 71 := ⟨chunk6_70, by decide +kernel⟩
private theorem chunk6_72 : SectionCertificate sec6 72 := ⟨chunk6_71, by decide +kernel⟩
private theorem chunk6_73 : SectionCertificate sec6 73 := ⟨chunk6_72, by decide +kernel⟩
private theorem chunk6_74 : SectionCertificate sec6 74 := ⟨chunk6_73, by decide +kernel⟩
private theorem chunk6_75 : SectionCertificate sec6 75 := ⟨chunk6_74, by decide +kernel⟩
private theorem chunk6_76 : SectionCertificate sec6 76 := ⟨chunk6_75, by decide +kernel⟩
private theorem chunk6_77 : SectionCertificate sec6 77 := ⟨chunk6_76, by decide +kernel⟩
private theorem chunk6_78 : SectionCertificate sec6 78 := ⟨chunk6_77, by decide +kernel⟩
private theorem chunk6_79 : SectionCertificate sec6 79 := ⟨chunk6_78, by decide +kernel⟩
private theorem chunk6_80 : SectionCertificate sec6 80 := ⟨chunk6_79, by decide +kernel⟩
private theorem chunk6_81 : SectionCertificate sec6 81 := ⟨chunk6_80, by decide +kernel⟩
private theorem chunk6_82 : SectionCertificate sec6 82 := ⟨chunk6_81, by decide +kernel⟩
private theorem chunk6_83 : SectionCertificate sec6 83 := ⟨chunk6_82, by decide +kernel⟩
private theorem chunk6_84 : SectionCertificate sec6 84 := ⟨chunk6_83, by decide +kernel⟩
private theorem chunk6_85 : SectionCertificate sec6 85 := ⟨chunk6_84, by decide +kernel⟩
private theorem chunk6_86 : SectionCertificate sec6 86 := ⟨chunk6_85, by decide +kernel⟩
private theorem chunk6_87 : SectionCertificate sec6 87 := ⟨chunk6_86, by decide +kernel⟩
private theorem chunk6_88 : SectionCertificate sec6 88 := ⟨chunk6_87, by decide +kernel⟩
private theorem chunk6_89 : SectionCertificate sec6 89 := ⟨chunk6_88, by decide +kernel⟩
private theorem chunk6_90 : SectionCertificate sec6 90 := ⟨chunk6_89, by decide +kernel⟩
private theorem chunk6_91 : SectionCertificate sec6 91 := ⟨chunk6_90, by decide +kernel⟩
private theorem chunk6_92 : SectionCertificate sec6 92 := ⟨chunk6_91, by decide +kernel⟩
private theorem chunk6_93 : SectionCertificate sec6 93 := ⟨chunk6_92, by decide +kernel⟩
private theorem chunk6_94 : SectionCertificate sec6 94 := ⟨chunk6_93, by decide +kernel⟩
private theorem chunk6_95 : SectionCertificate sec6 95 := ⟨chunk6_94, by decide +kernel⟩
private theorem chunk6_96 : SectionCertificate sec6 96 := ⟨chunk6_95, by decide +kernel⟩
private theorem chunk6_97 : SectionCertificate sec6 97 := ⟨chunk6_96, by decide +kernel⟩
private theorem chunk6_98 : SectionCertificate sec6 98 := ⟨chunk6_97, by decide +kernel⟩
private theorem chunk6_99 : SectionCertificate sec6 99 := ⟨chunk6_98, by decide +kernel⟩
private theorem chunk6_100 : SectionCertificate sec6 100 := ⟨chunk6_99, by decide +kernel⟩
private theorem chunk6_101 : SectionCertificate sec6 101 := ⟨chunk6_100, by decide +kernel⟩
private theorem chunk6_102 : SectionCertificate sec6 102 := ⟨chunk6_101, by decide +kernel⟩
private theorem chunk6_103 : SectionCertificate sec6 103 := ⟨chunk6_102, by decide +kernel⟩
private theorem chunk6_104 : SectionCertificate sec6 104 := ⟨chunk6_103, by decide +kernel⟩
private theorem chunk6_105 : SectionCertificate sec6 105 := ⟨chunk6_104, by decide +kernel⟩
private theorem chunk6_106 : SectionCertificate sec6 106 := ⟨chunk6_105, by decide +kernel⟩
private theorem chunk6_107 : SectionCertificate sec6 107 := ⟨chunk6_106, by decide +kernel⟩
private theorem chunk6_108 : SectionCertificate sec6 108 := ⟨chunk6_107, by decide +kernel⟩
private theorem chunk6_109 : SectionCertificate sec6 109 := ⟨chunk6_108, by decide +kernel⟩
private theorem chunk6_110 : SectionCertificate sec6 110 := ⟨chunk6_109, by decide +kernel⟩
private theorem chunk6_111 : SectionCertificate sec6 111 := ⟨chunk6_110, by decide +kernel⟩
private theorem chunk6_112 : SectionCertificate sec6 112 := ⟨chunk6_111, by decide +kernel⟩
private theorem chunk6_113 : SectionCertificate sec6 113 := ⟨chunk6_112, by decide +kernel⟩
private theorem chunk6_114 : SectionCertificate sec6 114 := ⟨chunk6_113, by decide +kernel⟩
private theorem chunk6_115 : SectionCertificate sec6 115 := ⟨chunk6_114, by decide +kernel⟩
private theorem chunk6_116 : SectionCertificate sec6 116 := ⟨chunk6_115, by decide +kernel⟩
private theorem chunk6_117 : SectionCertificate sec6 117 := ⟨chunk6_116, by decide +kernel⟩
private theorem chunk6_118 : SectionCertificate sec6 118 := ⟨chunk6_117, by decide +kernel⟩
private theorem chunk6_119 : SectionCertificate sec6 119 := ⟨chunk6_118, by decide +kernel⟩
private theorem chunk6_120 : SectionCertificate sec6 120 := ⟨chunk6_119, by decide +kernel⟩
private theorem chunk6_121 : SectionCertificate sec6 121 := ⟨chunk6_120, by decide +kernel⟩
private theorem chunk6_122 : SectionCertificate sec6 122 := ⟨chunk6_121, by decide +kernel⟩
private theorem chunk6_123 : SectionCertificate sec6 123 := ⟨chunk6_122, by decide +kernel⟩
private theorem chunk6_124 : SectionCertificate sec6 124 := ⟨chunk6_123, by decide +kernel⟩
private theorem chunk6_125 : SectionCertificate sec6 125 := ⟨chunk6_124, by decide +kernel⟩
private theorem chunk6_126 : SectionCertificate sec6 126 := ⟨chunk6_125, by decide +kernel⟩
private theorem chunk6_127 : SectionCertificate sec6 127 := ⟨chunk6_126, by decide +kernel⟩
private theorem chunk6_128 : SectionCertificate sec6 128 := ⟨chunk6_127, by decide +kernel⟩
private theorem chunk6_129 : SectionCertificate sec6 129 := ⟨chunk6_128, by decide +kernel⟩
private theorem chunk6_130 : SectionCertificate sec6 130 := ⟨chunk6_129, by decide +kernel⟩
private theorem chunk6_131 : SectionCertificate sec6 131 := ⟨chunk6_130, by decide +kernel⟩
private theorem chunk6_132 : SectionCertificate sec6 132 := ⟨chunk6_131, by decide +kernel⟩
private theorem chunk6_133 : SectionCertificate sec6 133 := ⟨chunk6_132, by decide +kernel⟩
private theorem chunk6_134 : SectionCertificate sec6 134 := ⟨chunk6_133, by decide +kernel⟩
private theorem chunk6_135 : SectionCertificate sec6 135 := ⟨chunk6_134, by decide +kernel⟩
private theorem chunk6_136 : SectionCertificate sec6 136 := ⟨chunk6_135, by decide +kernel⟩
private theorem chunk6_137 : SectionCertificate sec6 137 := ⟨chunk6_136, by decide +kernel⟩
private theorem chunk6_138 : SectionCertificate sec6 138 := ⟨chunk6_137, by decide +kernel⟩
private theorem chunk6_139 : SectionCertificate sec6 139 := ⟨chunk6_138, by decide +kernel⟩
private theorem chunk6_140 : SectionCertificate sec6 140 := ⟨chunk6_139, by decide +kernel⟩
private theorem chunk6_141 : SectionCertificate sec6 141 := ⟨chunk6_140, by decide +kernel⟩

theorem closedActualSection6 : ClosedInTable (fun x => x ∈ sec6) := closedInTableOfCertificate chunk6_141

theorem generateActual6 {P : Nat → Prop} (closed : ClosedInTable P) (p2 : P 2) (p4 : P 4) (p5 : P 5) :
    ∀ x ∈ sec6, P x := by
  have p13 : P 13 := (closed 8 (by decide +kernel) 4 (by decide +kernel)).1 p2 p4
  have p19 : P 19 := (closed 8 (by decide +kernel) 5 (by decide +kernel)).1 p2 p5
  have p27 : P 27 := (closed 16 (by decide +kernel) 3 (by decide +kernel)).1 p4 p5
  have p101 : P 101 := (closed 9 (by decide +kernel) 1 (by decide +kernel)).1 p2 p27
  have p103 : P 103 := (closed 16 (by decide +kernel) 12 (by decide +kernel)).1 p4 p19
  have p50 : P 50 := (closed 44 (by decide +kernel) 6 (by decide +kernel)).1 p13 p19
  have p46 : P 46 := (closed 44 (by decide +kernel) 10 (by decide +kernel)).1 p13 p27
  have p105 : P 105 := (closed 59 (by decide +kernel) 12 (by decide +kernel)).1 p19 p27
  have p107 : P 107 := (closed 19 (by decide +kernel) 14 (by decide +kernel)).1 p4 p101
  have p38 : P 38 := (closed 17 (by decide +kernel) 10 (by decide +kernel)).2.1 p4 p46
  intro x hx
  simp only [sec6,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection6
#print axioms generateActual6
end W247.Cube
