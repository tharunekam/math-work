prelude
import RowClosure
import Case4
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace W247.Cube
private theorem chunk4_0 : SectionCertificate sec4 0 := True.intro
private theorem chunk4_1 : SectionCertificate sec4 1 := ⟨chunk4_0, by decide +kernel⟩
private theorem chunk4_2 : SectionCertificate sec4 2 := ⟨chunk4_1, by decide +kernel⟩
private theorem chunk4_3 : SectionCertificate sec4 3 := ⟨chunk4_2, by decide +kernel⟩
private theorem chunk4_4 : SectionCertificate sec4 4 := ⟨chunk4_3, by decide +kernel⟩
private theorem chunk4_5 : SectionCertificate sec4 5 := ⟨chunk4_4, by decide +kernel⟩
private theorem chunk4_6 : SectionCertificate sec4 6 := ⟨chunk4_5, by decide +kernel⟩
private theorem chunk4_7 : SectionCertificate sec4 7 := ⟨chunk4_6, by decide +kernel⟩
private theorem chunk4_8 : SectionCertificate sec4 8 := ⟨chunk4_7, by decide +kernel⟩
private theorem chunk4_9 : SectionCertificate sec4 9 := ⟨chunk4_8, by decide +kernel⟩
private theorem chunk4_10 : SectionCertificate sec4 10 := ⟨chunk4_9, by decide +kernel⟩
private theorem chunk4_11 : SectionCertificate sec4 11 := ⟨chunk4_10, by decide +kernel⟩
private theorem chunk4_12 : SectionCertificate sec4 12 := ⟨chunk4_11, by decide +kernel⟩
private theorem chunk4_13 : SectionCertificate sec4 13 := ⟨chunk4_12, by decide +kernel⟩
private theorem chunk4_14 : SectionCertificate sec4 14 := ⟨chunk4_13, by decide +kernel⟩
private theorem chunk4_15 : SectionCertificate sec4 15 := ⟨chunk4_14, by decide +kernel⟩
private theorem chunk4_16 : SectionCertificate sec4 16 := ⟨chunk4_15, by decide +kernel⟩
private theorem chunk4_17 : SectionCertificate sec4 17 := ⟨chunk4_16, by decide +kernel⟩
private theorem chunk4_18 : SectionCertificate sec4 18 := ⟨chunk4_17, by decide +kernel⟩
private theorem chunk4_19 : SectionCertificate sec4 19 := ⟨chunk4_18, by decide +kernel⟩
private theorem chunk4_20 : SectionCertificate sec4 20 := ⟨chunk4_19, by decide +kernel⟩
private theorem chunk4_21 : SectionCertificate sec4 21 := ⟨chunk4_20, by decide +kernel⟩
private theorem chunk4_22 : SectionCertificate sec4 22 := ⟨chunk4_21, by decide +kernel⟩
private theorem chunk4_23 : SectionCertificate sec4 23 := ⟨chunk4_22, by decide +kernel⟩
private theorem chunk4_24 : SectionCertificate sec4 24 := ⟨chunk4_23, by decide +kernel⟩
private theorem chunk4_25 : SectionCertificate sec4 25 := ⟨chunk4_24, by decide +kernel⟩
private theorem chunk4_26 : SectionCertificate sec4 26 := ⟨chunk4_25, by decide +kernel⟩
private theorem chunk4_27 : SectionCertificate sec4 27 := ⟨chunk4_26, by decide +kernel⟩
private theorem chunk4_28 : SectionCertificate sec4 28 := ⟨chunk4_27, by decide +kernel⟩
private theorem chunk4_29 : SectionCertificate sec4 29 := ⟨chunk4_28, by decide +kernel⟩
private theorem chunk4_30 : SectionCertificate sec4 30 := ⟨chunk4_29, by decide +kernel⟩
private theorem chunk4_31 : SectionCertificate sec4 31 := ⟨chunk4_30, by decide +kernel⟩
private theorem chunk4_32 : SectionCertificate sec4 32 := ⟨chunk4_31, by decide +kernel⟩
private theorem chunk4_33 : SectionCertificate sec4 33 := ⟨chunk4_32, by decide +kernel⟩
private theorem chunk4_34 : SectionCertificate sec4 34 := ⟨chunk4_33, by decide +kernel⟩
private theorem chunk4_35 : SectionCertificate sec4 35 := ⟨chunk4_34, by decide +kernel⟩
private theorem chunk4_36 : SectionCertificate sec4 36 := ⟨chunk4_35, by decide +kernel⟩
private theorem chunk4_37 : SectionCertificate sec4 37 := ⟨chunk4_36, by decide +kernel⟩
private theorem chunk4_38 : SectionCertificate sec4 38 := ⟨chunk4_37, by decide +kernel⟩
private theorem chunk4_39 : SectionCertificate sec4 39 := ⟨chunk4_38, by decide +kernel⟩
private theorem chunk4_40 : SectionCertificate sec4 40 := ⟨chunk4_39, by decide +kernel⟩
private theorem chunk4_41 : SectionCertificate sec4 41 := ⟨chunk4_40, by decide +kernel⟩
private theorem chunk4_42 : SectionCertificate sec4 42 := ⟨chunk4_41, by decide +kernel⟩
private theorem chunk4_43 : SectionCertificate sec4 43 := ⟨chunk4_42, by decide +kernel⟩
private theorem chunk4_44 : SectionCertificate sec4 44 := ⟨chunk4_43, by decide +kernel⟩
private theorem chunk4_45 : SectionCertificate sec4 45 := ⟨chunk4_44, by decide +kernel⟩
private theorem chunk4_46 : SectionCertificate sec4 46 := ⟨chunk4_45, by decide +kernel⟩
private theorem chunk4_47 : SectionCertificate sec4 47 := ⟨chunk4_46, by decide +kernel⟩
private theorem chunk4_48 : SectionCertificate sec4 48 := ⟨chunk4_47, by decide +kernel⟩
private theorem chunk4_49 : SectionCertificate sec4 49 := ⟨chunk4_48, by decide +kernel⟩
private theorem chunk4_50 : SectionCertificate sec4 50 := ⟨chunk4_49, by decide +kernel⟩
private theorem chunk4_51 : SectionCertificate sec4 51 := ⟨chunk4_50, by decide +kernel⟩
private theorem chunk4_52 : SectionCertificate sec4 52 := ⟨chunk4_51, by decide +kernel⟩
private theorem chunk4_53 : SectionCertificate sec4 53 := ⟨chunk4_52, by decide +kernel⟩
private theorem chunk4_54 : SectionCertificate sec4 54 := ⟨chunk4_53, by decide +kernel⟩
private theorem chunk4_55 : SectionCertificate sec4 55 := ⟨chunk4_54, by decide +kernel⟩
private theorem chunk4_56 : SectionCertificate sec4 56 := ⟨chunk4_55, by decide +kernel⟩
private theorem chunk4_57 : SectionCertificate sec4 57 := ⟨chunk4_56, by decide +kernel⟩
private theorem chunk4_58 : SectionCertificate sec4 58 := ⟨chunk4_57, by decide +kernel⟩
private theorem chunk4_59 : SectionCertificate sec4 59 := ⟨chunk4_58, by decide +kernel⟩
private theorem chunk4_60 : SectionCertificate sec4 60 := ⟨chunk4_59, by decide +kernel⟩
private theorem chunk4_61 : SectionCertificate sec4 61 := ⟨chunk4_60, by decide +kernel⟩
private theorem chunk4_62 : SectionCertificate sec4 62 := ⟨chunk4_61, by decide +kernel⟩
private theorem chunk4_63 : SectionCertificate sec4 63 := ⟨chunk4_62, by decide +kernel⟩
private theorem chunk4_64 : SectionCertificate sec4 64 := ⟨chunk4_63, by decide +kernel⟩
private theorem chunk4_65 : SectionCertificate sec4 65 := ⟨chunk4_64, by decide +kernel⟩
private theorem chunk4_66 : SectionCertificate sec4 66 := ⟨chunk4_65, by decide +kernel⟩
private theorem chunk4_67 : SectionCertificate sec4 67 := ⟨chunk4_66, by decide +kernel⟩
private theorem chunk4_68 : SectionCertificate sec4 68 := ⟨chunk4_67, by decide +kernel⟩
private theorem chunk4_69 : SectionCertificate sec4 69 := ⟨chunk4_68, by decide +kernel⟩
private theorem chunk4_70 : SectionCertificate sec4 70 := ⟨chunk4_69, by decide +kernel⟩
private theorem chunk4_71 : SectionCertificate sec4 71 := ⟨chunk4_70, by decide +kernel⟩
private theorem chunk4_72 : SectionCertificate sec4 72 := ⟨chunk4_71, by decide +kernel⟩
private theorem chunk4_73 : SectionCertificate sec4 73 := ⟨chunk4_72, by decide +kernel⟩
private theorem chunk4_74 : SectionCertificate sec4 74 := ⟨chunk4_73, by decide +kernel⟩
private theorem chunk4_75 : SectionCertificate sec4 75 := ⟨chunk4_74, by decide +kernel⟩
private theorem chunk4_76 : SectionCertificate sec4 76 := ⟨chunk4_75, by decide +kernel⟩
private theorem chunk4_77 : SectionCertificate sec4 77 := ⟨chunk4_76, by decide +kernel⟩
private theorem chunk4_78 : SectionCertificate sec4 78 := ⟨chunk4_77, by decide +kernel⟩
private theorem chunk4_79 : SectionCertificate sec4 79 := ⟨chunk4_78, by decide +kernel⟩
private theorem chunk4_80 : SectionCertificate sec4 80 := ⟨chunk4_79, by decide +kernel⟩
private theorem chunk4_81 : SectionCertificate sec4 81 := ⟨chunk4_80, by decide +kernel⟩
private theorem chunk4_82 : SectionCertificate sec4 82 := ⟨chunk4_81, by decide +kernel⟩
private theorem chunk4_83 : SectionCertificate sec4 83 := ⟨chunk4_82, by decide +kernel⟩
private theorem chunk4_84 : SectionCertificate sec4 84 := ⟨chunk4_83, by decide +kernel⟩
private theorem chunk4_85 : SectionCertificate sec4 85 := ⟨chunk4_84, by decide +kernel⟩
private theorem chunk4_86 : SectionCertificate sec4 86 := ⟨chunk4_85, by decide +kernel⟩
private theorem chunk4_87 : SectionCertificate sec4 87 := ⟨chunk4_86, by decide +kernel⟩
private theorem chunk4_88 : SectionCertificate sec4 88 := ⟨chunk4_87, by decide +kernel⟩
private theorem chunk4_89 : SectionCertificate sec4 89 := ⟨chunk4_88, by decide +kernel⟩
private theorem chunk4_90 : SectionCertificate sec4 90 := ⟨chunk4_89, by decide +kernel⟩
private theorem chunk4_91 : SectionCertificate sec4 91 := ⟨chunk4_90, by decide +kernel⟩
private theorem chunk4_92 : SectionCertificate sec4 92 := ⟨chunk4_91, by decide +kernel⟩
private theorem chunk4_93 : SectionCertificate sec4 93 := ⟨chunk4_92, by decide +kernel⟩
private theorem chunk4_94 : SectionCertificate sec4 94 := ⟨chunk4_93, by decide +kernel⟩
private theorem chunk4_95 : SectionCertificate sec4 95 := ⟨chunk4_94, by decide +kernel⟩
private theorem chunk4_96 : SectionCertificate sec4 96 := ⟨chunk4_95, by decide +kernel⟩
private theorem chunk4_97 : SectionCertificate sec4 97 := ⟨chunk4_96, by decide +kernel⟩
private theorem chunk4_98 : SectionCertificate sec4 98 := ⟨chunk4_97, by decide +kernel⟩
private theorem chunk4_99 : SectionCertificate sec4 99 := ⟨chunk4_98, by decide +kernel⟩
private theorem chunk4_100 : SectionCertificate sec4 100 := ⟨chunk4_99, by decide +kernel⟩
private theorem chunk4_101 : SectionCertificate sec4 101 := ⟨chunk4_100, by decide +kernel⟩
private theorem chunk4_102 : SectionCertificate sec4 102 := ⟨chunk4_101, by decide +kernel⟩
private theorem chunk4_103 : SectionCertificate sec4 103 := ⟨chunk4_102, by decide +kernel⟩
private theorem chunk4_104 : SectionCertificate sec4 104 := ⟨chunk4_103, by decide +kernel⟩
private theorem chunk4_105 : SectionCertificate sec4 105 := ⟨chunk4_104, by decide +kernel⟩
private theorem chunk4_106 : SectionCertificate sec4 106 := ⟨chunk4_105, by decide +kernel⟩
private theorem chunk4_107 : SectionCertificate sec4 107 := ⟨chunk4_106, by decide +kernel⟩
private theorem chunk4_108 : SectionCertificate sec4 108 := ⟨chunk4_107, by decide +kernel⟩
private theorem chunk4_109 : SectionCertificate sec4 109 := ⟨chunk4_108, by decide +kernel⟩
private theorem chunk4_110 : SectionCertificate sec4 110 := ⟨chunk4_109, by decide +kernel⟩
private theorem chunk4_111 : SectionCertificate sec4 111 := ⟨chunk4_110, by decide +kernel⟩
private theorem chunk4_112 : SectionCertificate sec4 112 := ⟨chunk4_111, by decide +kernel⟩
private theorem chunk4_113 : SectionCertificate sec4 113 := ⟨chunk4_112, by decide +kernel⟩
private theorem chunk4_114 : SectionCertificate sec4 114 := ⟨chunk4_113, by decide +kernel⟩
private theorem chunk4_115 : SectionCertificate sec4 115 := ⟨chunk4_114, by decide +kernel⟩
private theorem chunk4_116 : SectionCertificate sec4 116 := ⟨chunk4_115, by decide +kernel⟩
private theorem chunk4_117 : SectionCertificate sec4 117 := ⟨chunk4_116, by decide +kernel⟩
private theorem chunk4_118 : SectionCertificate sec4 118 := ⟨chunk4_117, by decide +kernel⟩
private theorem chunk4_119 : SectionCertificate sec4 119 := ⟨chunk4_118, by decide +kernel⟩
private theorem chunk4_120 : SectionCertificate sec4 120 := ⟨chunk4_119, by decide +kernel⟩
private theorem chunk4_121 : SectionCertificate sec4 121 := ⟨chunk4_120, by decide +kernel⟩
private theorem chunk4_122 : SectionCertificate sec4 122 := ⟨chunk4_121, by decide +kernel⟩
private theorem chunk4_123 : SectionCertificate sec4 123 := ⟨chunk4_122, by decide +kernel⟩
private theorem chunk4_124 : SectionCertificate sec4 124 := ⟨chunk4_123, by decide +kernel⟩
private theorem chunk4_125 : SectionCertificate sec4 125 := ⟨chunk4_124, by decide +kernel⟩
private theorem chunk4_126 : SectionCertificate sec4 126 := ⟨chunk4_125, by decide +kernel⟩
private theorem chunk4_127 : SectionCertificate sec4 127 := ⟨chunk4_126, by decide +kernel⟩
private theorem chunk4_128 : SectionCertificate sec4 128 := ⟨chunk4_127, by decide +kernel⟩
private theorem chunk4_129 : SectionCertificate sec4 129 := ⟨chunk4_128, by decide +kernel⟩
private theorem chunk4_130 : SectionCertificate sec4 130 := ⟨chunk4_129, by decide +kernel⟩
private theorem chunk4_131 : SectionCertificate sec4 131 := ⟨chunk4_130, by decide +kernel⟩
private theorem chunk4_132 : SectionCertificate sec4 132 := ⟨chunk4_131, by decide +kernel⟩
private theorem chunk4_133 : SectionCertificate sec4 133 := ⟨chunk4_132, by decide +kernel⟩
private theorem chunk4_134 : SectionCertificate sec4 134 := ⟨chunk4_133, by decide +kernel⟩
private theorem chunk4_135 : SectionCertificate sec4 135 := ⟨chunk4_134, by decide +kernel⟩
private theorem chunk4_136 : SectionCertificate sec4 136 := ⟨chunk4_135, by decide +kernel⟩
private theorem chunk4_137 : SectionCertificate sec4 137 := ⟨chunk4_136, by decide +kernel⟩
private theorem chunk4_138 : SectionCertificate sec4 138 := ⟨chunk4_137, by decide +kernel⟩
private theorem chunk4_139 : SectionCertificate sec4 139 := ⟨chunk4_138, by decide +kernel⟩
private theorem chunk4_140 : SectionCertificate sec4 140 := ⟨chunk4_139, by decide +kernel⟩
private theorem chunk4_141 : SectionCertificate sec4 141 := ⟨chunk4_140, by decide +kernel⟩

theorem closedActualSection4 : ClosedInTable (fun x => x ∈ sec4) := closedInTableOfCertificate chunk4_141

theorem generateActual4 {P : Nat → Prop} (closed : ClosedInTable P) (p2 : P 2) (p3 : P 3) (p5 : P 5) :
    ∀ x ∈ sec4, P x := by
  have p11 : P 11 := (closed 8 (by decide +kernel) 3 (by decide +kernel)).1 p2 p3
  have p19 : P 19 := (closed 8 (by decide +kernel) 5 (by decide +kernel)).1 p2 p5
  have p23 : P 23 := (closed 12 (by decide +kernel) 4 (by decide +kernel)).1 p3 p5
  have p77 : P 77 := (closed 8 (by decide +kernel) 13 (by decide +kernel)).1 p2 p23
  have p79 : P 79 := (closed 12 (by decide +kernel) 13 (by decide +kernel)).1 p3 p19
  have p81 : P 81 := (closed 38 (by decide +kernel) 12 (by decide +kernel)).1 p11 p19
  have p52 : P 52 := (closed 39 (by decide +kernel) 0 (by decide +kernel)).1 p11 p23
  have p83 : P 83 := (closed 59 (by decide +kernel) 10 (by decide +kernel)).1 p19 p23
  have p85 : P 85 := (closed 15 (by decide +kernel) 0 (by decide +kernel)).1 p3 p77
  have p87 : P 87 := (closed 14 (by decide +kernel) 0 (by decide +kernel)).1 p3 p52
  intro x hx
  simp only [sec4,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e <;> subst x <;> assumption
#print axioms closedActualSection4
#print axioms generateActual4
end W247.Cube
