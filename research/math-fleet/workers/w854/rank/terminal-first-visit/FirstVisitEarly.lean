import FirstVisit
import W854AcceptedEarly

namespace W854.FirstVisit

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exact16 : Exact W854.SmallTrajectories.ranks16 :=
  ⟨W854.SmallRanks.rank16_1, W854.SmallRanks.rank16_2, W854.SmallRanks.rank16_3, W854.SmallRanks.rank16_4, W854.SmallRanks.rank16_5,
    W854.SmallRanks.rank16_6, W854.SmallRanks.rank16_7, W854.SmallRanks.rank16_8, W854.SmallRanks.rank16_9, W854.SmallRanks.rank16_10,
    W854.SmallRanks.rank16_11, W854.SmallRanks.rank16_12, W854.SmallRanks.rank16_13, W854.SmallRanks.rank16_14, W854.SmallRanks.rank16_15,
    W854.SmallRanks.rank16_16, W854.SmallRanks.rank16_17, W854.SmallRanks.rank16_18, W854.SmallRanks.rank16_19, W854.SmallRanks.rank16_20,
    W854.SmallRanks.rank16_21, W854.SmallRanks.rank16_22, W854.SmallRanks.rank16_23, W854.SmallRanks.rank16_24, W854.SmallRanks.rank16_25,
    W854.SmallRanks.rank16_26, W854.SmallRanks.rank16_27, W854.SmallRanks.rank16_28, W854.SmallRanks.rank16_29, W854.SmallRanks.rank16_30,
    W854.SmallRanks.rank16_31, W854.SmallRanks.rank16_32, W854.SmallRanks.rank16_33, W854.SmallRanks.rank16_34, W854.SmallRanks.rank16_35,
    W854.SmallRanks.rank16_36, W854.SmallRanks.rank16_37, W854.SmallRanks.rank16_38, W854.SmallRanks.rank16_39, W854.SmallRanks.rank16_40,
    W854.SmallRanks.rank16_41, W854.SmallRanks.rank16_42, W854.SmallRanks.rank16_43, W854.SmallRanks.rank16_44, W854.SmallRanks.rank16_45,
    W854.SmallRanks.rank16_46, W854.SmallRanks.rank16_47, W854.SmallRanks.rank16_48, W854.SmallRanks.rank16_49, W854.SmallRanks.rank16_50,
    W854.SmallRanks.rank16_51, W854.SmallRanks.rank16_52, W854.SmallRanks.rank16_53, W854.SmallRanks.rank16_54, W854.SmallRanks.rank16_55,
    W854.SmallRanks.rank16_56, W854.SmallRanks.rank16_57, W854.SmallRanks.rank16_58, W854.SmallRanks.rank16_59, W854.SmallRanks.rank16_60,
    W854.SmallRanks.rank16_61, W854.SmallRanks.rank16_62, W854.SmallRanks.rank16_63, W854.SmallRanks.rank16_64, W854.SmallRanks.rank16_65,
    W854.SmallRanks.rank16_66, W854.SmallRanks.rank16_67, W854.SmallRanks.rank16_68, W854.SmallRanks.rank16_69, W854.SmallRanks.rank16_70,
    W854.SmallRanks.rank16_71, W854.SmallRanks.rank16_72, W854.SmallRanks.rank16_73, W854.SmallRanks.rank16_74, W854.SmallRanks.rank16_75,
    W854.SmallRanks.rank16_76, W854.SmallRanks.rank16_77, W854.SmallRanks.rank16_78, W854.SmallRanks.rank16_79, W854.SmallRanks.rank16_80,
    W854.SmallRanks.rank16_81, W854.SmallRanks.rank16_82, W854.SmallRanks.rank16_83, W854.SmallRanks.rank16_84, W854.SmallRanks.rank16_85,
    W854.SmallRanks.rank16_86, W854.SmallRanks.rank16_87, W854.SmallRanks.rank16_88, W854.SmallRanks.rank16_89, W854.SmallRanks.rank16_90,
    W854.SmallRanks.rank16_91, W854.SmallRanks.rank16_92, W854.SmallRanks.rank16_93, W854.SmallRanks.rank16_94, W854.SmallRanks.rank16_95,
    W854.SmallRanks.rank16_96, W854.SmallRanks.rank16_97, W854.SmallRanks.rank16_98, W854.SmallRanks.rank16_99, W854.SmallRanks.rank16_100,
    W854.SmallRanks.rank16_101, W854.SmallRanks.rank16_102, W854.SmallRanks.rank16_103, W854.SmallRanks.rank16_104, W854.SmallRanks.rank16_105,
    W854.SmallRanks.rank16_106, W854.SmallRanks.rank16_107, W854.SmallRanks.rank16_108, W854.SmallRanks.rank16_109, W854.SmallRanks.rank16_110,
    W854.SmallRanks.rank16_111, W854.SmallRanks.rank16_112, W854.SmallRanks.rank16_113, W854.SmallRanks.rank16_114, W854.SmallRanks.rank16_115,
    W854.SmallRanks.rank16_116, W854.SmallRanks.rank16_117, W854.SmallRanks.rank16_118, W854.SmallRanks.rank16_119, W854.SmallRanks.rank16_120,
    W854.SmallRanks.rank16_121, W854.SmallRanks.rank16_122, W854.SmallRanks.rank16_123, W854.SmallRanks.rank16_124, W854.SmallRanks.rank16_125,
    W854.SmallRanks.rank16_126, W854.SmallRanks.rank16_127, W854.SmallRanks.rank16_128, W854.SmallRanks.rank16_129, W854.SmallRanks.rank16_130,
    W854.SmallRanks.rank16_131, W854.SmallRanks.rank16_132, W854.SmallRanks.rank16_133, W854.SmallRanks.rank16_134, W854.SmallRanks.rank16_135,
    W854.SmallRanks.rank16_136, W854.SmallRanks.rank16_137, W854.SmallRanks.rank16_138, W854.SmallRanks.rank16_139, W854.SmallRanks.rank16_140,
    W854.SmallRanks.rank16_141, W854.SmallRanks.rank16_142, W854.SmallRanks.rank16_143, W854.SmallRanks.rank16_144, W854.SmallRanks.rank16_145,
    W854.SmallRanks.rank16_146, W854.SmallRanks.rank16_147, W854.SmallRanks.rank16_148, W854.SmallRanks.rank16_149, W854.SmallRanks.rank16_150,
    W854.SmallRanks.rank16_151, W854.SmallRanks.rank16_152, W854.SmallRanks.rank16_153, W854.SmallRanks.rank16_154, W854.SmallRanks.rank16_155,
    W854.SmallRanks.rank16_156, W854.SmallRanks.rank16_157, W854.SmallRanks.rank16_158, W854.SmallRanks.rank16_159, W854.SmallRanks.rank16_160,
    W854.SmallRanks.rank16_161, W854.SmallRanks.rank16_162, W854.SmallRanks.rank16_163, W854.SmallRanks.rank16_164, W854.SmallRanks.rank16_165,
    W854.SmallRanks.rank16_166, W854.SmallRanks.rank16_167, W854.SmallRanks.rank16_168, W854.SmallRanks.rank16_169, W854.SmallRanks.rank16_170,
    W854.SmallRanks.rank16_171, W854.SmallRanks.rank16_172, W854.SmallRanks.rank16_173, W854.SmallRanks.rank16_174, W854.SmallRanks.rank16_175,
    W854.SmallRanks.rank16_176, W854.SmallRanks.rank16_177, W854.SmallRanks.rank16_178, W854.SmallRanks.rank16_179, W854.SmallRanks.rank16_180,
    W854.SmallRanks.rank16_181, W854.SmallRanks.rank16_182, W854.SmallRanks.rank16_183, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first16 : IsLeast {j : ℕ | (W854.ExactTerminal.step 16)^[j] 1 = 1868322} 183 :=
  first (k := 16) (a := 1) exact16 (by decide +kernel)

#print axioms W854.FirstVisit.first16

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem exact17 : Exact W854.SmallTrajectories.ranks17 :=
  ⟨W854.SmallRanks.rank17_1, W854.SmallRanks.rank17_2, W854.SmallRanks.rank17_3, W854.SmallRanks.rank17_4, W854.SmallRanks.rank17_5,
    W854.SmallRanks.rank17_6, W854.SmallRanks.rank17_7, W854.SmallRanks.rank17_8, W854.SmallRanks.rank17_9, W854.SmallRanks.rank17_10,
    W854.SmallRanks.rank17_11, W854.SmallRanks.rank17_12, W854.SmallRanks.rank17_13, W854.SmallRanks.rank17_14, W854.SmallRanks.rank17_15,
    W854.SmallRanks.rank17_16, W854.SmallRanks.rank17_17, W854.SmallRanks.rank17_18, W854.SmallRanks.rank17_19, W854.SmallRanks.rank17_20,
    W854.SmallRanks.rank17_21, W854.SmallRanks.rank17_22, W854.SmallRanks.rank17_23, W854.SmallRanks.rank17_24, W854.SmallRanks.rank17_25,
    W854.SmallRanks.rank17_26, W854.SmallRanks.rank17_27, W854.SmallRanks.rank17_28, W854.SmallRanks.rank17_29, W854.SmallRanks.rank17_30,
    W854.SmallRanks.rank17_31, W854.SmallRanks.rank17_32, W854.SmallRanks.rank17_33, W854.SmallRanks.rank17_34, W854.SmallRanks.rank17_35,
    W854.SmallRanks.rank17_36, W854.SmallRanks.rank17_37, W854.SmallRanks.rank17_38, W854.SmallRanks.rank17_39, W854.SmallRanks.rank17_40,
    W854.SmallRanks.rank17_41, W854.SmallRanks.rank17_42, W854.SmallRanks.rank17_43, W854.SmallRanks.rank17_44, W854.SmallRanks.rank17_45,
    W854.SmallRanks.rank17_46, W854.SmallRanks.rank17_47, W854.SmallRanks.rank17_48, W854.SmallRanks.rank17_49, W854.SmallRanks.rank17_50,
    W854.SmallRanks.rank17_51, W854.SmallRanks.rank17_52, W854.SmallRanks.rank17_53, W854.SmallRanks.rank17_54, W854.SmallRanks.rank17_55,
    W854.SmallRanks.rank17_56, W854.SmallRanks.rank17_57, W854.SmallRanks.rank17_58, W854.SmallRanks.rank17_59, W854.SmallRanks.rank17_60,
    W854.SmallRanks.rank17_61, W854.SmallRanks.rank17_62, W854.SmallRanks.rank17_63, W854.SmallRanks.rank17_64, W854.SmallRanks.rank17_65,
    W854.SmallRanks.rank17_66, W854.SmallRanks.rank17_67, W854.SmallRanks.rank17_68, W854.SmallRanks.rank17_69, W854.SmallRanks.rank17_70,
    W854.SmallRanks.rank17_71, W854.SmallRanks.rank17_72, W854.SmallRanks.rank17_73, W854.SmallRanks.rank17_74, W854.SmallRanks.rank17_75,
    W854.SmallRanks.rank17_76, W854.SmallRanks.rank17_77, W854.SmallRanks.rank17_78, W854.SmallRanks.rank17_79, W854.SmallRanks.rank17_80,
    W854.SmallRanks.rank17_81, W854.SmallRanks.rank17_82, W854.SmallRanks.rank17_83, W854.SmallRanks.rank17_84, W854.SmallRanks.rank17_85,
    W854.SmallRanks.rank17_86, W854.SmallRanks.rank17_87, W854.SmallRanks.rank17_88, W854.SmallRanks.rank17_89, W854.SmallRanks.rank17_90,
    W854.SmallRanks.rank17_91, W854.SmallRanks.rank17_92, W854.SmallRanks.rank17_93, W854.SmallRanks.rank17_94, W854.SmallRanks.rank17_95,
    W854.SmallRanks.rank17_96, W854.SmallRanks.rank17_97, W854.SmallRanks.rank17_98, W854.SmallRanks.rank17_99, W854.SmallRanks.rank17_100,
    W854.SmallRanks.rank17_101, W854.SmallRanks.rank17_102, W854.SmallRanks.rank17_103, W854.SmallRanks.rank17_104, W854.SmallRanks.rank17_105,
    W854.SmallRanks.rank17_106, W854.SmallRanks.rank17_107, W854.SmallRanks.rank17_108, W854.SmallRanks.rank17_109, W854.SmallRanks.rank17_110,
    W854.SmallRanks.rank17_111, W854.SmallRanks.rank17_112, W854.SmallRanks.rank17_113, W854.SmallRanks.rank17_114, W854.SmallRanks.rank17_115,
    W854.SmallRanks.rank17_116, W854.SmallRanks.rank17_117, W854.SmallRanks.rank17_118, W854.SmallRanks.rank17_119, W854.SmallRanks.rank17_120,
    W854.SmallRanks.rank17_121, W854.SmallRanks.rank17_122, W854.SmallRanks.rank17_123, W854.SmallRanks.rank17_124, W854.SmallRanks.rank17_125,
    W854.SmallRanks.rank17_126, W854.SmallRanks.rank17_127, W854.SmallRanks.rank17_128, W854.SmallRanks.rank17_129, W854.SmallRanks.rank17_130,
    W854.SmallRanks.rank17_131, W854.SmallRanks.rank17_132, W854.SmallRanks.rank17_133, W854.SmallRanks.rank17_134, W854.SmallRanks.rank17_135,
    W854.SmallRanks.rank17_136, W854.SmallRanks.rank17_137, W854.SmallRanks.rank17_138, W854.SmallRanks.rank17_139, W854.SmallRanks.rank17_140,
    W854.SmallRanks.rank17_141, W854.SmallRanks.rank17_142, W854.SmallRanks.rank17_143, W854.SmallRanks.rank17_144, W854.SmallRanks.rank17_145,
    W854.SmallRanks.rank17_146, W854.SmallRanks.rank17_147, W854.SmallRanks.rank17_148, W854.SmallRanks.rank17_149, W854.SmallRanks.rank17_150,
    W854.SmallRanks.rank17_151, W854.SmallRanks.rank17_152, W854.SmallRanks.rank17_153, W854.SmallRanks.rank17_154, W854.SmallRanks.rank17_155,
    W854.SmallRanks.rank17_156, W854.SmallRanks.rank17_157, W854.SmallRanks.rank17_158, W854.SmallRanks.rank17_159, W854.SmallRanks.rank17_160,
    W854.SmallRanks.rank17_161, W854.SmallRanks.rank17_162, W854.SmallRanks.rank17_163, W854.SmallRanks.rank17_164, W854.SmallRanks.rank17_165,
    W854.SmallRanks.rank17_166, W854.SmallRanks.rank17_167, W854.SmallRanks.rank17_168, W854.SmallRanks.rank17_169, trivial⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem first17 : IsLeast {j : ℕ | (W854.ExactTerminal.step 17)^[j] 1 = 5439831} 169 :=
  first (k := 17) (a := 1) exact17 (by decide +kernel)

#print axioms W854.FirstVisit.first17

end W854.FirstVisit
