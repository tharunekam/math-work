import MachineAdapter
import Program

namespace OMA.TspRecovery
open OMA.S_mo_515627

def codeAt (tour : Bool) (pc : Nat) : Instruction :=
  (program tour)[pc]?.getD (.nset 1 0)

noncomputable def follow (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    List Nat → Registers → Registers
  | [],s => s
  | pc::pcs,s => follow tour w o limit pcs (advance (codeAt tour pc) s w o limit)

def aligned (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat) :
    List Nat → Registers → Prop
  | [],_ => True
  | pc::pcs,s => (s.pc=pc ∧ aligned tour w o limit pcs (advance (codeAt tour pc) s w o limit))

theorem follow_sound (tour : Bool) (w : Nat → Nat → ℝ) (o : EdgeOracle) (limit : Nat)
    (pcs : List Nat) (s : Registers) (valid : ∀ i∈pcs, i<217)
    (agree : aligned tour w o limit pcs s) :
    W254.Exec (program tour) w o limit pcs.length s (follow tour w o limit pcs s) := by
  induction pcs generalizing s with
  | nil => exact .zero s
  | cons pc pcs ih =>
    have hlt : pc < (program tour).length := by rw [program_length]; exact valid pc (by simp)
    have hit : (program tour)[s.pc]?=some (codeAt tour pc) := by
      rw [agree.1]
      simp only [codeAt,List.getElem?_eq_getElem hlt,Option.getD_some]
    exact .more hit (ih _ (fun i hi => valid i (.tail _ hi)) agree.2)

@[simp] theorem codeAt_0 (tour : Bool) : codeAt tour 0 = .nset 1 0 := rfl
@[simp] theorem codeAt_1 (tour : Bool) : codeAt tour 1 = .nset 2 1 := rfl
@[simp] theorem codeAt_2 (tour : Bool) : codeAt tour 2 = .nset 20 (if tour then 1 else 0) := rfl
@[simp] theorem codeAt_3 (tour : Bool) : codeAt tour 3 = .nset 21 64 := rfl
@[simp] theorem codeAt_4 (tour : Bool) : codeAt tour 4 = .nplus 4 0 21 := rfl
@[simp] theorem codeAt_5 (tour : Bool) : codeAt tour 5 = .nplus 5 4 0 := rfl
@[simp] theorem codeAt_6 (tour : Bool) : codeAt tour 6 = .nminus 3 0 2 := rfl
@[simp] theorem codeAt_7 (tour : Bool) : codeAt tour 7 = .nminus 6 0 20 := rfl
@[simp] theorem codeAt_8 (tour : Bool) : codeAt tour 8 = .nset 7 0 := rfl
@[simp] theorem codeAt_9 (tour : Bool) : codeAt tour 9 = .nset 18 0 := rfl
@[simp] theorem codeAt_10 (tour : Bool) : codeAt tour 10 = .nset 19 1 := rfl
@[simp] theorem codeAt_11 (tour : Bool) : codeAt tour 11 = .rconst 0 0 := rfl
@[simp] theorem codeAt_12 (tour : Bool) : codeAt tour 12 = .rconst 1 1 := rfl
@[simp] theorem codeAt_13 (tour : Bool) : codeAt tour 13 = .rconst 2 3 := rfl
@[simp] theorem codeAt_14 (tour : Bool) : codeAt tour 14 = .rconst 3 0 := rfl
@[simp] theorem codeAt_15 (tour : Bool) : codeAt tour 15 = .rconst 5 1 := rfl
@[simp] theorem codeAt_16 (tour : Bool) : codeAt tour 16 = .rconst 7 6 := rfl
@[simp] theorem codeAt_17 (tour : Bool) : codeAt tour 17 = .branchN 20 1 20 18 := rfl
@[simp] theorem codeAt_18 (tour : Bool) : codeAt tour 18 = .nstore 5 3 := rfl
@[simp] theorem codeAt_19 (tour : Bool) : codeAt tour 19 = .nset 18 1 := rfl
@[simp] theorem codeAt_20 (tour : Bool) : codeAt tour 20 = .branchN 6 7 26 21 := rfl
@[simp] theorem codeAt_21 (tour : Bool) : codeAt tour 21 = .nplus 9 4 7 := rfl
@[simp] theorem codeAt_22 (tour : Bool) : codeAt tour 22 = .nstore 9 7 := rfl
@[simp] theorem codeAt_23 (tour : Bool) : codeAt tour 23 = .nplus 7 7 2 := rfl
@[simp] theorem codeAt_24 (tour : Bool) : codeAt tour 24 = .rplus 3 3 1 := rfl
@[simp] theorem codeAt_25 (tour : Bool) : codeAt tour 25 = .branchN 1 1 20 20 := rfl
@[simp] theorem codeAt_26 (tour : Bool) : codeAt tour 26 = .nset 7 0 := rfl
@[simp] theorem codeAt_27 (tour : Bool) : codeAt tour 27 = .branchN 0 7 37 28 := rfl
@[simp] theorem codeAt_28 (tour : Bool) : codeAt tour 28 = .nset 8 0 := rfl
@[simp] theorem codeAt_29 (tour : Bool) : codeAt tour 29 = .branchN 0 8 35 30 := rfl
@[simp] theorem codeAt_30 (tour : Bool) : codeAt tour 30 = .readWeight 11 7 8 := rfl
@[simp] theorem codeAt_31 (tour : Bool) : codeAt tour 31 = .rtimes 11 11 11 := rfl
@[simp] theorem codeAt_32 (tour : Bool) : codeAt tour 32 = .rplus 5 5 11 := rfl
@[simp] theorem codeAt_33 (tour : Bool) : codeAt tour 33 = .nplus 8 8 2 := rfl
@[simp] theorem codeAt_34 (tour : Bool) : codeAt tour 34 = .branchN 1 1 29 29 := rfl
@[simp] theorem codeAt_35 (tour : Bool) : codeAt tour 35 = .nplus 7 7 2 := rfl
@[simp] theorem codeAt_36 (tour : Bool) : codeAt tour 36 = .branchN 1 1 27 27 := rfl
@[simp] theorem codeAt_37 (tour : Bool) : codeAt tour 37 = .rtimes 4 2 5 := rfl
@[simp] theorem codeAt_38 (tour : Bool) : codeAt tour 38 = .rplus 4 4 1 := rfl
@[simp] theorem codeAt_39 (tour : Bool) : codeAt tour 39 = .branchN 6 2 109 40 := rfl
@[simp] theorem codeAt_40 (tour : Bool) : codeAt tour 40 = .rtimes 6 7 3 := rfl
@[simp] theorem codeAt_41 (tour : Bool) : codeAt tour 41 = .rplus 6 6 1 := rfl
@[simp] theorem codeAt_42 (tour : Bool) : codeAt tour 42 = .rtimes 6 6 4 := rfl
@[simp] theorem codeAt_43 (tour : Bool) : codeAt tour 43 = .nset 7 0 := rfl
@[simp] theorem codeAt_44 (tour : Bool) : codeAt tour 44 = .branchN 6 7 83 45 := rfl
@[simp] theorem codeAt_45 (tour : Bool) : codeAt tour 45 = .nplus 9 4 7 := rfl
@[simp] theorem codeAt_46 (tour : Bool) : codeAt tour 46 = .nload 10 9 := rfl
@[simp] theorem codeAt_47 (tour : Bool) : codeAt tour 47 = .nset 8 0 := rfl
@[simp] theorem codeAt_48 (tour : Bool) : codeAt tour 48 = .branchN 6 8 81 49 := rfl
@[simp] theorem codeAt_49 (tour : Bool) : codeAt tour 49 = .nplus 9 4 8 := rfl
@[simp] theorem codeAt_50 (tour : Bool) : codeAt tour 50 = .nload 11 9 := rfl
@[simp] theorem codeAt_51 (tour : Bool) : codeAt tour 51 = .readWeight 8 10 11 := rfl
@[simp] theorem codeAt_52 (tour : Bool) : codeAt tour 52 = .branchN 20 1 57 53 := rfl
@[simp] theorem codeAt_53 (tour : Bool) : codeAt tour 53 = .readWeight 11 3 10 := rfl
@[simp] theorem codeAt_54 (tour : Bool) : codeAt tour 54 = .rminus 8 8 11 := rfl
@[simp] theorem codeAt_55 (tour : Bool) : codeAt tour 55 = .readWeight 11 3 11 := rfl
@[simp] theorem codeAt_56 (tour : Bool) : codeAt tour 56 = .rminus 8 8 11 := rfl
@[simp] theorem codeAt_57 (tour : Bool) : codeAt tour 57 = .branchN 19 1 58 78 := rfl
@[simp] theorem codeAt_58 (tour : Bool) : codeAt tour 58 = .readWeight 9 16 10 := rfl
@[simp] theorem codeAt_59 (tour : Bool) : codeAt tour 59 = .branchN 20 1 64 60 := rfl
@[simp] theorem codeAt_60 (tour : Bool) : codeAt tour 60 = .readWeight 11 3 16 := rfl
@[simp] theorem codeAt_61 (tour : Bool) : codeAt tour 61 = .rminus 9 9 11 := rfl
@[simp] theorem codeAt_62 (tour : Bool) : codeAt tour 62 = .readWeight 11 3 10 := rfl
@[simp] theorem codeAt_63 (tour : Bool) : codeAt tour 63 = .rminus 9 9 11 := rfl
@[simp] theorem codeAt_64 (tour : Bool) : codeAt tour 64 = .readWeight 10 16 11 := rfl
@[simp] theorem codeAt_65 (tour : Bool) : codeAt tour 65 = .branchN 20 1 70 66 := rfl
@[simp] theorem codeAt_66 (tour : Bool) : codeAt tour 66 = .readWeight 11 3 16 := rfl
@[simp] theorem codeAt_67 (tour : Bool) : codeAt tour 67 = .rminus 10 10 11 := rfl
@[simp] theorem codeAt_68 (tour : Bool) : codeAt tour 68 = .readWeight 11 3 11 := rfl
@[simp] theorem codeAt_69 (tour : Bool) : codeAt tour 69 = .rminus 10 10 11 := rfl
@[simp] theorem codeAt_70 (tour : Bool) : codeAt tour 70 = .rminus 8 8 9 := rfl
@[simp] theorem codeAt_71 (tour : Bool) : codeAt tour 71 = .rminus 8 8 10 := rfl
@[simp] theorem codeAt_72 (tour : Bool) : codeAt tour 72 = .branchN 10 15 73 75 := rfl
@[simp] theorem codeAt_73 (tour : Bool) : codeAt tour 73 = .branchN 15 10 74 75 := rfl
@[simp] theorem codeAt_74 (tour : Bool) : codeAt tour 74 = .rplus 8 8 6 := rfl
@[simp] theorem codeAt_75 (tour : Bool) : codeAt tour 75 = .branchN 11 15 76 78 := rfl
@[simp] theorem codeAt_76 (tour : Bool) : codeAt tour 76 = .branchN 15 11 77 78 := rfl
@[simp] theorem codeAt_77 (tour : Bool) : codeAt tour 77 = .rplus 8 8 6 := rfl
@[simp] theorem codeAt_78 (tour : Bool) : codeAt tour 78 = .queryEntry 7 8 8 := rfl
@[simp] theorem codeAt_79 (tour : Bool) : codeAt tour 79 = .nplus 8 8 2 := rfl
@[simp] theorem codeAt_80 (tour : Bool) : codeAt tour 80 = .branchN 1 1 48 48 := rfl
@[simp] theorem codeAt_81 (tour : Bool) : codeAt tour 81 = .nplus 7 7 2 := rfl
@[simp] theorem codeAt_82 (tour : Bool) : codeAt tour 82 = .branchN 1 1 44 44 := rfl
@[simp] theorem codeAt_83 (tour : Bool) : codeAt tour 83 = .ask 6 12 13 := rfl
@[simp] theorem codeAt_84 (tour : Bool) : codeAt tour 84 = .nplus 9 4 12 := rfl
@[simp] theorem codeAt_85 (tour : Bool) : codeAt tour 85 = .nload 10 9 := rfl
@[simp] theorem codeAt_86 (tour : Bool) : codeAt tour 86 = .nplus 9 4 13 := rfl
@[simp] theorem codeAt_87 (tour : Bool) : codeAt tour 87 = .nload 11 9 := rfl
@[simp] theorem codeAt_88 (tour : Bool) : codeAt tour 88 = .branchN 19 1 92 89 := rfl
@[simp] theorem codeAt_89 (tour : Bool) : codeAt tour 89 = .nplus 15 11 1 := rfl
@[simp] theorem codeAt_90 (tour : Bool) : codeAt tour 90 = .nset 19 0 := rfl
@[simp] theorem codeAt_91 (tour : Bool) : codeAt tour 91 = .branchN 1 1 97 97 := rfl
@[simp] theorem codeAt_92 (tour : Bool) : codeAt tour 92 = .branchN 10 15 93 97 := rfl
@[simp] theorem codeAt_93 (tour : Bool) : codeAt tour 93 = .branchN 15 10 94 97 := rfl
@[simp] theorem codeAt_94 (tour : Bool) : codeAt tour 94 = .nplus 14 13 1 := rfl
@[simp] theorem codeAt_95 (tour : Bool) : codeAt tour 95 = .nplus 16 11 1 := rfl
@[simp] theorem codeAt_96 (tour : Bool) : codeAt tour 96 = .branchN 1 1 99 99 := rfl
@[simp] theorem codeAt_97 (tour : Bool) : codeAt tour 97 = .nplus 14 12 1 := rfl
@[simp] theorem codeAt_98 (tour : Bool) : codeAt tour 98 = .nplus 16 10 1 := rfl
@[simp] theorem codeAt_99 (tour : Bool) : codeAt tour 99 = .nplus 9 5 18 := rfl
@[simp] theorem codeAt_100 (tour : Bool) : codeAt tour 100 = .nstore 9 16 := rfl
@[simp] theorem codeAt_101 (tour : Bool) : codeAt tour 101 = .nplus 18 18 2 := rfl
@[simp] theorem codeAt_102 (tour : Bool) : codeAt tour 102 = .nminus 6 6 2 := rfl
@[simp] theorem codeAt_103 (tour : Bool) : codeAt tour 103 = .rminus 3 3 1 := rfl
@[simp] theorem codeAt_104 (tour : Bool) : codeAt tour 104 = .nplus 9 4 6 := rfl
@[simp] theorem codeAt_105 (tour : Bool) : codeAt tour 105 = .nload 17 9 := rfl
@[simp] theorem codeAt_106 (tour : Bool) : codeAt tour 106 = .nplus 9 4 14 := rfl
@[simp] theorem codeAt_107 (tour : Bool) : codeAt tour 107 = .nstore 9 17 := rfl
@[simp] theorem codeAt_108 (tour : Bool) : codeAt tour 108 = .branchN 1 1 39 39 := rfl
@[simp] theorem codeAt_109 (tour : Bool) : codeAt tour 109 = .nload 17 4 := rfl
@[simp] theorem codeAt_110 (tour : Bool) : codeAt tour 110 = .nplus 9 5 18 := rfl
@[simp] theorem codeAt_111 (tour : Bool) : codeAt tour 111 = .nstore 9 17 := rfl
@[simp] theorem codeAt_112 (tour : Bool) : codeAt tour 112 = .nset 21 32 := rfl
@[simp] theorem codeAt_113 (tour : Bool) : codeAt tour 113 = .nplus 7 0 1 := rfl
@[simp] theorem codeAt_114 (tour : Bool) : codeAt tour 114 = .branchN 7 21 120 115 := rfl
@[simp] theorem codeAt_115 (tour : Bool) : codeAt tour 115 = .nminus 7 7 2 := rfl
@[simp] theorem codeAt_116 (tour : Bool) : codeAt tour 116 = .nplus 9 5 7 := rfl
@[simp] theorem codeAt_117 (tour : Bool) : codeAt tour 117 = .nload 17 9 := rfl
@[simp] theorem codeAt_118 (tour : Bool) : codeAt tour 118 = .nstore 7 17 := rfl
@[simp] theorem codeAt_119 (tour : Bool) : codeAt tour 119 = .branchN 1 1 114 114 := rfl
@[simp] theorem codeAt_120 (tour : Bool) : codeAt tour 120 = .nplus 31 5 1 := rfl
@[simp] theorem codeAt_121 (tour : Bool) : codeAt tour 121 = .nset 30 1 := rfl
@[simp] theorem codeAt_122 (tour : Bool) : codeAt tour 122 = .nset 0 0 := rfl
@[simp] theorem codeAt_123 (tour : Bool) : codeAt tour 123 = .nplus 0 31 0 := rfl
@[simp] theorem codeAt_124 (tour : Bool) : codeAt tour 124 = .nset 1 1 := rfl
@[simp] theorem codeAt_125 (tour : Bool) : codeAt tour 125 = .nplus 1 31 1 := rfl
@[simp] theorem codeAt_126 (tour : Bool) : codeAt tour 126 = .nset 2 2 := rfl
@[simp] theorem codeAt_127 (tour : Bool) : codeAt tour 127 = .nplus 2 31 2 := rfl
@[simp] theorem codeAt_128 (tour : Bool) : codeAt tour 128 = .nset 3 3 := rfl
@[simp] theorem codeAt_129 (tour : Bool) : codeAt tour 129 = .nplus 3 31 3 := rfl
@[simp] theorem codeAt_130 (tour : Bool) : codeAt tour 130 = .nset 4 4 := rfl
@[simp] theorem codeAt_131 (tour : Bool) : codeAt tour 131 = .nplus 4 31 4 := rfl
@[simp] theorem codeAt_132 (tour : Bool) : codeAt tour 132 = .nset 5 5 := rfl
@[simp] theorem codeAt_133 (tour : Bool) : codeAt tour 133 = .nplus 5 31 5 := rfl
@[simp] theorem codeAt_134 (tour : Bool) : codeAt tour 134 = .nset 6 6 := rfl
@[simp] theorem codeAt_135 (tour : Bool) : codeAt tour 135 = .nplus 6 31 6 := rfl
@[simp] theorem codeAt_136 (tour : Bool) : codeAt tour 136 = .nset 7 7 := rfl
@[simp] theorem codeAt_137 (tour : Bool) : codeAt tour 137 = .nplus 7 31 7 := rfl
@[simp] theorem codeAt_138 (tour : Bool) : codeAt tour 138 = .nset 8 8 := rfl
@[simp] theorem codeAt_139 (tour : Bool) : codeAt tour 139 = .nplus 8 31 8 := rfl
@[simp] theorem codeAt_140 (tour : Bool) : codeAt tour 140 = .nset 9 9 := rfl
@[simp] theorem codeAt_141 (tour : Bool) : codeAt tour 141 = .nplus 9 31 9 := rfl
@[simp] theorem codeAt_142 (tour : Bool) : codeAt tour 142 = .nset 10 10 := rfl
@[simp] theorem codeAt_143 (tour : Bool) : codeAt tour 143 = .nplus 10 31 10 := rfl
@[simp] theorem codeAt_144 (tour : Bool) : codeAt tour 144 = .nset 11 11 := rfl
@[simp] theorem codeAt_145 (tour : Bool) : codeAt tour 145 = .nplus 11 31 11 := rfl
@[simp] theorem codeAt_146 (tour : Bool) : codeAt tour 146 = .nset 12 12 := rfl
@[simp] theorem codeAt_147 (tour : Bool) : codeAt tour 147 = .nplus 12 31 12 := rfl
@[simp] theorem codeAt_148 (tour : Bool) : codeAt tour 148 = .nset 13 13 := rfl
@[simp] theorem codeAt_149 (tour : Bool) : codeAt tour 149 = .nplus 13 31 13 := rfl
@[simp] theorem codeAt_150 (tour : Bool) : codeAt tour 150 = .nset 14 14 := rfl
@[simp] theorem codeAt_151 (tour : Bool) : codeAt tour 151 = .nplus 14 31 14 := rfl
@[simp] theorem codeAt_152 (tour : Bool) : codeAt tour 152 = .nset 15 15 := rfl
@[simp] theorem codeAt_153 (tour : Bool) : codeAt tour 153 = .nplus 15 31 15 := rfl
@[simp] theorem codeAt_154 (tour : Bool) : codeAt tour 154 = .nset 16 16 := rfl
@[simp] theorem codeAt_155 (tour : Bool) : codeAt tour 155 = .nplus 16 31 16 := rfl
@[simp] theorem codeAt_156 (tour : Bool) : codeAt tour 156 = .nset 17 17 := rfl
@[simp] theorem codeAt_157 (tour : Bool) : codeAt tour 157 = .nplus 17 31 17 := rfl
@[simp] theorem codeAt_158 (tour : Bool) : codeAt tour 158 = .nset 18 18 := rfl
@[simp] theorem codeAt_159 (tour : Bool) : codeAt tour 159 = .nplus 18 31 18 := rfl
@[simp] theorem codeAt_160 (tour : Bool) : codeAt tour 160 = .nset 19 19 := rfl
@[simp] theorem codeAt_161 (tour : Bool) : codeAt tour 161 = .nplus 19 31 19 := rfl
@[simp] theorem codeAt_162 (tour : Bool) : codeAt tour 162 = .nset 20 20 := rfl
@[simp] theorem codeAt_163 (tour : Bool) : codeAt tour 163 = .nplus 20 31 20 := rfl
@[simp] theorem codeAt_164 (tour : Bool) : codeAt tour 164 = .nset 21 21 := rfl
@[simp] theorem codeAt_165 (tour : Bool) : codeAt tour 165 = .nplus 21 31 21 := rfl
@[simp] theorem codeAt_166 (tour : Bool) : codeAt tour 166 = .nset 22 22 := rfl
@[simp] theorem codeAt_167 (tour : Bool) : codeAt tour 167 = .nplus 22 31 22 := rfl
@[simp] theorem codeAt_168 (tour : Bool) : codeAt tour 168 = .nset 23 23 := rfl
@[simp] theorem codeAt_169 (tour : Bool) : codeAt tour 169 = .nplus 23 31 23 := rfl
@[simp] theorem codeAt_170 (tour : Bool) : codeAt tour 170 = .nset 24 24 := rfl
@[simp] theorem codeAt_171 (tour : Bool) : codeAt tour 171 = .nplus 24 31 24 := rfl
@[simp] theorem codeAt_172 (tour : Bool) : codeAt tour 172 = .nset 25 25 := rfl
@[simp] theorem codeAt_173 (tour : Bool) : codeAt tour 173 = .nplus 25 31 25 := rfl
@[simp] theorem codeAt_174 (tour : Bool) : codeAt tour 174 = .nset 26 26 := rfl
@[simp] theorem codeAt_175 (tour : Bool) : codeAt tour 175 = .nplus 26 31 26 := rfl
@[simp] theorem codeAt_176 (tour : Bool) : codeAt tour 176 = .nset 27 27 := rfl
@[simp] theorem codeAt_177 (tour : Bool) : codeAt tour 177 = .nplus 27 31 27 := rfl
@[simp] theorem codeAt_178 (tour : Bool) : codeAt tour 178 = .nset 28 28 := rfl
@[simp] theorem codeAt_179 (tour : Bool) : codeAt tour 179 = .nplus 28 31 28 := rfl
@[simp] theorem codeAt_180 (tour : Bool) : codeAt tour 180 = .nset 29 29 := rfl
@[simp] theorem codeAt_181 (tour : Bool) : codeAt tour 181 = .nplus 29 31 29 := rfl
@[simp] theorem codeAt_182 (tour : Bool) : codeAt tour 182 = .nplus 31 29 30 := rfl
@[simp] theorem codeAt_183 (tour : Bool) : codeAt tour 183 = .nplus 31 31 30 := rfl
@[simp] theorem codeAt_184 (tour : Bool) : codeAt tour 184 = .nplus 30 29 30 := rfl
@[simp] theorem codeAt_185 (tour : Bool) : codeAt tour 185 = .nload 0 0 := rfl
@[simp] theorem codeAt_186 (tour : Bool) : codeAt tour 186 = .nload 1 1 := rfl
@[simp] theorem codeAt_187 (tour : Bool) : codeAt tour 187 = .nload 2 2 := rfl
@[simp] theorem codeAt_188 (tour : Bool) : codeAt tour 188 = .nload 3 3 := rfl
@[simp] theorem codeAt_189 (tour : Bool) : codeAt tour 189 = .nload 4 4 := rfl
@[simp] theorem codeAt_190 (tour : Bool) : codeAt tour 190 = .nload 5 5 := rfl
@[simp] theorem codeAt_191 (tour : Bool) : codeAt tour 191 = .nload 6 6 := rfl
@[simp] theorem codeAt_192 (tour : Bool) : codeAt tour 192 = .nload 7 7 := rfl
@[simp] theorem codeAt_193 (tour : Bool) : codeAt tour 193 = .nload 8 8 := rfl
@[simp] theorem codeAt_194 (tour : Bool) : codeAt tour 194 = .nload 9 9 := rfl
@[simp] theorem codeAt_195 (tour : Bool) : codeAt tour 195 = .nload 10 10 := rfl
@[simp] theorem codeAt_196 (tour : Bool) : codeAt tour 196 = .nload 11 11 := rfl
@[simp] theorem codeAt_197 (tour : Bool) : codeAt tour 197 = .nload 12 12 := rfl
@[simp] theorem codeAt_198 (tour : Bool) : codeAt tour 198 = .nload 13 13 := rfl
@[simp] theorem codeAt_199 (tour : Bool) : codeAt tour 199 = .nload 14 14 := rfl
@[simp] theorem codeAt_200 (tour : Bool) : codeAt tour 200 = .nload 15 15 := rfl
@[simp] theorem codeAt_201 (tour : Bool) : codeAt tour 201 = .nload 16 16 := rfl
@[simp] theorem codeAt_202 (tour : Bool) : codeAt tour 202 = .nload 17 17 := rfl
@[simp] theorem codeAt_203 (tour : Bool) : codeAt tour 203 = .nload 18 18 := rfl
@[simp] theorem codeAt_204 (tour : Bool) : codeAt tour 204 = .nload 19 19 := rfl
@[simp] theorem codeAt_205 (tour : Bool) : codeAt tour 205 = .nload 20 20 := rfl
@[simp] theorem codeAt_206 (tour : Bool) : codeAt tour 206 = .nload 21 21 := rfl
@[simp] theorem codeAt_207 (tour : Bool) : codeAt tour 207 = .nload 22 22 := rfl
@[simp] theorem codeAt_208 (tour : Bool) : codeAt tour 208 = .nload 23 23 := rfl
@[simp] theorem codeAt_209 (tour : Bool) : codeAt tour 209 = .nload 24 24 := rfl
@[simp] theorem codeAt_210 (tour : Bool) : codeAt tour 210 = .nload 25 25 := rfl
@[simp] theorem codeAt_211 (tour : Bool) : codeAt tour 211 = .nload 26 26 := rfl
@[simp] theorem codeAt_212 (tour : Bool) : codeAt tour 212 = .nload 27 27 := rfl
@[simp] theorem codeAt_213 (tour : Bool) : codeAt tour 213 = .nload 28 28 := rfl
@[simp] theorem codeAt_214 (tour : Bool) : codeAt tour 214 = .nload 29 29 := rfl
@[simp] theorem codeAt_215 (tour : Bool) : codeAt tour 215 = .nload 30 30 := rfl
@[simp] theorem codeAt_216 (tour : Bool) : codeAt tour 216 = .nload 31 31 := rfl

end OMA.TspRecovery
