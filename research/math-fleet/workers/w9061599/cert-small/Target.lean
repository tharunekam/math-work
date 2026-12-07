import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1

private theorem boolFalse {x : Bool} (h : ¬ x = true) : x = false := by
  cases x <;> simp_all

private theorem packet0A {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    (¬ b = true) → c = true → (¬ d = true) → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet0B {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    b = true → (¬ c = true) → d = true → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet1A {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    (¬ a = true) → c = true → (¬ d = true) → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet1B {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    a = true → (¬ c = true) → d = true → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet2A {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    (¬ a = true) → b = true → (¬ d = true) → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet2B {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    a = true → (¬ b = true) → d = true → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet3A {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    (¬ a = true) → b = true → (¬ c = true) → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem packet3B {a b c d : Bool}
    (h : (a = b ∧ b = c) ∨ (a = b ∧ c = d) ∨ (b = c ∧ c = d)) :
    a = true → (¬ b = true) → c = true → False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem fromNegation {P : Prop} (h : (¬ P) → False) : P := Classical.byContradiction h

private theorem up1x0 {P0 : Prop} (f : (¬ P0) → False) : P0 := fromNegation (fun z => f z)

private theorem un3x0 {P0 P1 P2 : Prop} (f : P0 → P1 → P2 → False) (h1 : P1) (h2 : P2) : ¬ P0 := fun z => f z h1 h2

private theorem un1x0 {P0 : Prop} (f : P0 → False) : ¬ P0 := fun z => f z

private theorem un3x2 {P0 P1 P2 : Prop} (f : P0 → P1 → P2 → False) (h0 : P0) (h1 : P1) : ¬ P2 := fun z => f h0 h1 z

private theorem up3x1 {P0 P1 P2 : Prop} (f : P0 → (¬ P1) → P2 → False) (h0 : P0) (h2 : P2) : P1 := fromNegation (fun z => f h0 z h2)

private theorem un3x1 {P0 P1 P2 : Prop} (f : P0 → P1 → P2 → False) (h0 : P0) (h2 : P2) : ¬ P1 := fun z => f h0 z h2

private theorem up4x2 {P0 P1 P2 P3 : Prop} (f : P0 → P1 → (¬ P2) → P3 → False) (h0 : P0) (h1 : P1) (h3 : P3) : P2 := fromNegation (fun z => f h0 h1 z h3)

private theorem up3x0 {P0 P1 P2 : Prop} (f : (¬ P0) → P1 → P2 → False) (h1 : P1) (h2 : P2) : P0 := fromNegation (fun z => f z h1 h2)

private theorem up4x3 {P0 P1 P2 P3 : Prop} (f : P0 → P1 → P2 → (¬ P3) → False) (h0 : P0) (h1 : P1) (h2 : P2) : P3 := fromNegation (fun z => f h0 h1 h2 z)

private theorem un4x1 {P0 P1 P2 P3 : Prop} (f : P0 → P1 → P2 → P3 → False) (h0 : P0) (h2 : P2) (h3 : P3) : ¬ P1 := fun z => f h0 z h2 h3

private theorem up4x0 {P0 P1 P2 P3 : Prop} (f : (¬ P0) → P1 → P2 → P3 → False) (h1 : P1) (h2 : P2) (h3 : P3) : P0 := fromNegation (fun z => f z h1 h2 h3)

private theorem up4x1 {P0 P1 P2 P3 : Prop} (f : P0 → (¬ P1) → P2 → P3 → False) (h0 : P0) (h2 : P2) (h3 : P3) : P1 := fromNegation (fun z => f h0 z h2 h3)

private theorem un4x0 {P0 P1 P2 P3 : Prop} (f : P0 → P1 → P2 → P3 → False) (h1 : P1) (h2 : P2) (h3 : P3) : ¬ P0 := fun z => f z h1 h2 h3

private theorem up3x2 {P0 P1 P2 : Prop} (f : P0 → P1 → (¬ P2) → False) (h0 : P0) (h1 : P1) : P2 := fromNegation (fun z => f h0 h1 z)

private theorem up2x0 {P0 P1 : Prop} (f : (¬ P0) → P1 → False) (h1 : P1) : P0 := fromNegation (fun z => f z h1)

private theorem un2x1 {P0 P1 : Prop} (f : P0 → P1 → False) (h0 : P0) : ¬ P1 := fun z => f h0 z

private theorem un2x0 {P0 P1 : Prop} (f : P0 → P1 → False) (h1 : P1) : ¬ P0 := fun z => f z h1

private theorem un4x3 {P0 P1 P2 P3 : Prop} (f : P0 → P1 → P2 → P3 → False) (h0 : P0) (h1 : P1) (h2 : P2) : ¬ P3 := fun z => f h0 h1 h2 z

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h hp f0 f1 f2 f3 _unused0 f4 f5 _unused1 f6 f7 f8 f9
  apply Classical.byContradiction
  intro hn
  have lt0 : (4 : Fin 16) < 7 := by decide
  have lt1 : (7 : Fin 16) < 10 := by decide
  have lt2 : (10 : Fin 16) < 12 := by decide
  have lt3 : (4 : Fin 16) < 5 := by decide
  have lt4 : (5 : Fin 16) < 11 := by decide
  have lt5 : (11 : Fin 16) < 12 := by decide
  have lt6 : (1 : Fin 16) < 6 := by decide
  have lt7 : (6 : Fin 16) < 12 := by decide
  have lt8 : (12 : Fin 16) < 13 := by decide
  have lt9 : (13 : Fin 16) < 14 := by decide
  have lt10 : (14 : Fin 16) < 15 := by decide
  have lt11 : (3 : Fin 16) < 4 := by decide
  have lt12 : (4 : Fin 16) < 12 := by decide
  have lt13 : (0 : Fin 16) < 10 := by decide
  have lt14 : (2 : Fin 16) < 3 := by decide
  have lt15 : (3 : Fin 16) < 8 := by decide
  have lt16 : (8 : Fin 16) < 11 := by decide
  have lt17 : (3 : Fin 16) < 5 := by decide
  have lt18 : (5 : Fin 16) < 7 := by decide
  have lt19 : (7 : Fin 16) < 8 := by decide
  have lt20 : (3 : Fin 16) < 12 := by decide
  have lt21 : (3 : Fin 16) < 6 := by decide
  have lt22 : (6 : Fin 16) < 9 := by decide
  have lt23 : (9 : Fin 16) < 10 := by decide
  have lt24 : (10 : Fin 16) < 13 := by decide
  have lt25 : (6 : Fin 16) < 10 := by decide
  have lt26 : (10 : Fin 16) < 15 := by decide
  have lt27 : (7 : Fin 16) < 9 := by decide
  have lt28 : (9 : Fin 16) < 12 := by decide
  have lt29 : (12 : Fin 16) < 15 := by decide
  have lt30 : (7 : Fin 16) < 13 := by decide
  have lt31 : (0 : Fin 16) < 3 := by decide
  have lt32 : (0 : Fin 16) < 1 := by decide
  have lt33 : (1 : Fin 16) < 4 := by decide
  have lt34 : (4 : Fin 16) < 9 := by decide
  have lt35 : (4 : Fin 16) < 15 := by decide
  have lt36 : (4 : Fin 16) < 8 := by decide
  have lt37 : (8 : Fin 16) < 10 := by decide
  have lt38 : (11 : Fin 16) < 13 := by decide
  have lt39 : (3 : Fin 16) < 10 := by decide
  have lt40 : (4 : Fin 16) < 6 := by decide
  have lt41 : (1 : Fin 16) < 3 := by decide
  have lt42 : (1 : Fin 16) < 2 := by decide
  have lt43 : (2 : Fin 16) < 7 := by decide
  have lt44 : (6 : Fin 16) < 7 := by decide
  have lt45 : (2 : Fin 16) < 4 := by decide
  have lt46 : (1 : Fin 16) < 5 := by decide
  have lt47 : (3 : Fin 16) < 9 := by decide
  have lt48 : (2 : Fin 16) < 5 := by decide
  have lt49 : (5 : Fin 16) < 8 := by decide
  have lt50 : (6 : Fin 16) < 8 := by decide
  have lt51 : (5 : Fin 16) < 6 := by decide
  have lt52 : (5 : Fin 16) < 10 := by decide
  have lt53 : (8 : Fin 16) < 12 := by decide
  have lt54 : (9 : Fin 16) < 11 := by decide
  have lt55 : (5 : Fin 16) < 9 := by decide
  have lt56 : (3 : Fin 16) < 7 := by decide
  have lt57 : (8 : Fin 16) < 13 := by decide
  have lt58 : (4 : Fin 16) < 11 := by decide
  have lt59 : (2 : Fin 16) < 8 := by decide
  have lt60 : (10 : Fin 16) < 11 := by decide
  have lt61 : (9 : Fin 16) < 15 := by decide
  have lt62 : (2 : Fin 16) < 6 := by decide
  have lt63 : (11 : Fin 16) < 15 := by decide
  have lt64 : (1 : Fin 16) < 9 := by decide
  have lt65 : (7 : Fin 16) < 12 := by decide
  have lt66 : (6 : Fin 16) < 15 := by decide
  have lt67 : (2 : Fin 16) < 9 := by decide
  have lt68 : (6 : Fin 16) < 11 := by decide
  have lt69 : (1 : Fin 16) < 12 := by decide
  have lt70 : (0 : Fin 16) < 2 := by decide
  have lt71 : (0 : Fin 16) < 4 := by decide
  have lt72 : (7 : Fin 16) < 11 := by decide
  have lt73 : (9 : Fin 16) < 14 := by decide
  have lt74 : (6 : Fin 16) < 14 := by decide
  have lt75 : (4 : Fin 16) < 10 := by decide
  have lt76 : (1 : Fin 16) < 10 := by decide
  have lt77 : (9 : Fin 16) < 13 := by decide
  have lt78 : (12 : Fin 16) < 14 := by decide
  have lt79 : (8 : Fin 16) < 9 := by decide
  have lt80 : (0 : Fin 16) < 6 := by decide
  have lt81 : (0 : Fin 16) < 9 := by decide
  have lt82 : (5 : Fin 16) < 13 := by decide
  have lt83 : (5 : Fin 16) < 12 := by decide
  have lt84 : (3 : Fin 16) < 11 := by decide
  have lt85 : (13 : Fin 16) < 15 := by decide
  let v0 := h 0 1 2 = true
  let v1 := h 0 1 3 = true
  let v2 := h 0 1 4 = true
  let v3 := h 0 1 5 = true
  let v4 := h 0 1 6 = true
  let v5 := h 0 1 12 = true
  let v6 := h 0 2 3 = true
  let v7 := h 0 2 4 = true
  let v8 := h 0 2 6 = true
  let v9 := h 0 3 4 = true
  let v10 := h 0 3 5 = true
  let v11 := h 0 3 6 = true
  let v12 := h 0 3 12 = true
  let v13 := h 0 4 6 = true
  let v14 := h 0 4 9 = true
  let v15 := h 0 4 12 = true
  let v16 := h 0 6 7 = true
  let v17 := h 0 6 9 = true
  let v18 := h 0 6 10 = true
  let v19 := h 0 6 12 = true
  let v20 := h 0 9 12 = true
  let v21 := h 0 10 12 = true
  let v22 := h 1 2 3 = true
  let v23 := h 1 2 4 = true
  let v24 := h 1 2 5 = true
  let v25 := h 1 2 6 = true
  let v26 := h 1 2 7 = true
  let v27 := h 1 2 8 = true
  let v28 := h 1 2 9 = true
  let v29 := h 1 3 4 = true
  let v30 := h 1 3 5 = true
  let v31 := h 1 3 6 = true
  let v32 := h 1 3 7 = true
  let v33 := h 1 3 9 = true
  let v34 := h 1 3 12 = true
  let v35 := h 1 4 5 = true
  let v36 := h 1 4 6 = true
  let v37 := h 1 4 7 = true
  let v38 := h 1 4 9 = true
  let v39 := h 1 4 12 = true
  let v40 := h 1 5 7 = true
  let v41 := h 1 5 10 = true
  let v42 := h 1 6 7 = true
  let v43 := h 1 6 9 = true
  let v44 := h 1 6 10 = true
  let v45 := h 1 6 11 = true
  let v46 := h 1 6 12 = true
  let v47 := h 1 9 10 = true
  let v48 := h 1 9 11 = true
  let v49 := h 1 9 12 = true
  let v50 := h 1 10 12 = true
  let v51 := h 1 12 13 = true
  let v52 := h 2 3 4 = true
  let v53 := h 2 3 5 = true
  let v54 := h 2 3 6 = true
  let v55 := h 2 3 7 = true
  let v56 := h 2 3 8 = true
  let v57 := h 2 3 9 = true
  let v58 := h 2 3 10 = true
  let v59 := h 2 3 11 = true
  let v60 := h 2 3 12 = true
  let v61 := h 2 4 5 = true
  let v62 := h 2 4 6 = true
  let v63 := h 2 4 7 = true
  let v64 := h 2 4 8 = true
  let v65 := h 2 4 9 = true
  let v66 := h 2 4 11 = true
  let v67 := h 2 4 12 = true
  let v68 := h 2 5 6 = true
  let v69 := h 2 5 7 = true
  let v70 := h 2 5 8 = true
  let v71 := h 2 5 9 = true
  let v72 := h 2 5 10 = true
  let v73 := h 2 5 11 = true
  let v74 := h 2 6 7 = true
  let v75 := h 2 6 9 = true
  let v76 := h 2 6 10 = true
  let v77 := h 2 6 11 = true
  let v78 := h 2 6 12 = true
  let v79 := h 2 7 8 = true
  let v80 := h 2 7 9 = true
  let v81 := h 2 7 10 = true
  let v82 := h 2 8 10 = true
  let v83 := h 2 8 11 = true
  let v84 := h 2 9 10 = true
  let v85 := h 2 9 12 = true
  let v86 := h 3 4 5 = true
  let v87 := h 3 4 6 = true
  let v88 := h 3 4 7 = true
  let v89 := h 3 4 8 = true
  let v90 := h 3 4 9 = true
  let v91 := h 3 4 10 = true
  let v92 := h 3 4 11 = true
  let v93 := h 3 4 12 = true
  let v94 := h 3 4 15 = true
  let v95 := h 3 5 6 = true
  let v96 := h 3 5 7 = true
  let v97 := h 3 5 8 = true
  let v98 := h 3 5 9 = true
  let v99 := h 3 5 10 = true
  let v100 := h 3 5 11 = true
  let v101 := h 3 5 12 = true
  let v102 := h 3 6 7 = true
  let v103 := h 3 6 9 = true
  let v104 := h 3 6 10 = true
  let v105 := h 3 6 11 = true
  let v106 := h 3 6 12 = true
  let v107 := h 3 6 14 = true
  let v108 := h 3 6 15 = true
  let v109 := h 3 7 8 = true
  let v110 := h 3 7 9 = true
  let v111 := h 3 7 10 = true
  let v112 := h 3 7 11 = true
  let v113 := h 3 8 10 = true
  let v114 := h 3 8 11 = true
  let v115 := h 3 8 12 = true
  let v116 := h 3 9 10 = true
  let v117 := h 3 9 11 = true
  let v118 := h 3 9 12 = true
  let v119 := h 3 9 13 = true
  let v120 := h 3 9 15 = true
  let v121 := h 3 10 12 = true
  let v122 := h 3 10 13 = true
  let v123 := h 3 10 15 = true
  let v124 := h 3 12 13 = true
  let v125 := h 3 12 15 = true
  let v126 := h 4 5 6 = true
  let v127 := h 4 5 7 = true
  let v128 := h 4 5 8 = true
  let v129 := h 4 5 9 = true
  let v130 := h 4 5 10 = true
  let v131 := h 4 5 11 = true
  let v132 := h 4 5 12 = true
  let v133 := h 4 5 13 = true
  let v134 := h 4 6 7 = true
  let v135 := h 4 6 9 = true
  let v136 := h 4 6 10 = true
  let v137 := h 4 6 11 = true
  let v138 := h 4 6 12 = true
  let v139 := h 4 6 14 = true
  let v140 := h 4 6 15 = true
  let v141 := h 4 7 8 = true
  let v142 := h 4 7 9 = true
  let v143 := h 4 7 10 = true
  let v144 := h 4 7 11 = true
  let v145 := h 4 7 12 = true
  let v146 := h 4 7 13 = true
  let v147 := h 4 8 9 = true
  let v148 := h 4 8 10 = true
  let v149 := h 4 8 11 = true
  let v150 := h 4 8 12 = true
  let v151 := h 4 8 13 = true
  let v152 := h 4 9 10 = true
  let v153 := h 4 9 11 = true
  let v154 := h 4 9 12 = true
  let v155 := h 4 9 13 = true
  let v156 := h 4 9 15 = true
  let v157 := h 4 10 11 = true
  let v158 := h 4 10 12 = true
  let v159 := h 4 10 13 = true
  let v160 := h 4 10 15 = true
  let v161 := h 4 11 12 = true
  let v162 := h 4 11 13 = true
  let v163 := h 4 12 13 = true
  let v164 := h 4 12 15 = true
  let v165 := h 5 6 9 = true
  let v166 := h 5 6 10 = true
  let v167 := h 5 6 11 = true
  let v168 := h 5 6 12 = true
  let v169 := h 5 6 14 = true
  let v170 := h 5 6 15 = true
  let v171 := h 5 7 8 = true
  let v172 := h 5 7 9 = true
  let v173 := h 5 7 10 = true
  let v174 := h 5 7 12 = true
  let v175 := h 5 7 13 = true
  let v176 := h 5 8 9 = true
  let v177 := h 5 8 10 = true
  let v178 := h 5 8 11 = true
  let v179 := h 5 8 12 = true
  let v180 := h 5 8 13 = true
  let v181 := h 5 9 10 = true
  let v182 := h 5 9 11 = true
  let v183 := h 5 9 12 = true
  let v184 := h 5 10 11 = true
  let v185 := h 5 10 12 = true
  let v186 := h 5 10 13 = true
  let v187 := h 5 11 12 = true
  let v188 := h 5 11 13 = true
  let v189 := h 5 12 13 = true
  let v190 := h 5 13 14 = true
  let v191 := h 6 7 8 = true
  let v192 := h 6 7 10 = true
  let v193 := h 6 7 11 = true
  let v194 := h 6 7 12 = true
  let v195 := h 6 7 13 = true
  let v196 := h 6 8 11 = true
  let v197 := h 6 8 12 = true
  let v198 := h 6 9 10 = true
  let v199 := h 6 9 11 = true
  let v200 := h 6 9 12 = true
  let v201 := h 6 9 13 = true
  let v202 := h 6 9 15 = true
  let v203 := h 6 10 11 = true
  let v204 := h 6 10 12 = true
  let v205 := h 6 10 13 = true
  let v206 := h 6 10 15 = true
  let v207 := h 6 11 12 = true
  let v208 := h 6 11 13 = true
  let v209 := h 6 12 13 = true
  let v210 := h 6 12 15 = true
  let v211 := h 6 14 15 = true
  let v212 := h 7 8 9 = true
  let v213 := h 7 8 10 = true
  let v214 := h 7 8 11 = true
  let v215 := h 7 8 12 = true
  let v216 := h 7 8 13 = true
  let v217 := h 7 9 10 = true
  let v218 := h 7 9 11 = true
  let v219 := h 7 9 12 = true
  let v220 := h 7 9 14 = true
  let v221 := h 7 10 11 = true
  let v222 := h 7 10 12 = true
  let v223 := h 7 10 13 = true
  let v224 := h 7 11 12 = true
  let v225 := h 7 11 13 = true
  let v226 := h 7 12 13 = true
  let v227 := h 7 13 14 = true
  let v228 := h 8 9 10 = true
  let v229 := h 8 10 11 = true
  let v230 := h 8 10 12 = true
  let v231 := h 8 10 13 = true
  let v232 := h 8 11 12 = true
  let v233 := h 8 11 13 = true
  let v234 := h 8 11 15 = true
  let v235 := h 8 12 13 = true
  let v236 := h 8 13 14 = true
  let v237 := h 9 10 11 = true
  let v238 := h 9 10 12 = true
  let v239 := h 9 10 13 = true
  let v240 := h 9 10 15 = true
  let v241 := h 9 11 12 = true
  let v242 := h 9 11 13 = true
  let v243 := h 9 11 15 = true
  let v244 := h 9 12 13 = true
  let v245 := h 9 12 14 = true
  let v246 := h 9 12 15 = true
  let v247 := h 9 13 14 = true
  let v248 := h 9 14 15 = true
  let v249 := h 10 11 12 = true
  let v250 := h 10 11 13 = true
  let v251 := h 10 11 15 = true
  let v252 := h 10 12 13 = true
  let v253 := h 10 12 14 = true
  let v254 := h 10 12 15 = true
  let v255 := h 10 13 14 = true
  let v256 := h 11 12 13 = true
  let v257 := h 11 13 14 = true
  let v258 := h 12 13 14 = true
  let v259 := h 12 13 15 = true
  let v260 := h 12 14 15 = true
  let v261 := h 13 14 15 = true
  have c0 : v143 → v222 → (¬ v131) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 10, 5, 11, lt0, lt1, lt2, lt3, lt4, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c1 : (¬ v46) → (¬ v209) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 12, 13, 14, 15, lt6, lt7, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c2 : (¬ v93) → (¬ v163) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 12, 13, 14, 15, lt11, lt12, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c3 : (¬ v21) → (¬ v252) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨0, 10, 12, 13, 14, 15, lt13, lt2, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c4 : v59 → (¬ v83) → v114 → False := packet0B (hp 2 3 8 11 lt14 lt15 lt16)
  have c5 : v96 → (¬ v97) → v171 → False := packet2B (hp 3 5 7 8 lt17 lt18 lt19)
  have c6 : v124 → (¬ v103) → (¬ v198) → (¬ v239) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 6, 9, 10, lt20, lt8, lt21, lt22, lt23, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c7 : v206 → (¬ v209) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 10, 12, 13, 14, lt25, lt26, lt7, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c8 : v219 → v246 → (¬ v227) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 9, 12, 13, 14, lt27, lt28, lt29, lt30, lt9, lt10, a, b, boolFalse c, boolFalse d⟩)))
  have c9 : v93 → (¬ v96) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 4, 5, 7, 10, lt11, lt12, lt17, lt18, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c10 : v12 → (¬ v2) → (¬ v38) → (¬ v154) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 4, 9, lt31, lt20, lt32, lt33, lt34, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c11 : v94 → (¬ v103) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 4, 6, 9, 10, lt11, lt35, lt21, lt22, lt23, lt26, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c12 : v148 → v231 → (¬ v131) → (¬ v188) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 8, 10, 5, 11, lt36, lt37, lt24, lt3, lt4, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c13 : v173 → (¬ v177) → v213 → False := packet0B (hp 5 7 8 10 lt18 lt19 lt37)
  have c14 : v121 → (¬ v87) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 10, 4, 6, 9, lt39, lt2, lt11, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c15 : (¬ v154) → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨4, 9, 12, 13, 14, 15, lt34, lt28, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c16 : v31 → v104 → (¬ v26) → (¬ v81) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 3, 6, 2, 7, lt41, lt21, lt25, lt42, lt43, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c17 : (¬ v22) → (¬ v52) → (¬ v90) → (¬ v154) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 9, 12, lt42, lt14, lt11, lt34, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c18 : v54 → v102 → (¬ v61) → (¬ v127) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 7, 3, 6, 4, 5, lt14, lt21, lt44, lt45, lt3, lt18, a, b, boolFalse c, boolFalse d⟩)))
  have c19 : (¬ v4) → v5 → (¬ v46) → False := packet2A (hp 0 1 6 12 lt32 lt6 lt7)
  have c20 : v40 → v171 → (¬ v23) → (¬ v64) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 5, 7, 2, 4, lt46, lt18, lt19, lt42, lt45, lt36, a, b, boolFalse c, boolFalse d⟩)))
  have c21 : v33 → (¬ v24) → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 3, 2, 5, 7, lt41, lt47, lt42, lt48, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c22 : v9 → v88 → (¬ v0) → (¬ v26) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 3, 4, 1, 2, lt31, lt11, lt0, lt32, lt42, lt43, a, b, boolFalse c, boolFalse d⟩)))
  have c23 : v52 → v88 → v141 → False := fun a b c => hn (.inl ⟨2, 3, 4, 7, 8, lt14, lt11, lt0, lt19, a, b, c⟩)
  have c24 : v173 → v222 → (¬ v178) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 7, 10, 8, 11, lt18, lt1, lt2, lt49, lt16, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c25 : (¬ v196) → v197 → (¬ v207) → False := packet3A (hp 6 8 11 12 lt50 lt16 lt5)
  have c26 : v54 → v104 → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 6, 4, 7, lt14, lt21, lt25, lt45, lt0, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c27 : v11 → (¬ v2) → (¬ v35) → (¬ v126) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 3, 1, 4, 5, lt31, lt21, lt32, lt33, lt3, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c28 : v99 → v185 → (¬ v89) → (¬ v150) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 5, 10, 4, 8, lt17, lt52, lt2, lt11, lt36, lt53, a, b, boolFalse c, boolFalse d⟩)))
  have c29 : v87 → v135 → v199 → False := fun a b c => hn (.inl ⟨3, 4, 6, 9, 11, lt11, lt40, lt22, lt54, a, b, c⟩)
  have c30 : v71 → v181 → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 5, 9, 4, 7, lt48, lt55, lt23, lt45, lt0, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c31 : v44 → (¬ v26) → (¬ v80) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 6, 2, 7, 9, lt6, lt25, lt42, lt43, lt27, lt23, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c32 : v55 → (¬ v56) → v79 → False := packet3B (hp 2 3 7 8 lt14 lt56 lt19)
  have c33 : v171 → v216 → v236 → False := fun a b c => hn (.inl ⟨5, 7, 8, 13, 14, lt18, lt19, lt57, lt9, a, b, c⟩)
  have c34 : v69 → v175 → (¬ v66) → (¬ v162) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 5, 7, 4, 11, lt48, lt18, lt30, lt45, lt58, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c35 : v38 → v152 → (¬ v26) → (¬ v81) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 4, 9, 2, 7, lt33, lt34, lt23, lt42, lt43, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c36 : v246 → (¬ v239) → (¬ v255) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨9, 15, 12, 10, 13, 14, lt28, lt29, lt23, lt24, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c37 : v9 → v89 → (¬ v0) → (¬ v27) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 8, 3, 4, 1, 2, lt31, lt11, lt36, lt32, lt42, lt59, a, b, boolFalse c, boolFalse d⟩)))
  have c38 : (¬ v31) → (¬ v103) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 6, 9, 10, 15, lt41, lt21, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c39 : v9 → v86 → (¬ v0) → (¬ v24) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 5, 3, 4, 1, 2, lt31, lt11, lt3, lt32, lt42, lt48, a, b, boolFalse c, boolFalse d⟩)))
  have c40 : v118 → (¬ v104) → (¬ v203) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 9, 6, 10, 11, lt47, lt28, lt21, lt25, lt60, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c41 : (¬ v43) → v49 → (¬ v200) → False := packet1A (hp 1 6 9 12 lt6 lt22 lt28)
  have c42 : v21 → (¬ v4) → (¬ v43) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 1, 6, 9, lt13, lt2, lt32, lt6, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c43 : v106 → v209 → (¬ v97) → (¬ v180) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 5, 8, lt21, lt7, lt8, lt17, lt49, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c44 : v106 → v209 → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 5, 7, lt21, lt7, lt8, lt17, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c45 : v106 → v209 → (¬ v109) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 7, 8, lt21, lt7, lt8, lt56, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c46 : v218 → (¬ v221) → v237 → False := packet0B (hp 7 9 10 11 lt27 lt23 lt60)
  have c47 : v106 → v209 → (¬ v88) → (¬ v146) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 4, 7, lt21, lt7, lt8, lt11, lt0, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c48 : v81 → v221 → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 7, 10, 4, 8, lt43, lt1, lt60, lt45, lt36, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c49 : v206 → (¬ v195) → (¬ v227) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 10, 7, 13, 14, lt25, lt26, lt44, lt30, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c50 : v161 → (¬ v162) → v256 → False := packet2B (hp 4 11 12 13 lt58 lt5 lt8)
  have c51 : v34 → (¬ v23) → (¬ v62) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 3, 2, 4, 6, lt41, lt20, lt42, lt45, lt40, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c52 : v173 → v222 → v252 → False := fun a b c => hn (.inl ⟨5, 7, 10, 12, 13, lt18, lt1, lt2, lt8, a, b, c⟩)
  have c53 : v57 → v116 → v237 → False := fun a b c => hn (.inl ⟨2, 3, 9, 10, 11, lt14, lt47, lt23, lt60, a, b, c⟩)
  have c54 : (¬ v103) → (¬ v200) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨3, 6, 9, 12, 13, 14, lt21, lt22, lt28, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c55 : v0 → v23 → v64 → False := fun a b c => hn (.inl ⟨0, 1, 2, 4, 8, lt32, lt42, lt45, lt36, a, b, c⟩)
  have c56 : v37 → v141 → (¬ v24) → (¬ v70) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 4, 7, 2, 5, lt33, lt0, lt19, lt42, lt48, lt49, a, b, boolFalse c, boolFalse d⟩)))
  have c57 : v250 → v257 → v261 → False := fun a b c => hn (.inl ⟨10, 11, 13, 14, 15, lt60, lt38, lt9, lt10, a, b, c⟩)
  have c58 : v202 → (¬ v195) → (¬ v227) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 9, 7, 13, 14, lt22, lt61, lt44, lt30, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c59 : v135 → v200 → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 6, 9, 7, 10, lt40, lt22, lt28, lt0, lt1, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c60 : (¬ v25) → (¬ v78) → (¬ v209) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 12, 13, 14, lt42, lt62, lt7, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c61 : v27 → v83 → v234 → False := fun a b c => hn (.inl ⟨1, 2, 8, 11, 15, lt42, lt59, lt16, lt63, a, b, c⟩)
  have c62 : v166 → v205 → v255 → False := fun a b c => hn (.inl ⟨5, 6, 10, 13, 14, lt51, lt25, lt24, lt9, a, b, c⟩)
  have c63 : v47 → (¬ v35) → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 4, 5, 7, lt64, lt23, lt33, lt3, lt18, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c64 : v1 → v31 → v102 → False := fun a b c => hn (.inl ⟨0, 1, 3, 6, 7, lt32, lt41, lt21, lt44, a, b, c⟩)
  have c65 : (¬ v9) → (¬ v87) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 4, 6, 9, 12, lt31, lt11, lt40, lt22, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c66 : v95 → v165 → v199 → False := fun a b c => hn (.inl ⟨3, 5, 6, 9, 11, lt17, lt51, lt22, lt54, a, b, c⟩)
  have c67 : v93 → v163 → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 12, 5, 7, lt11, lt12, lt8, lt17, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c68 : v43 → (¬ v23) → (¬ v63) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 4, 7, lt6, lt22, lt42, lt45, lt0, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c69 : v49 → (¬ v30) → (¬ v96) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 5, 7, lt64, lt28, lt41, lt17, lt18, lt65, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c70 : v70 → v179 → v235 → False := fun a b c => hn (.inl ⟨2, 5, 8, 12, 13, lt48, lt49, lt53, lt8, a, b, c⟩)
  have c71 : v43 → v198 → (¬ v27) → (¬ v82) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 2, 8, lt6, lt22, lt23, lt42, lt59, lt37, a, b, boolFalse c, boolFalse d⟩)))
  have c72 : v117 → (¬ v86) → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 11, 9, 4, 5, 8, lt47, lt54, lt11, lt3, lt49, lt16, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c73 : (¬ v29) → v32 → (¬ v88) → False := packet2A (hp 1 3 4 7 lt41 lt11 lt0)
  have c74 : v27 → v82 → v229 → False := fun a b c => hn (.inl ⟨1, 2, 8, 10, 11, lt42, lt59, lt37, lt60, a, b, c⟩)
  have c75 : (¬ v106) → (¬ v209) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨3, 6, 12, 13, 14, 15, lt21, lt7, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c76 : (¬ v25) → (¬ v75) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 9, 10, 15, lt42, lt62, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c77 : v168 → v209 → (¬ v181) → (¬ v239) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 13, 6, 12, 9, 10, lt51, lt7, lt8, lt55, lt23, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c78 : v60 → v124 → (¬ v81) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 12, 7, 10, lt14, lt20, lt8, lt43, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c79 : v170 → (¬ v181) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 15, 6, 9, 10, 12, lt51, lt66, lt55, lt23, lt2, lt29, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c80 : v204 → (¬ v191) → (¬ v214) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 12, 10, 7, 8, 11, lt25, lt2, lt44, lt19, lt16, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c81 : v204 → v252 → (¬ v191) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨6, 13, 10, 12, 7, 8, lt25, lt2, lt8, lt44, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c82 : v43 → (¬ v35) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 4, 5, 7, lt6, lt22, lt33, lt3, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c83 : v49 → (¬ v37) → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 4, 7, 10, lt64, lt28, lt33, lt0, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c84 : (¬ v191) → v196 → (¬ v214) → False := packet1A (hp 6 7 8 11 lt44 lt19 lt16)
  have c85 : v49 → (¬ v42) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 6, 7, 8, lt64, lt28, lt6, lt44, lt19, lt53, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c86 : v129 → v181 → v237 → False := fun a b c => hn (.inl ⟨4, 5, 9, 10, 11, lt3, lt55, lt23, lt60, a, b, c⟩)
  have c87 : v88 → v142 → v219 → False := fun a b c => hn (.inl ⟨3, 4, 7, 9, 12, lt11, lt0, lt27, lt28, a, b, c⟩)
  have c88 : (¬ v54) → v78 → (¬ v106) → False := packet1A (hp 2 3 6 12 lt14 lt21 lt7)
  have c89 : v52 → v89 → v149 → False := fun a b c => hn (.inl ⟨2, 3, 4, 8, 11, lt14, lt11, lt36, lt16, a, b, c⟩)
  have c90 : (¬ v88) → v110 → (¬ v142) → False := packet1A (hp 3 4 7 9 lt11 lt0 lt27)
  have c91 : v28 → v84 → (¬ v37) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 2, 9, 4, 7, lt42, lt67, lt23, lt33, lt0, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c92 : v61 → v128 → v177 → False := fun a b c => hn (.inl ⟨2, 4, 5, 8, 10, lt45, lt3, lt49, lt37, a, b, c⟩)
  have c93 : (¬ v105) → v106 → (¬ v207) → False := packet2A (hp 3 6 11 12 lt21 lt68 lt5)
  have c94 : v64 → v151 → v236 → False := fun a b c => hn (.inl ⟨2, 4, 8, 13, 14, lt45, lt36, lt57, lt9, a, b, c⟩)
  have c95 : v53 → v99 → v184 → False := fun a b c => hn (.inl ⟨2, 3, 5, 10, 11, lt14, lt17, lt52, lt60, a, b, c⟩)
  have c96 : v104 → v205 → (¬ v88) → (¬ v146) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 10, 4, 7, lt21, lt25, lt24, lt11, lt0, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c97 : v56 → v113 → v229 → False := fun a b c => hn (.inl ⟨2, 3, 8, 10, 11, lt14, lt15, lt37, lt60, a, b, c⟩)
  have c98 : (¬ v36) → (¬ v135) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 6, 9, 12, 15, lt33, lt40, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c99 : v143 → (¬ v148) → v213 → False := packet0B (hp 4 7 8 10 lt0 lt19 lt37)
  have c100 : v35 → v127 → v171 → False := fun a b c => hn (.inl ⟨1, 4, 5, 7, 8, lt33, lt3, lt18, lt19, a, b, c⟩)
  have c101 : (¬ v2) → (¬ v36) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 4, 6, 9, 12, lt32, lt33, lt40, lt22, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c102 : v143 → v223 → v255 → False := fun a b c => hn (.inl ⟨4, 7, 10, 13, 14, lt0, lt1, lt24, lt9, a, b, c⟩)
  have c103 : (¬ v153) → v154 → (¬ v241) → False := packet2A (hp 4 9 11 12 lt34 lt54 lt5)
  have c104 : (¬ v136) → v160 → (¬ v206) → False := packet1A (hp 4 6 10 15 lt40 lt25 lt26)
  have c105 : (¬ v90) → v103 → (¬ v135) → False := packet0A (hp 3 4 6 9 lt11 lt40 lt22)
  have c106 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v138) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 12, lt42, lt14, lt11, lt40, lt7, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c107 : v51 → (¬ v31) → (¬ v104) → (¬ v205) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 6, 10, lt69, lt8, lt41, lt21, lt25, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c108 : (¬ v116) → v118 → (¬ v121) → False := packet3A (hp 3 9 10 12 lt47 lt23 lt2)
  have c109 : (¬ v97) → v101 → (¬ v115) → False := packet3A (hp 3 5 8 12 lt17 lt49 lt53)
  have c110 : v2 → v35 → (¬ v6) → (¬ v53) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 5, 1, 4, 2, 3, lt32, lt33, lt3, lt70, lt14, lt17, a, b, boolFalse c, boolFalse d⟩)))
  have c111 : (¬ v154) → v158 → (¬ v238) → False := packet0A (hp 4 9 10 12 lt34 lt23 lt2)
  have c112 : (¬ v118) → v121 → (¬ v238) → False := packet0A (hp 3 9 10 12 lt47 lt23 lt2)
  have c113 : v43 → (¬ v29) → (¬ v88) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 3, 4, 7, lt6, lt22, lt41, lt11, lt0, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c114 : v104 → v204 → (¬ v96) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 10, 5, 7, lt21, lt25, lt2, lt17, lt18, lt65, a, b, boolFalse c, boolFalse d⟩)))
  have c115 : v138 → (¬ v129) → (¬ v181) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 6, 5, 9, 10, lt40, lt7, lt3, lt55, lt23, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c116 : v53 → (¬ v70) → v97 → False := packet1B (hp 2 3 5 8 lt14 lt17 lt49)
  have c117 : v135 → v199 → (¬ v141) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 6, 9, 7, 8, lt40, lt22, lt54, lt0, lt19, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c118 : v13 → v134 → (¬ v0) → (¬ v26) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 4, 6, 1, 2, lt71, lt40, lt44, lt32, lt42, lt43, a, b, boolFalse c, boolFalse d⟩)))
  have c119 : v57 → v118 → (¬ v72) → (¬ v185) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 5, 10, lt14, lt47, lt28, lt48, lt52, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c120 : (¬ v1) → v4 → (¬ v31) → False := packet2A (hp 0 1 3 6 lt32 lt41 lt21)
  have c121 : v15 → (¬ v1) → (¬ v33) → (¬ v118) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 4, 1, 3, 9, lt71, lt12, lt32, lt41, lt47, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c122 : v124 → (¬ v88) → (¬ v141) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 7, 8, lt20, lt8, lt11, lt0, lt19, lt57, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c123 : (¬ v104) → v123 → (¬ v206) → False := packet1A (hp 3 6 10 15 lt21 lt25 lt26)
  have c124 : v144 → v225 → v257 → False := fun a b c => hn (.inl ⟨4, 7, 11, 13, 14, lt0, lt72, lt38, lt9, a, b, c⟩)
  have c125 : v108 → (¬ v110) → (¬ v220) → (¬ v248) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 7, 9, 14, lt21, lt66, lt56, lt27, lt73, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c126 : v118 → (¬ v88) → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 9, 4, 7, 10, lt47, lt28, lt11, lt0, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c127 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v107) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 14, lt32, lt42, lt14, lt21, lt74, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c128 : (¬ v22) → (¬ v52) → (¬ v91) → (¬ v158) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 10, 12, lt42, lt14, lt11, lt75, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c129 : (¬ v50) → (¬ v252) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨1, 10, 12, 13, 14, 15, lt76, lt2, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c130 : v57 → v119 → (¬ v81) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 9, 7, 10, lt14, lt47, lt77, lt43, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c131 : v110 → v219 → (¬ v92) → (¬ v161) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 7, 9, 4, 11, lt56, lt27, lt28, lt11, lt58, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c132 : v48 → (¬ v22) → (¬ v56) → (¬ v114) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 9, 2, 3, 8, lt64, lt54, lt42, lt14, lt15, lt16, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c133 : v51 → (¬ v37) → (¬ v143) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 4, 7, 10, lt69, lt8, lt33, lt0, lt1, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c134 : v178 → (¬ v184) → v229 → False := packet0B (hp 5 8 10 11 lt49 lt37 lt60)
  have c135 : v172 → v219 → (¬ v184) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 7, 9, 10, 11, lt18, lt27, lt28, lt52, lt60, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c136 : (¬ v4) → (¬ v43) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 9, 10, 12, lt32, lt6, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c137 : v120 → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 9, 12, 13, 14, lt47, lt61, lt20, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c138 : (¬ v191) → v192 → (¬ v213) → False := packet2A (hp 6 7 8 10 lt44 lt19 lt37)
  have c139 : v117 → (¬ v102) → (¬ v191) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 11, 9, 6, 7, 8, lt47, lt54, lt21, lt44, lt19, lt16, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c140 : v142 → v219 → (¬ v128) → (¬ v179) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 9, 5, 8, lt0, lt27, lt28, lt3, lt49, lt53, a, b, boolFalse c, boolFalse d⟩)))
  have c141 : v93 → v163 → (¬ v111) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 12, 7, 10, lt11, lt12, lt8, lt56, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c142 : v42 → (¬ v23) → (¬ v61) → (¬ v127) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 7, 6, 2, 4, 5, lt6, lt44, lt42, lt45, lt3, lt18, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c143 : v45 → (¬ v23) → (¬ v63) → (¬ v144) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 6, 2, 4, 7, lt6, lt68, lt42, lt45, lt0, lt72, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c144 : v58 → v121 → (¬ v70) → (¬ v179) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 10, 5, 8, lt14, lt39, lt2, lt48, lt49, lt53, a, b, boolFalse c, boolFalse d⟩)))
  have c145 : v173 → v223 → v255 → False := fun a b c => hn (.inl ⟨5, 7, 10, 13, 14, lt18, lt1, lt24, lt9, a, b, c⟩)
  have c146 : (¬ v138) → (¬ v209) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨4, 6, 12, 13, 14, 15, lt40, lt7, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c147 : v11 → v102 → (¬ v7) → (¬ v63) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 3, 6, 2, 4, lt31, lt21, lt44, lt70, lt45, lt0, a, b, boolFalse c, boolFalse d⟩)))
  have c148 : (¬ v199) → False := fun a => a f5
  have c149 : v26 → v79 → v213 → False := fun a b c => hn (.inl ⟨1, 2, 7, 8, 10, lt42, lt43, lt19, lt37, a, b, c⟩)
  have c150 : v249 → (¬ v250) → v256 → False := packet2B (hp 10 11 12 13 lt60 lt5 lt8)
  have c151 : v106 → (¬ v96) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 6, 5, 7, 10, lt21, lt7, lt17, lt18, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c152 : (¬ v191) → (¬ v213) → (¬ v230) → (¬ v253) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 8, 10, 12, 14, lt44, lt19, lt37, lt2, lt78, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c153 : v62 → v135 → v199 → False := fun a b c => hn (.inl ⟨2, 4, 6, 9, 11, lt45, lt40, lt22, lt54, a, b, c⟩)
  have c154 : (¬ v0) → v1 → (¬ v22) → False := packet2A (hp 0 1 2 3 lt32 lt42 lt14)
  have c155 : v154 → (¬ v136) → (¬ v203) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 9, 6, 10, 11, lt34, lt28, lt40, lt25, lt60, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c156 : v94 → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 4, 12, 13, 14, lt11, lt35, lt20, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c157 : v163 → (¬ v134) → (¬ v191) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 6, 7, 8, lt12, lt8, lt40, lt44, lt19, lt57, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c158 : v93 → (¬ v103) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 4, 6, 9, 10, lt11, lt12, lt21, lt22, lt23, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c159 : v49 → (¬ v22) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 3, 4, lt64, lt28, lt42, lt14, lt11, lt12, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c160 : v103 → (¬ v86) → (¬ v128) → (¬ v176) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 9, 6, 4, 5, 8, lt21, lt22, lt11, lt3, lt49, lt79, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c161 : v103 → v198 → (¬ v88) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 4, 7, lt21, lt22, lt23, lt11, lt0, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c162 : v13 → (¬ v0) → (¬ v22) → (¬ v54) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 4, 1, 2, 3, lt71, lt40, lt32, lt42, lt14, lt21, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c163 : (¬ v17) → (¬ v200) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 9, 12, 13, 14, lt80, lt22, lt28, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c164 : (¬ v20) → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨0, 9, 12, 13, 14, 15, lt81, lt28, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c165 : v49 → (¬ v26) → (¬ v81) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 7, 10, lt64, lt28, lt42, lt43, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c166 : (¬ v31) → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 6, 9, 12, 15, lt41, lt21, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c167 : v55 → v109 → v213 → False := fun a b c => hn (.inl ⟨2, 3, 7, 8, 10, lt14, lt56, lt19, lt37, a, b, c⟩)
  have c168 : (¬ v30) → (¬ v96) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 5, 7, 10, 12, lt41, lt17, lt18, lt1, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c169 : v63 → v141 → v213 → False := fun a b c => hn (.inl ⟨2, 4, 7, 8, 10, lt45, lt0, lt19, lt37, a, b, c⟩)
  have c170 : (¬ v1) → v3 → (¬ v10) → False := packet3A (hp 0 1 3 5 lt32 lt41 lt17)
  have c171 : (¬ v36) → (¬ v135) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 6, 9, 10, 12, lt33, lt40, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c172 : (¬ v87) → (¬ v135) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 6, 9, 12, 15, lt11, lt40, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c173 : (¬ v218) → v219 → (¬ v241) → False := packet2A (hp 7 9 11 12 lt27 lt54 lt5)
  have c174 : v211 → (¬ v192) → (¬ v221) → (¬ v251) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 14, 7, 10, 11, lt74, lt10, lt44, lt1, lt60, lt63, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c175 : v99 → v184 → (¬ v89) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 5, 10, 4, 8, lt17, lt52, lt60, lt11, lt36, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c176 : v177 → v230 → v252 → False := fun a b c => hn (.inl ⟨5, 8, 10, 12, 13, lt49, lt37, lt2, lt8, a, b, c⟩)
  have c177 : v16 → (¬ v0) → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 7, 6, 1, 2, 5, lt80, lt44, lt32, lt42, lt48, lt18, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c178 : v64 → v150 → v235 → False := fun a b c => hn (.inl ⟨2, 4, 8, 12, 13, lt45, lt36, lt53, lt8, a, b, c⟩)
  have c179 : v217 → v238 → (¬ v214) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 12, 9, 10, 8, 11, lt27, lt23, lt2, lt19, lt16, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c180 : v86 → v129 → v182 → False := fun a b c => hn (.inl ⟨3, 4, 5, 9, 11, lt11, lt3, lt55, lt54, a, b, c⟩)
  have c181 : v21 → (¬ v11) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 3, 6, 9, lt13, lt2, lt31, lt21, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c182 : v63 → v146 → (¬ v73) → (¬ v188) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 4, 7, 5, 11, lt45, lt0, lt30, lt48, lt4, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c183 : v20 → (¬ v4) → (¬ v45) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 6, 11, lt81, lt28, lt32, lt6, lt68, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c184 : (¬ v33) → v34 → (¬ v49) → False := packet3A (hp 1 3 9 12 lt41 lt47 lt28)
  have c185 : v172 → v219 → (¬ v178) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 7, 9, 8, 11, lt18, lt27, lt28, lt49, lt16, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c186 : v49 → (¬ v31) → (¬ v104) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 6, 10, lt64, lt28, lt41, lt21, lt25, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c187 : (¬ v13) → (¬ v135) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 9, 12, 15, lt71, lt40, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c188 : v54 → v104 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 6, 5, 7, lt14, lt21, lt25, lt48, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c189 : v50 → (¬ v25) → (¬ v75) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 10, 2, 6, 9, lt76, lt2, lt42, lt62, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c190 : v12 → (¬ v0) → (¬ v23) → (¬ v67) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 2, 4, lt31, lt20, lt32, lt42, lt45, lt12, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c191 : v23 → v62 → v134 → False := fun a b c => hn (.inl ⟨1, 2, 4, 6, 7, lt42, lt45, lt40, lt44, a, b, c⟩)
  have c192 : v59 → (¬ v73) → v100 → False := packet0B (hp 2 3 5 11 lt14 lt17 lt4)
  have c193 : (¬ v11) → v12 → (¬ v106) → False := packet2A (hp 0 3 6 12 lt31 lt21 lt7)
  have c194 : v29 → v88 → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 3, 4, 2, 5, lt41, lt11, lt0, lt42, lt48, lt18, a, b, boolFalse c, boolFalse d⟩)))
  have c195 : v1 → v29 → v86 → False := fun a b c => hn (.inl ⟨0, 1, 3, 4, 5, lt32, lt41, lt11, lt3, a, b, c⟩)
  have c196 : v200 → (¬ v192) → (¬ v221) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 12, 9, 7, 10, 11, lt22, lt28, lt44, lt1, lt60, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c197 : v125 → (¬ v122) → (¬ v255) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 12, 10, 13, 14, lt20, lt29, lt39, lt24, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c198 : v52 → v87 → v134 → False := fun a b c => hn (.inl ⟨2, 3, 4, 6, 7, lt14, lt11, lt40, lt44, a, b, c⟩)
  have c199 : v142 → v219 → (¬ v157) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 9, 10, 11, lt0, lt27, lt28, lt75, lt60, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c200 : v103 → v200 → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 9, 7, 10, lt21, lt22, lt28, lt56, lt1, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c201 : v5 → (¬ v7) → (¬ v65) → (¬ v154) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 4, 9, lt32, lt69, lt70, lt45, lt34, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c202 : v165 → v199 → (¬ v171) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 11, 6, 9, 7, 8, lt51, lt22, lt54, lt18, lt19, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c203 : v20 → (¬ v11) → (¬ v104) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 3, 6, 10, lt81, lt28, lt31, lt21, lt25, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c204 : v70 → v177 → v229 → False := fun a b c => hn (.inl ⟨2, 5, 8, 10, 11, lt48, lt49, lt37, lt60, a, b, c⟩)
  have c205 : (¬ v22) → v23 → (¬ v29) → False := packet3A (hp 1 2 3 4 lt42 lt14 lt11)
  have c206 : (¬ v152) → v154 → (¬ v238) → False := packet2A (hp 4 9 10 12 lt34 lt23 lt2)
  have c207 : v76 → v203 → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 10, 4, 8, lt62, lt25, lt60, lt45, lt36, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c208 : v165 → v199 → v241 → False := fun a b c => hn (.inl ⟨5, 6, 9, 11, 12, lt51, lt22, lt54, lt5, a, b, c⟩)
  have c209 : v98 → v181 → v237 → False := fun a b c => hn (.inl ⟨3, 5, 9, 10, 11, lt17, lt55, lt23, lt60, a, b, c⟩)
  have c210 : v21 → (¬ v1) → (¬ v29) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 1, 3, 4, lt13, lt2, lt32, lt41, lt11, lt12, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c211 : (¬ v0) → (¬ v22) → (¬ v53) → (¬ v95) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 5, 6, lt32, lt42, lt14, lt17, lt51, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c212 : (¬ v15) → (¬ v163) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 12, 13, 14, 15, lt71, lt12, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c213 : v43 → (¬ v23) → (¬ v64) → (¬ v147) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 4, 8, lt6, lt22, lt42, lt45, lt36, lt79, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c214 : (¬ v23) → (¬ v61) → (¬ v126) → (¬ v168) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 4, 5, 6, 12, lt42, lt45, lt3, lt51, lt7, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c215 : (¬ v158) → (¬ v252) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨4, 10, 12, 13, 14, 15, lt75, lt2, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c216 : (¬ v219) → False := fun a => a f9
  have c217 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v103) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 9, lt32, lt42, lt14, lt21, lt22, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c218 : (¬ v245) → v248 → (¬ v260) → False := packet1A (hp 9 12 14 15 lt28 lt78 lt10)
  have c219 : (¬ v29) → (¬ v87) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 4, 6, 9, 12, lt41, lt11, lt40, lt22, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c220 : v57 → (¬ v61) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 9, 3, 4, 5, 7, lt14, lt47, lt45, lt3, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c221 : v25 → v75 → v199 → False := fun a b c => hn (.inl ⟨1, 2, 6, 9, 11, lt42, lt62, lt22, lt54, a, b, c⟩)
  have c222 : v36 → v134 → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 4, 6, 2, 5, lt33, lt40, lt44, lt42, lt48, lt18, a, b, boolFalse c, boolFalse d⟩)))
  have c223 : v7 → v63 → v141 → False := fun a b c => hn (.inl ⟨0, 2, 4, 7, 8, lt70, lt45, lt0, lt19, a, b, c⟩)
  have c224 : v7 → v61 → v128 → False := fun a b c => hn (.inl ⟨0, 2, 4, 5, 8, lt70, lt45, lt3, lt49, a, b, c⟩)
  have c225 : (¬ v2) → (¬ v36) → (¬ v135) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 4, 6, 9, 15, lt32, lt33, lt40, lt22, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c226 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v135) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 9, lt42, lt14, lt11, lt40, lt22, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c227 : v78 → v209 → (¬ v69) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 6, 12, 5, 7, lt62, lt7, lt8, lt48, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c228 : v125 → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 12, 6, 9, 12, lt20, lt29, lt21, lt22, lt28, lt29, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c229 : (¬ v165) → False := fun a => a f8.1
  have c230 : v116 → (¬ v86) → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 9, 4, 5, 7, lt47, lt23, lt11, lt3, lt18, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c231 : v211 → (¬ v191) → (¬ v214) → (¬ v234) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 14, 7, 8, 11, lt74, lt10, lt44, lt19, lt16, lt63, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c232 : (¬ v25) → (¬ v75) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 9, 12, 15, lt42, lt62, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c233 : v5 → (¬ v6) → (¬ v57) → (¬ v118) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 3, 9, lt32, lt69, lt70, lt14, lt47, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c234 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 12, lt32, lt42, lt14, lt21, lt7, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c235 : (¬ v244) → v245 → (¬ v258) → False := packet2A (hp 9 12 13 14 lt28 lt8 lt9)
  have c236 : (¬ v36) → (¬ v135) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 6, 9, 10, 15, lt33, lt40, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c237 : v37 → v141 → (¬ v22) → (¬ v56) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 4, 7, 2, 3, lt33, lt0, lt19, lt42, lt14, lt15, a, b, boolFalse c, boolFalse d⟩)))
  have c238 : v165 → v200 → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 6, 9, 7, 10, lt51, lt22, lt28, lt18, lt1, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c239 : v75 → v199 → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 9, 4, 8, lt62, lt22, lt54, lt45, lt36, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c240 : v75 → v198 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 6, 9, 5, 7, lt62, lt22, lt23, lt48, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c241 : v51 → (¬ v25) → (¬ v75) → (¬ v201) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 2, 6, 9, lt69, lt8, lt42, lt62, lt22, lt77, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c242 : v20 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 2, 3, lt81, lt28, lt32, lt42, lt14, lt20, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c243 : v96 → v175 → v227 → False := fun a b c => hn (.inl ⟨3, 5, 7, 13, 14, lt17, lt18, lt30, lt9, a, b, c⟩)
  have c244 : v219 → v244 → (¬ v221) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 13, 9, 12, 10, 11, lt27, lt28, lt8, lt1, lt60, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c245 : v54 → (¬ v74) → v102 → False := packet1B (hp 2 3 6 7 lt14 lt21 lt44)
  have c246 : v99 → v185 → v252 → False := fun a b c => hn (.inl ⟨3, 5, 10, 12, 13, lt17, lt52, lt2, lt8, a, b, c⟩)
  have c247 : v103 → v198 → (¬ v86) → (¬ v130) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 4, 5, lt21, lt22, lt23, lt11, lt3, lt52, a, b, boolFalse c, boolFalse d⟩)))
  have c248 : (¬ v191) → v193 → (¬ v214) → False := packet2A (hp 6 7 8 11 lt44 lt19 lt16)
  have c249 : v24 → v69 → v171 → False := fun a b c => hn (.inl ⟨1, 2, 5, 7, 8, lt42, lt48, lt18, lt19, a, b, c⟩)
  have c250 : v18 → (¬ v0) → (¬ v22) → (¬ v58) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 10, 6, 1, 2, 3, lt80, lt25, lt32, lt42, lt14, lt39, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c251 : v124 → (¬ v96) → (¬ v173) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 5, 7, 10, lt20, lt8, lt17, lt18, lt1, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c252 : (¬ v18) → (¬ v204) → (¬ v252) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 10, 12, 13, 14, lt80, lt25, lt2, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c253 : v220 → (¬ v213) → (¬ v231) → (¬ v255) → False := fun a b c d => hn (.inr (.inr (.inr ⟨7, 14, 9, 8, 10, 13, lt27, lt73, lt19, lt37, lt24, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c254 : v165 → v202 → (¬ v190) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 15, 6, 9, 13, 14, lt51, lt22, lt61, lt82, lt9, lt10, a, b, boolFalse c, boolFalse d⟩)))
  have c255 : v17 → (¬ v10) → (¬ v96) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 3, 5, 7, lt80, lt22, lt31, lt17, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c256 : v124 → (¬ v116) → (¬ v237) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 9, 10, 11, lt20, lt8, lt47, lt23, lt60, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c257 : v103 → v198 → (¬ v97) → (¬ v177) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 5, 8, lt21, lt22, lt23, lt17, lt49, lt37, a, b, boolFalse c, boolFalse d⟩)))
  have c258 : (¬ v103) → v120 → (¬ v202) → False := packet1A (hp 3 6 9 15 lt21 lt22 lt61)
  have c259 : v107 → (¬ v101) → (¬ v189) → (¬ v258) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 5, 12, 13, lt21, lt74, lt17, lt83, lt8, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c260 : (¬ v22) → (¬ v54) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 9, 12, lt42, lt14, lt21, lt22, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c261 : (¬ v117) → v118 → (¬ v241) → False := packet2A (hp 3 9 11 12 lt47 lt54 lt5)
  have c262 : (¬ v192) → (¬ v222) → (¬ v252) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 10, 12, 13, 14, lt44, lt1, lt2, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c263 : v124 → (¬ v104) → (¬ v203) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 6, 10, 11, lt20, lt8, lt21, lt25, lt60, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c264 : v60 → v124 → (¬ v69) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 12, 5, 7, lt14, lt20, lt8, lt48, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c265 : v171 → v215 → v235 → False := fun a b c => hn (.inl ⟨5, 7, 8, 12, 13, lt18, lt19, lt53, lt8, a, b, c⟩)
  have c266 : (¬ v17) → v19 → (¬ v200) → False := packet2A (hp 0 6 9 12 lt80 lt22 lt28)
  have c267 : v36 → v134 → (¬ v22) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 4, 6, 2, 3, lt33, lt40, lt44, lt42, lt14, lt56, a, b, boolFalse c, boolFalse d⟩)))
  have c268 : v17 → (¬ v3) → (¬ v40) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 5, 7, lt80, lt22, lt32, lt46, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c269 : (¬ v47) → v49 → (¬ v238) → False := packet2A (hp 1 9 10 12 lt64 lt23 lt2)
  have c270 : v4 → (¬ v6) → (¬ v53) → (¬ v95) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 1, 2, 3, 5, lt32, lt6, lt70, lt14, lt17, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c271 : (¬ v5) → (¬ v51) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 12, 13, 14, 15, lt32, lt69, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c272 : v69 → v174 → v226 → False := fun a b c => hn (.inl ⟨2, 5, 7, 12, 13, lt48, lt18, lt65, lt8, a, b, c⟩)
  have c273 : v86 → v127 → v171 → False := fun a b c => hn (.inl ⟨3, 4, 5, 7, 8, lt11, lt3, lt18, lt19, a, b, c⟩)
  have c274 : v167 → v207 → v256 → False := fun a b c => hn (.inl ⟨5, 6, 11, 12, 13, lt51, lt68, lt5, lt8, a, b, c⟩)
  have c275 : v224 → (¬ v225) → v256 → False := packet2B (hp 7 11 12 13 lt72 lt5 lt8)
  have c276 : v127 → (¬ v141) → v171 → False := packet1B (hp 4 5 7 8 lt3 lt18 lt19)
  have c277 : v57 → v118 → (¬ v82) → (¬ v230) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 8, 10, lt14, lt47, lt28, lt59, lt37, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c278 : (¬ v39) → (¬ v163) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 12, 13, 14, 15, lt33, lt12, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c279 : v11 → (¬ v0) → (¬ v24) → (¬ v68) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 3, 1, 2, 5, lt31, lt21, lt32, lt42, lt48, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c280 : (¬ v23) → (¬ v62) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 4, 6, 9, 12, lt42, lt45, lt40, lt22, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c281 : (¬ v204) → (¬ v252) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨6, 10, 12, 13, 14, 15, lt25, lt2, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c282 : v56 → v115 → v235 → False := fun a b c => hn (.inl ⟨2, 3, 8, 12, 13, lt14, lt15, lt53, lt8, a, b, c⟩)
  have c283 : (¬ v44) → v46 → (¬ v204) → False := packet2A (hp 1 6 10 12 lt6 lt25 lt2)
  have c284 : v2 → v36 → v134 → False := fun a b c => hn (.inl ⟨0, 1, 4, 6, 7, lt32, lt33, lt40, lt44, a, b, c⟩)
  have c285 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v91) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 10, lt32, lt42, lt14, lt11, lt75, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c286 : v68 → v165 → v199 → False := fun a b c => hn (.inl ⟨2, 5, 6, 9, 11, lt48, lt51, lt22, lt54, a, b, c⟩)
  have c287 : v106 → (¬ v88) → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 6, 4, 7, 10, lt21, lt7, lt11, lt0, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c288 : v22 → False := f6
  have c289 : v50 → (¬ v36) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 10, 4, 6, 9, lt76, lt2, lt33, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c290 : v43 → (¬ v24) → (¬ v70) → (¬ v176) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 5, 8, lt6, lt22, lt42, lt48, lt49, lt79, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c291 : v43 → v198 → (¬ v29) → (¬ v91) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 3, 4, lt6, lt22, lt23, lt41, lt11, lt75, a, b, boolFalse c, boolFalse d⟩)))
  have c292 : v125 → (¬ v119) → (¬ v247) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 12, 9, 13, 14, lt20, lt29, lt47, lt77, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c293 : (¬ v103) → v118 → (¬ v200) → False := packet1A (hp 3 6 9 12 lt21 lt22 lt28)
  have c294 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v136) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 10, lt42, lt14, lt11, lt40, lt25, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c295 : v219 → v244 → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 13, 9, 12, 8, 11, lt27, lt28, lt8, lt19, lt16, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c296 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v140) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 15, lt42, lt14, lt11, lt40, lt66, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c297 : v127 → v173 → v221 → False := fun a b c => hn (.inl ⟨4, 5, 7, 10, 11, lt3, lt18, lt1, lt60, a, b, c⟩)
  have c298 : v135 → v198 → (¬ v128) → (¬ v177) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 10, 6, 9, 5, 8, lt40, lt22, lt23, lt3, lt49, lt37, a, b, boolFalse c, boolFalse d⟩)))
  have c299 : v142 → v217 → v237 → False := fun a b c => hn (.inl ⟨4, 7, 9, 10, 11, lt0, lt27, lt23, lt60, a, b, c⟩)
  have c300 : v31 → (¬ v23) → (¬ v61) → (¬ v126) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 6, 3, 2, 4, 5, lt41, lt21, lt42, lt45, lt3, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c301 : (¬ v138) → v164 → (¬ v210) → False := packet1A (hp 4 6 12 15 lt40 lt7 lt29)
  have c302 : v52 → v90 → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 9, 3, 4, 5, 7, lt14, lt11, lt34, lt48, lt18, lt27, a, b, boolFalse c, boolFalse d⟩)))
  have c303 : v58 → v122 → (¬ v69) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 10, 5, 7, lt14, lt39, lt24, lt48, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c304 : (¬ v19) → (¬ v209) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 12, 13, 14, 15, lt80, lt7, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c305 : v103 → v198 → (¬ v89) → (¬ v148) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 4, 8, lt21, lt22, lt23, lt11, lt36, lt37, a, b, boolFalse c, boolFalse d⟩)))
  have c306 : v233 → (¬ v236) → v257 → False := packet1B (hp 8 11 13 14 lt16 lt38 lt9)
  have c307 : (¬ v6) → v8 → (¬ v54) → False := packet2A (hp 0 2 3 6 lt70 lt14 lt21)
  have c308 : v138 → v209 → (¬ v127) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 6, 12, 5, 7, lt40, lt7, lt8, lt3, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c309 : v138 → v209 → (¬ v141) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 6, 12, 7, 8, lt40, lt7, lt8, lt0, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c310 : v39 → (¬ v31) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 4, 3, 6, 9, lt33, lt12, lt41, lt21, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c311 : v77 → (¬ v61) → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 11, 6, 4, 5, 8, lt62, lt68, lt45, lt3, lt49, lt16, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c312 : (¬ v4) → (¬ v43) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 9, 12, 15, lt32, lt6, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c313 : v51 → (¬ v30) → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 5, 7, lt69, lt8, lt41, lt17, lt18, lt30, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c314 : (¬ v38) → (¬ v152) → (¬ v237) → (¬ v249) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 9, 10, 11, 12, lt33, lt34, lt23, lt60, lt5, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c315 : v13 → (¬ v0) → (¬ v24) → (¬ v68) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 4, 1, 2, 5, lt71, lt40, lt32, lt42, lt48, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c316 : v81 → v222 → v252 → False := fun a b c => hn (.inl ⟨2, 7, 10, 12, 13, lt43, lt1, lt2, lt8, a, b, c⟩)
  have c317 : v0 → v26 → v79 → False := fun a b c => hn (.inl ⟨0, 1, 2, 7, 8, lt32, lt42, lt43, lt19, a, b, c⟩)
  have c318 : v165 → v199 → v243 → False := fun a b c => hn (.inl ⟨5, 6, 9, 11, 15, lt51, lt22, lt54, lt63, a, b, c⟩)
  have c319 : v169 → (¬ v183) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 14, 6, 9, 12, 13, lt51, lt74, lt55, lt28, lt8, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c320 : (¬ v217) → v219 → (¬ v238) → False := packet2A (hp 7 9 10 12 lt27 lt23 lt2)
  have c321 : v202 → (¬ v209) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 9, 12, 13, 14, lt22, lt61, lt7, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c322 : v15 → (¬ v6) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 4, 2, 3, 6, lt71, lt12, lt70, lt14, lt21, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c323 : v162 → v257 → v261 → False := fun a b c => hn (.inl ⟨4, 11, 13, 14, 15, lt58, lt38, lt9, lt10, a, b, c⟩)
  have c324 : (¬ v13) → (¬ v135) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 9, 10, 15, lt71, lt40, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c325 : v127 → v175 → (¬ v149) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 5, 7, 8, 11, lt3, lt18, lt30, lt36, lt16, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c326 : v103 → v198 → (¬ v96) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 5, 7, lt21, lt22, lt23, lt17, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c327 : v104 → (¬ v96) → (¬ v172) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 6, 5, 7, 9, lt21, lt25, lt17, lt18, lt27, lt23, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c328 : v96 → v172 → v219 → False := fun a b c => hn (.inl ⟨3, 5, 7, 9, 12, lt17, lt18, lt27, lt28, a, b, c⟩)
  have c329 : v42 → (¬ v22) → (¬ v53) → (¬ v96) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 7, 6, 2, 3, 5, lt6, lt44, lt42, lt14, lt17, lt18, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c330 : v11 → v102 → (¬ v0) → (¬ v26) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 3, 6, 1, 2, lt31, lt21, lt44, lt32, lt42, lt43, a, b, boolFalse c, boolFalse d⟩)))
  have c331 : v65 → v152 → (¬ v55) → (¬ v111) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 4, 9, 3, 7, lt45, lt34, lt23, lt14, lt56, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c332 : v52 → v86 → v128 → False := fun a b c => hn (.inl ⟨2, 3, 4, 5, 8, lt14, lt11, lt3, lt49, a, b, c⟩)
  have c333 : v44 → (¬ v22) → (¬ v53) → (¬ v99) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 6, 2, 3, 5, lt6, lt25, lt42, lt14, lt17, lt52, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c334 : (¬ v198) → v199 → (¬ v237) → False := packet2A (hp 6 9 10 11 lt22 lt23 lt60)
  have c335 : v164 → (¬ v159) → (¬ v255) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 12, 10, 13, 14, lt12, lt29, lt75, lt24, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c336 : (¬ v22) → (¬ v54) → (¬ v104) → (¬ v204) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 10, 12, lt42, lt14, lt21, lt25, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c337 : v227 → v261 → (¬ v214) → (¬ v234) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 13, 14, 8, 11, lt30, lt9, lt10, lt19, lt16, lt63, a, b, boolFalse c, boolFalse d⟩)))
  have c338 : v165 → (¬ v167) → v199 → False := packet2B (hp 5 6 9 11 lt51 lt22 lt54)
  have c339 : v49 → (¬ v25) → (¬ v76) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 6, 10, lt64, lt28, lt42, lt62, lt25, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c340 : (¬ v191) → (¬ v215) → (¬ v235) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 8, 12, 13, 14, lt44, lt19, lt53, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c341 : v222 → v252 → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 13, 10, 12, 8, 11, lt1, lt2, lt8, lt19, lt16, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c342 : v55 → v109 → (¬ v61) → (¬ v128) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 8, 3, 7, 4, 5, lt14, lt56, lt19, lt45, lt3, lt49, a, b, boolFalse c, boolFalse d⟩)))
  have c343 : v136 → v203 → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 6, 10, 5, 8, lt40, lt25, lt60, lt3, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c344 : (¬ v6) → (¬ v54) → (¬ v104) → (¬ v206) → False := fun a b c d => hn (.inr (.inl ⟨0, 2, 3, 6, 10, 15, lt70, lt14, lt21, lt25, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c345 : v17 → (¬ v2) → (¬ v37) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 4, 7, lt80, lt22, lt32, lt33, lt0, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c346 : v15 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 4, 1, 2, 3, lt71, lt12, lt32, lt42, lt14, lt20, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c347 : v13 → v134 → (¬ v6) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 4, 6, 2, 3, lt71, lt40, lt44, lt70, lt14, lt56, a, b, boolFalse c, boolFalse d⟩)))
  have c348 : v63 → v143 → v221 → False := fun a b c => hn (.inl ⟨2, 4, 7, 10, 11, lt45, lt0, lt1, lt60, a, b, c⟩)
  have c349 : (¬ v49) → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨1, 9, 12, 13, 14, 15, lt64, lt28, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c350 : (¬ v0) → (¬ v22) → (¬ v57) → (¬ v120) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 9, 15, lt32, lt42, lt14, lt47, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c351 : v61 → v130 → v184 → False := fun a b c => hn (.inl ⟨2, 4, 5, 10, 11, lt45, lt3, lt52, lt60, a, b, c⟩)
  have c352 : (¬ v98) → (¬ v183) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨3, 5, 9, 12, 13, 14, lt17, lt55, lt28, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c353 : (¬ v36) → v38 → (¬ v43) → False := packet3A (hp 1 4 6 9 lt33 lt40 lt22)
  have c354 : (¬ v135) → v138 → (¬ v200) → False := packet2A (hp 4 6 9 12 lt40 lt22 lt28)
  have c355 : v222 → v254 → (¬ v227) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 10, 12, 13, 14, lt1, lt2, lt29, lt30, lt9, lt10, a, b, boolFalse c, boolFalse d⟩)))
  have c356 : v199 → v242 → v257 → False := fun a b c => hn (.inl ⟨6, 9, 11, 13, 14, lt22, lt54, lt38, lt9, a, b, c⟩)
  have c357 : v104 → (¬ v86) → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 6, 4, 5, 7, lt21, lt25, lt11, lt3, lt18, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c358 : v2 → v37 → v141 → False := fun a b c => hn (.inl ⟨0, 1, 4, 7, 8, lt32, lt33, lt0, lt19, a, b, c⟩)
  have c359 : v119 → (¬ v87) → (¬ v137) → (¬ v208) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 9, 4, 6, 11, lt47, lt77, lt11, lt40, lt68, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c360 : (¬ v0) → (¬ v22) → (¬ v57) → (¬ v118) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 9, 12, lt32, lt42, lt14, lt47, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c361 : (¬ v4) → (¬ v43) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 9, 10, 15, lt32, lt6, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c362 : v209 → (¬ v191) → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 13, 12, 7, 8, 11, lt7, lt8, lt44, lt19, lt16, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c363 : v17 → (¬ v0) → (¬ v24) → (¬ v71) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 2, 5, lt80, lt22, lt32, lt42, lt48, lt55, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c364 : v212 → False := fun a => Bool.noConfusion (f1.symm.trans a)
  have c365 : v165 → v199 → (¬ v173) → (¬ v221) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 11, 6, 9, 7, 10, lt51, lt22, lt54, lt18, lt1, lt60, a, b, boolFalse c, boolFalse d⟩)))
  have c366 : v24 → v70 → v177 → False := fun a b c => hn (.inl ⟨1, 2, 5, 8, 10, lt42, lt48, lt49, lt37, a, b, c⟩)
  have c367 : v24 → v72 → v184 → False := fun a b c => hn (.inl ⟨1, 2, 5, 10, 11, lt42, lt48, lt52, lt60, a, b, c⟩)
  have c368 : (¬ v0) → (¬ v22) → (¬ v58) → (¬ v121) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 10, 12, lt32, lt42, lt14, lt39, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c369 : v165 → (¬ v166) → v198 → False := packet2B (hp 5 6 9 10 lt51 lt22 lt23)
  have c370 : v163 → (¬ v152) → (¬ v237) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 9, 10, 11, lt12, lt8, lt34, lt23, lt60, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c371 : v139 → (¬ v154) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 14, 6, 9, 12, 13, lt40, lt74, lt34, lt28, lt8, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c372 : v63 → v145 → v226 → False := fun a b c => hn (.inl ⟨2, 4, 7, 12, 13, lt45, lt0, lt65, lt8, a, b, c⟩)
  have c373 : (¬ v22) → (¬ v52) → (¬ v93) → (¬ v164) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 12, 15, lt42, lt14, lt11, lt12, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c374 : (¬ v118) → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨3, 9, 12, 13, 14, 15, lt47, lt28, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c375 : v143 → v222 → v252 → False := fun a b c => hn (.inl ⟨4, 7, 10, 12, 13, lt0, lt1, lt2, lt8, a, b, c⟩)
  have c376 : v177 → (¬ v178) → v229 → False := packet2B (hp 5 8 10 11 lt49 lt37 lt60)
  have c377 : v57 → v118 → (¬ v81) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 7, 10, lt14, lt47, lt28, lt43, lt1, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c378 : (¬ v43) → v46 → (¬ v200) → False := packet2A (hp 1 6 9 12 lt6 lt22 lt28)
  have c379 : v202 → (¬ v205) → (¬ v255) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 9, 10, 13, 14, lt22, lt61, lt25, lt24, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c380 : v53 → v97 → v177 → False := fun a b c => hn (.inl ⟨2, 3, 5, 8, 10, lt14, lt17, lt49, lt37, a, b, c⟩)
  have c381 : v48 → (¬ v23) → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 9, 2, 4, 8, lt64, lt54, lt42, lt45, lt36, lt16, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c382 : v227 → v261 → (¬ v221) → (¬ v251) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 13, 14, 10, 11, lt30, lt9, lt10, lt1, lt60, lt63, a, b, boolFalse c, boolFalse d⟩)))
  have c383 : (¬ v1) → v6 → (¬ v22) → False := packet0A (hp 0 1 2 3 lt32 lt42 lt14)
  have c384 : v10 → v97 → (¬ v0) → (¬ v27) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 8, 3, 5, 1, 2, lt31, lt17, lt49, lt32, lt42, lt59, a, b, boolFalse c, boolFalse d⟩)))
  have c385 : v168 → v209 → (¬ v173) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 13, 6, 12, 7, 10, lt51, lt7, lt8, lt18, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c386 : v5 → (¬ v6) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 3, 6, lt32, lt69, lt70, lt14, lt21, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c387 : v140 → (¬ v142) → (¬ v217) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 6, 7, 9, 10, lt40, lt66, lt0, lt27, lt23, lt26, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c388 : v103 → v199 → (¬ v97) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 6, 9, 5, 8, lt21, lt22, lt54, lt17, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c389 : v67 → v163 → (¬ v79) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 4, 12, 7, 8, lt45, lt12, lt8, lt43, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c390 : v46 → (¬ v32) → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 6, 3, 7, 10, lt6, lt7, lt41, lt56, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c391 : v23 → v63 → v141 → False := fun a b c => hn (.inl ⟨1, 2, 4, 7, 8, lt42, lt45, lt0, lt19, a, b, c⟩)
  have c392 : v17 → (¬ v0) → (¬ v22) → (¬ v57) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 2, 3, lt80, lt22, lt32, lt42, lt14, lt47, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c393 : (¬ v0) → (¬ v23) → (¬ v65) → (¬ v154) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 4, 9, 12, lt32, lt42, lt45, lt34, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c394 : v54 → (¬ v55) → v74 → False := packet3B (hp 2 3 6 7 lt14 lt21 lt44)
  have c395 : v160 → (¬ v163) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 10, 12, 13, 14, lt75, lt26, lt12, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c396 : v170 → (¬ v172) → (¬ v217) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 15, 6, 7, 9, 10, lt51, lt66, lt18, lt27, lt23, lt26, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c397 : (¬ v87) → (¬ v135) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 6, 9, 10, 15, lt11, lt40, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c398 : (¬ v6) → (¬ v52) → (¬ v90) → (¬ v156) → False := fun a b c d => hn (.inr (.inl ⟨0, 2, 3, 4, 9, 15, lt70, lt14, lt11, lt34, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c399 : v6 → v54 → v102 → False := fun a b c => hn (.inl ⟨0, 2, 3, 6, 7, lt70, lt14, lt21, lt44, a, b, c⟩)
  have c400 : v36 → (¬ v22) → (¬ v53) → (¬ v95) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 6, 4, 2, 3, 5, lt33, lt40, lt42, lt14, lt17, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c401 : v43 → (¬ v30) → (¬ v96) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 3, 5, 7, lt6, lt22, lt41, lt17, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c402 : (¬ v6) → (¬ v57) → (¬ v119) → (¬ v247) → False := fun a b c d => hn (.inr (.inl ⟨0, 2, 3, 9, 13, 14, lt70, lt14, lt47, lt77, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c403 : v57 → v117 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 3, 9, 5, 8, lt14, lt47, lt54, lt48, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c404 : v32 → v109 → (¬ v24) → (¬ v70) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 3, 7, 2, 5, lt41, lt56, lt19, lt42, lt48, lt49, a, b, boolFalse c, boolFalse d⟩)))
  have c405 : v143 → v221 → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 7, 10, 5, 8, lt0, lt1, lt60, lt3, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c406 : (¬ v117) → v119 → (¬ v242) → False := packet2A (hp 3 9 11 13 lt47 lt54 lt38)
  have c407 : v93 → (¬ v116) → (¬ v237) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 4, 9, 10, 11, lt11, lt12, lt47, lt23, lt60, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c408 : v185 → (¬ v186) → v189 → False := packet3B (hp 5 10 12 13 lt52 lt2 lt8)
  have c409 : (¬ v135) → (¬ v200) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨4, 6, 9, 12, 13, 14, lt40, lt22, lt28, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c410 : v107 → (¬ v88) → (¬ v146) → (¬ v227) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 4, 7, 13, lt21, lt74, lt11, lt0, lt30, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c411 : v123 → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 10, 12, 13, 14, lt39, lt26, lt20, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c412 : v90 → v154 → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 7, 10, lt11, lt34, lt28, lt56, lt1, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c413 : v104 → (¬ v88) → (¬ v142) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 6, 4, 7, 9, lt21, lt25, lt11, lt0, lt27, lt23, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c414 : v167 → v208 → v257 → False := fun a b c => hn (.inl ⟨5, 6, 11, 13, 14, lt51, lt68, lt38, lt9, a, b, c⟩)
  have c415 : v53 → v96 → v171 → False := fun a b c => hn (.inl ⟨2, 3, 5, 7, 8, lt14, lt17, lt18, lt19, a, b, c⟩)
  have c416 : v108 → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 12, 13, 14, lt21, lt66, lt20, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c417 : v174 → (¬ v189) → v226 → False := packet1B (hp 5 7 12 13 lt18 lt65 lt8)
  have c418 : v1 → v32 → v109 → False := fun a b c => hn (.inl ⟨0, 1, 3, 7, 8, lt32, lt41, lt56, lt19, a, b, c⟩)
  have c419 : v69 → v171 → v213 → False := fun a b c => hn (.inl ⟨2, 5, 7, 8, 10, lt48, lt18, lt19, lt37, a, b, c⟩)
  have c420 : v57 → v118 → (¬ v83) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 8, 11, lt14, lt47, lt28, lt59, lt16, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c421 : (¬ v14) → v15 → (¬ v154) → False := packet2A (hp 0 4 9 12 lt71 lt34 lt28)
  have c422 : v106 → v209 → (¬ v89) → (¬ v151) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 4, 8, lt21, lt7, lt8, lt11, lt36, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c423 : v30 → v96 → v171 → False := fun a b c => hn (.inl ⟨1, 3, 5, 7, 8, lt41, lt17, lt18, lt19, a, b, c⟩)
  have c424 : v29 → v86 → v131 → False := fun a b c => hn (.inl ⟨1, 3, 4, 5, 11, lt41, lt11, lt3, lt4, a, b, c⟩)
  have c425 : v69 → v175 → v227 → False := fun a b c => hn (.inl ⟨2, 5, 7, 13, 14, lt48, lt18, lt30, lt9, a, b, c⟩)
  have c426 : v34 → (¬ v36) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 3, 4, 6, 9, lt41, lt20, lt33, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c427 : v210 → (¬ v205) → (¬ v255) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 12, 10, 13, 14, lt7, lt29, lt25, lt24, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c428 : v21 → (¬ v13) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 4, 6, 9, lt13, lt2, lt71, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c429 : v103 → (¬ v86) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 9, 6, 4, 5, 7, lt21, lt22, lt11, lt3, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c430 : v33 → v116 → (¬ v26) → (¬ v81) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 3, 9, 2, 7, lt41, lt47, lt23, lt42, lt43, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c431 : v2 → v36 → (¬ v6) → (¬ v54) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 6, 1, 4, 2, 3, lt32, lt33, lt40, lt70, lt14, lt21, a, b, boolFalse c, boolFalse d⟩)))
  have c432 : v169 → (¬ v185) → (¬ v252) → (¬ v258) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 14, 6, 10, 12, 13, lt51, lt74, lt52, lt2, lt8, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c433 : v163 → (¬ v127) → (¬ v173) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 5, 7, 10, lt12, lt8, lt3, lt18, lt1, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c434 : v188 → v257 → v261 → False := fun a b c => hn (.inl ⟨5, 11, 13, 14, 15, lt4, lt38, lt9, lt10, a, b, c⟩)
  have c435 : v20 → (¬ v3) → (¬ v41) → (¬ v185) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 5, 10, lt81, lt28, lt32, lt46, lt52, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c436 : v90 → (¬ v102) → (¬ v191) → (¬ v212) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 9, 4, 6, 7, 8, lt11, lt34, lt21, lt44, lt19, lt79, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c437 : (¬ v238) → (¬ v252) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨9, 10, 12, 13, 14, 15, lt23, lt2, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c438 : (¬ v135) → v156 → (¬ v202) → False := packet1A (hp 4 6 9 15 lt40 lt22 lt61)
  have c439 : v88 → v143 → v221 → False := fun a b c => hn (.inl ⟨3, 4, 7, 10, 11, lt11, lt0, lt1, lt60, a, b, c⟩)
  have c440 : v49 → (¬ v23) → (¬ v62) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 4, 6, lt64, lt28, lt42, lt45, lt40, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c441 : (¬ v25) → (¬ v75) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 9, 10, 12, lt42, lt62, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c442 : v57 → (¬ v74) → (¬ v191) → (¬ v212) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 9, 3, 6, 7, 8, lt14, lt47, lt62, lt44, lt19, lt79, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c443 : (¬ v17) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 9, 10, 12, 15, lt80, lt22, lt23, lt2, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c444 : v165 → v198 → v239 → False := fun a b c => hn (.inl ⟨5, 6, 9, 10, 13, lt51, lt22, lt23, lt24, a, b, c⟩)
  have c445 : v20 → (¬ v11) → (¬ v105) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 3, 6, 11, lt81, lt28, lt31, lt21, lt68, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c446 : v2 → v35 → v128 → False := fun a b c => hn (.inl ⟨0, 1, 4, 5, 8, lt32, lt33, lt3, lt49, a, b, c⟩)
  have c447 : v106 → v209 → (¬ v112) → (¬ v225) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 7, 11, lt21, lt7, lt8, lt56, lt72, lt38, a, b, boolFalse c, boolFalse d⟩)))
  have c448 : (¬ v31) → (¬ v103) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 6, 9, 10, 12, lt41, lt21, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c449 : v70 → v178 → v234 → False := fun a b c => hn (.inl ⟨2, 5, 8, 11, 15, lt48, lt49, lt16, lt63, a, b, c⟩)
  have c450 : v101 → v189 → (¬ v88) → (¬ v146) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 5, 12, 4, 7, lt17, lt83, lt8, lt11, lt0, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c451 : v43 → (¬ v22) → (¬ v52) → (¬ v90) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 3, 4, lt6, lt22, lt42, lt14, lt11, lt34, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c452 : v60 → v124 → (¬ v79) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 12, 7, 8, lt14, lt20, lt8, lt43, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c453 : v186 → v255 → v261 → False := fun a b c => hn (.inl ⟨5, 10, 13, 14, 15, lt52, lt24, lt9, lt10, a, b, c⟩)
  have c454 : v90 → v153 → (¬ v97) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 4, 9, 5, 8, lt11, lt34, lt54, lt17, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c455 : v6 → v55 → v109 → False := fun a b c => hn (.inl ⟨0, 2, 3, 7, 8, lt70, lt14, lt56, lt19, a, b, c⟩)
  have c456 : v91 → v158 → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 10, 6, 9, lt11, lt75, lt2, lt21, lt22, lt28, a, b, boolFalse c, boolFalse d⟩)))
  have c457 : (¬ v42) → (¬ v191) → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 7, 8, 11, 13, lt6, lt44, lt19, lt16, lt38, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c458 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v87) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 6, lt32, lt42, lt14, lt11, lt40, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c459 : v53 → v98 → v182 → False := fun a b c => hn (.inl ⟨2, 3, 5, 9, 11, lt14, lt17, lt55, lt54, a, b, c⟩)
  have c460 : v108 → (¬ v116) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 9, 10, 12, lt21, lt66, lt47, lt23, lt2, lt29, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c461 : v87 → v136 → (¬ v96) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 4, 6, 5, 7, lt11, lt40, lt25, lt17, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c462 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 12, lt32, lt42, lt14, lt11, lt12, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c463 : v172 → v219 → v244 → False := fun a b c => hn (.inl ⟨5, 7, 9, 12, 13, lt18, lt27, lt28, lt8, a, b, c⟩)
  have c464 : (¬ v1) → (¬ v31) → (¬ v103) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 6, 9, 15, lt32, lt41, lt21, lt22, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c465 : v142 → v219 → (¬ v131) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 9, 5, 11, lt0, lt27, lt28, lt3, lt4, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c466 : v14 → (¬ v0) → (¬ v26) → (¬ v80) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 4, 1, 2, 7, lt71, lt34, lt32, lt42, lt43, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c467 : v0 → v23 → v66 → False := fun a b c => hn (.inl ⟨0, 1, 2, 4, 11, lt32, lt42, lt45, lt58, a, b, c⟩)
  have c468 : v214 → False := f7
  have c469 : v47 → (¬ v22) → (¬ v53) → (¬ v99) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 2, 3, 5, lt64, lt23, lt42, lt14, lt17, lt52, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c470 : v55 → v111 → v221 → False := fun a b c => hn (.inl ⟨2, 3, 7, 10, 11, lt14, lt56, lt1, lt60, a, b, c⟩)
  have c471 : v185 → v253 → v260 → False := fun a b c => hn (.inl ⟨5, 10, 12, 14, 15, lt52, lt2, lt78, lt10, a, b, c⟩)
  have c472 : (¬ v11) → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 6, 9, 12, 15, lt31, lt21, lt22, lt28, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c473 : v31 → v102 → (¬ v23) → (¬ v63) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 3, 6, 2, 4, lt41, lt21, lt44, lt42, lt45, lt0, a, b, boolFalse c, boolFalse d⟩)))
  have c474 : v4 → (¬ v7) → (¬ v61) → (¬ v126) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 1, 2, 4, 5, lt32, lt6, lt70, lt45, lt3, lt51, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c475 : v12 → (¬ v13) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 4, 6, 9, lt31, lt20, lt71, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c476 : (¬ v60) → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨2, 3, 12, 13, 14, 15, lt14, lt20, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c477 : v1 → v32 → (¬ v7) → (¬ v63) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 1, 3, 2, 4, lt32, lt41, lt56, lt70, lt45, lt0, a, b, boolFalse c, boolFalse d⟩)))
  have c478 : v165 → v200 → (¬ v184) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 6, 9, 10, 11, lt51, lt22, lt28, lt52, lt60, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c479 : v1 → v29 → v89 → False := fun a b c => hn (.inl ⟨0, 1, 3, 4, 8, lt32, lt41, lt11, lt36, a, b, c⟩)
  have c480 : v54 → v105 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 3, 6, 5, 8, lt14, lt21, lt68, lt48, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c481 : v75 → v199 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 9, 5, 8, lt62, lt22, lt54, lt48, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c482 : v60 → (¬ v62) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 4, 6, 9, lt14, lt20, lt45, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c483 : (¬ v16) → (¬ v191) → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 7, 8, 11, 13, lt80, lt44, lt19, lt16, lt38, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c484 : v75 → v199 → (¬ v79) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 9, 7, 8, lt62, lt22, lt54, lt43, lt19, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c485 : v136 → v204 → (¬ v127) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 6, 10, 5, 7, lt40, lt25, lt2, lt3, lt18, lt65, a, b, boolFalse c, boolFalse d⟩)))
  have c486 : v39 → (¬ v25) → (¬ v75) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 4, 2, 6, 9, lt33, lt12, lt42, lt62, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c487 : (¬ v257) → False := fun a => a f8.2
  have c488 : v191 → False := fun a => Bool.noConfusion (f0.symm.trans a)
  have c489 : (¬ v75) → v85 → (¬ v200) → False := packet1A (hp 2 6 9 12 lt62 lt22 lt28)
  have c490 : (¬ v53) → v54 → (¬ v95) → False := packet2A (hp 2 3 5 6 lt14 lt17 lt51)
  have c491 : v5 → (¬ v11) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 3, 6, 9, lt32, lt69, lt31, lt21, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c492 : v164 → (¬ v155) → (¬ v247) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 12, 9, 13, 14, lt12, lt29, lt34, lt77, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c493 : v61 → v128 → v178 → False := fun a b c => hn (.inl ⟨2, 4, 5, 8, 11, lt45, lt3, lt49, lt16, a, b, c⟩)
  have c494 : v187 → (¬ v188) → v256 → False := packet2B (hp 5 11 12 13 lt4 lt5 lt8)
  have c495 : v93 → v163 → (¬ v109) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 12, 7, 8, lt11, lt12, lt8, lt56, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c496 : v26 → v81 → v221 → False := fun a b c => hn (.inl ⟨1, 2, 7, 10, 11, lt42, lt43, lt1, lt60, a, b, c⟩)
  have c497 : v177 → v229 → v251 → False := fun a b c => hn (.inl ⟨5, 8, 10, 11, 15, lt49, lt37, lt60, lt63, a, b, c⟩)
  have c498 : v232 → (¬ v233) → v256 → False := packet2B (hp 8 11 12 13 lt16 lt5 lt8)
  have c499 : v17 → (¬ v1) → (¬ v32) → (¬ v110) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 3, 7, lt80, lt22, lt32, lt41, lt56, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c500 : v124 → (¬ v87) → (¬ v137) → (¬ v208) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 6, 11, lt20, lt8, lt11, lt40, lt68, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c501 : v142 → v219 → v244 → False := fun a b c => hn (.inl ⟨4, 7, 9, 12, 13, lt0, lt27, lt28, lt8, a, b, c⟩)
  have c502 : v221 → v250 → v257 → False := fun a b c => hn (.inl ⟨7, 10, 11, 13, 14, lt1, lt60, lt38, lt9, a, b, c⟩)
  have c503 : v106 → v209 → (¬ v111) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 7, 10, lt21, lt7, lt8, lt56, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c504 : v129 → v183 → (¬ v149) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 5, 9, 8, 11, lt3, lt55, lt28, lt36, lt16, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c505 : v103 → v199 → (¬ v89) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 6, 9, 4, 8, lt21, lt22, lt54, lt11, lt36, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c506 : v127 → v174 → v226 → False := fun a b c => hn (.inl ⟨4, 5, 7, 12, 13, lt3, lt18, lt65, lt8, a, b, c⟩)
  have c507 : v69 → v173 → v221 → False := fun a b c => hn (.inl ⟨2, 5, 7, 10, 11, lt48, lt18, lt1, lt60, a, b, c⟩)
  have c508 : v12 → (¬ v0) → (¬ v28) → (¬ v85) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 2, 9, lt31, lt20, lt32, lt42, lt67, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c509 : v114 → v232 → v256 → False := fun a b c => hn (.inl ⟨3, 8, 11, 12, 13, lt15, lt16, lt5, lt8, a, b, c⟩)
  have c510 : (¬ v103) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨3, 6, 9, 10, 12, 15, lt21, lt22, lt23, lt2, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c511 : (¬ v22) → (¬ v53) → (¬ v95) → (¬ v170) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 6, 15, lt42, lt14, lt17, lt51, lt66, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c512 : v67 → v163 → (¬ v81) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 4, 12, 7, 10, lt45, lt12, lt8, lt43, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c513 : v138 → v209 → (¬ v143) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 6, 12, 7, 10, lt40, lt7, lt8, lt0, lt1, lt24, a, b, boolFalse c, boolFalse d⟩)))
  have c514 : v16 → (¬ v0) → (¬ v22) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 7, 6, 1, 2, 3, lt80, lt44, lt32, lt42, lt14, lt56, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c515 : v1 → v30 → (¬ v7) → (¬ v61) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 5, 1, 3, 2, 4, lt32, lt41, lt17, lt70, lt45, lt3, a, b, boolFalse c, boolFalse d⟩)))
  have c516 : v43 → v199 → (¬ v22) → (¬ v59) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 11, 6, 9, 2, 3, lt6, lt22, lt54, lt42, lt14, lt84, a, b, boolFalse c, boolFalse d⟩)))
  have c517 : v124 → (¬ v88) → (¬ v143) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 7, 10, lt20, lt8, lt11, lt0, lt1, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c518 : (¬ v1) → (¬ v31) → (¬ v106) → (¬ v210) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 6, 12, 15, lt32, lt41, lt21, lt7, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c519 : v80 → v219 → (¬ v66) → (¬ v161) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 7, 9, 4, 11, lt43, lt27, lt28, lt45, lt58, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c520 : v43 → (¬ v22) → (¬ v55) → (¬ v110) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 3, 7, lt6, lt22, lt42, lt14, lt56, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c521 : v76 → v203 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 10, 5, 8, lt62, lt25, lt60, lt48, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c522 : v62 → (¬ v63) → v134 → False := packet2B (hp 2 4 6 7 lt45 lt40 lt44)
  have c523 : v60 → (¬ v75) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 6, 9, 10, lt14, lt20, lt62, lt22, lt23, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c524 : v53 → v97 → v178 → False := fun a b c => hn (.inl ⟨2, 3, 5, 8, 11, lt14, lt17, lt49, lt16, a, b, c⟩)
  have c525 : v90 → v154 → (¬ v113) → (¬ v230) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 8, 10, lt11, lt34, lt28, lt15, lt37, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c526 : v107 → (¬ v118) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 9, 12, 13, lt21, lt74, lt47, lt28, lt8, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c527 : (¬ v197) → (¬ v235) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨6, 8, 12, 13, 14, 15, lt50, lt53, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c528 : (¬ v9) → (¬ v87) → (¬ v135) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 4, 6, 9, 15, lt31, lt11, lt40, lt22, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c529 : v1 → v30 → v97 → False := fun a b c => hn (.inl ⟨0, 1, 3, 5, 8, lt32, lt41, lt17, lt49, a, b, c⟩)
  have c530 : (¬ v75) → (¬ v200) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨2, 6, 9, 12, 13, 14, lt62, lt22, lt28, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c531 : v140 → (¬ v152) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 6, 9, 10, 12, lt40, lt66, lt34, lt23, lt2, lt29, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c532 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v90) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 9, lt32, lt42, lt14, lt11, lt34, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c533 : v11 → (¬ v0) → (¬ v23) → (¬ v62) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 3, 1, 2, 4, lt31, lt21, lt32, lt42, lt45, lt40, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c534 : v211 → (¬ v200) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 14, 9, 12, 13, lt74, lt10, lt22, lt28, lt8, lt85, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c535 : v225 → v257 → v261 → False := fun a b c => hn (.inl ⟨7, 11, 13, 14, 15, lt72, lt38, lt9, lt10, a, b, c⟩)
  have c536 : v63 → v146 → v227 → False := fun a b c => hn (.inl ⟨2, 4, 7, 13, 14, lt45, lt0, lt30, lt9, a, b, c⟩)
  have c537 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v108) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 15, lt32, lt42, lt14, lt21, lt66, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c538 : v41 → (¬ v23) → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 5, 2, 4, 7, lt46, lt52, lt42, lt45, lt0, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c539 : v49 → (¬ v22) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 3, 6, lt64, lt28, lt42, lt14, lt21, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c540 : v43 → (¬ v24) → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 5, 7, lt6, lt22, lt42, lt48, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c541 : v147 → v228 → v237 → False := fun a b c => hn (.inl ⟨4, 8, 9, 10, 11, lt36, lt79, lt23, lt60, a, b, c⟩)
  have c542 : v82 → v230 → v252 → False := fun a b c => hn (.inl ⟨2, 8, 10, 12, 13, lt59, lt37, lt2, lt8, a, b, c⟩)
  have c543 : (¬ v193) → v194 → (¬ v207) → False := packet3A (hp 6 7 11 12 lt44 lt72 lt5)
  have c544 : v80 → v219 → v244 → False := fun a b c => hn (.inl ⟨2, 7, 9, 12, 13, lt43, lt27, lt28, lt8, a, b, c⟩)
  have c545 : v20 → (¬ v16) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 6, 7, 8, lt81, lt28, lt80, lt44, lt19, lt53, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c546 : (¬ v43) → (¬ v200) → (¬ v244) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 9, 12, 13, 14, lt6, lt22, lt28, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c547 : v0 → v24 → v73 → False := fun a b c => hn (.inl ⟨0, 1, 2, 5, 11, lt32, lt42, lt48, lt4, a, b, c⟩)
  have c548 : v103 → v199 → (¬ v109) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 6, 9, 7, 8, lt21, lt22, lt54, lt56, lt19, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c549 : v98 → v183 → (¬ v113) → (¬ v230) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 5, 9, 8, 10, lt17, lt55, lt28, lt15, lt37, lt2, a, b, boolFalse c, boolFalse d⟩)))
  have c550 : v20 → (¬ v2) → (¬ v36) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 4, 6, lt81, lt28, lt32, lt33, lt40, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c551 : (¬ v29) → (¬ v87) → (¬ v135) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 4, 6, 9, 15, lt41, lt11, lt40, lt22, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c552 : v165 → (¬ v182) → v199 → False := packet1B (hp 5 6 9 11 lt51 lt22 lt54)
  have c553 : v69 → (¬ v79) → v171 → False := packet1B (hp 2 5 7 8 lt48 lt18 lt19)
  have c554 : v23 → v61 → v128 → False := fun a b c => hn (.inl ⟨1, 2, 4, 5, 8, lt42, lt45, lt3, lt49, a, b, c⟩)
  have c555 : v108 → (¬ v110) → (¬ v217) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 7, 9, 10, lt21, lt66, lt56, lt27, lt23, lt26, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c556 : v158 → (¬ v134) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 10, 6, 7, 8, lt75, lt2, lt40, lt44, lt19, lt53, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c557 : v90 → v154 → (¬ v100) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 5, 11, lt11, lt34, lt28, lt17, lt4, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c558 : v90 → v155 → (¬ v109) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 9, 7, 8, lt11, lt34, lt77, lt56, lt19, lt57, a, b, boolFalse c, boolFalse d⟩)))
  have c559 : (¬ v11) → (¬ v103) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 6, 9, 10, 12, lt31, lt21, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c560 : v165 → v198 → v237 → False := fun a b c => hn (.inl ⟨5, 6, 9, 10, 11, lt51, lt22, lt23, lt60, a, b, c⟩)
  have c561 : (¬ v198) → v200 → (¬ v204) → False := packet3A (hp 6 9 10 12 lt22 lt23 lt2)
  have c562 : (¬ v22) → (¬ v53) → (¬ v95) → (¬ v169) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 6, 14, lt42, lt14, lt17, lt51, lt74, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c563 : v107 → (¬ v96) → (¬ v175) → (¬ v227) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 5, 7, 13, lt21, lt74, lt17, lt18, lt30, lt9, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c564 : (¬ v244) → v247 → (¬ v258) → False := packet1A (hp 9 12 13 14 lt28 lt8 lt9)
  have c565 : v148 → v230 → v252 → False := fun a b c => hn (.inl ⟨4, 8, 10, 12, 13, lt36, lt37, lt2, lt8, a, b, c⟩)
  have c566 : v111 → v223 → v255 → False := fun a b c => hn (.inl ⟨3, 7, 10, 13, 14, lt56, lt1, lt24, lt9, a, b, c⟩)
  have c567 : v127 → v175 → v227 → False := fun a b c => hn (.inl ⟨4, 5, 7, 13, 14, lt3, lt18, lt30, lt9, a, b, c⟩)
  have c568 : (¬ v87) → (¬ v135) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 6, 9, 10, 12, lt11, lt40, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c569 : (¬ v22) → (¬ v57) → (¬ v117) → (¬ v243) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 9, 11, 15, lt42, lt14, lt47, lt54, lt63, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c570 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v94) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 15, lt32, lt42, lt14, lt11, lt35, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c571 : (¬ v198) → (¬ v238) → (¬ v252) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨6, 9, 10, 12, 13, 14, lt22, lt23, lt2, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c572 : v0 → v27 → v83 → False := fun a b c => hn (.inl ⟨0, 1, 2, 8, 11, lt32, lt42, lt59, lt16, a, b, c⟩)
  have c573 : v111 → v222 → v252 → False := fun a b c => hn (.inl ⟨3, 7, 10, 12, 13, lt56, lt1, lt2, lt8, a, b, c⟩)
  have c574 : (¬ v85) → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨2, 9, 12, 13, 14, 15, lt67, lt28, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c575 : v87 → v138 → v209 → False := fun a b c => hn (.inl ⟨3, 4, 6, 12, 13, lt11, lt40, lt7, lt8, a, b, c⟩)
  have c576 : v5 → (¬ v13) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 4, 6, 9, lt32, lt69, lt71, lt40, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c577 : (¬ v135) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨4, 6, 9, 10, 12, 15, lt40, lt22, lt23, lt2, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c578 : v103 → v200 → (¬ v86) → (¬ v132) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 9, 4, 5, lt21, lt22, lt28, lt11, lt3, lt83, a, b, boolFalse c, boolFalse d⟩)))
  have c579 : v0 → v25 → v74 → False := fun a b c => hn (.inl ⟨0, 1, 2, 6, 7, lt32, lt42, lt62, lt44, a, b, c⟩)
  have c580 : (¬ v121) → (¬ v252) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨3, 10, 12, 13, 14, 15, lt39, lt2, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c581 : v49 → (¬ v29) → (¬ v87) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 4, 6, lt64, lt28, lt41, lt11, lt40, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c582 : v61 → v127 → v171 → False := fun a b c => hn (.inl ⟨2, 4, 5, 7, 8, lt45, lt3, lt18, lt19, a, b, c⟩)
  have c583 : v19 → (¬ v6) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 6, 2, 3, 4, lt80, lt7, lt70, lt14, lt11, lt12, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c584 : v163 → (¬ v135) → (¬ v198) → (¬ v239) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 6, 9, 10, lt12, lt8, lt40, lt22, lt23, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c585 : (¬ v0) → (¬ v22) → (¬ v60) → (¬ v125) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 12, 15, lt32, lt42, lt14, lt20, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c586 : (¬ v116) → v118 → (¬ v238) → False := packet2A (hp 3 9 10 12 lt47 lt23 lt2)
  have c587 : v4 → (¬ v6) → (¬ v52) → (¬ v87) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 1, 2, 3, 4, lt32, lt6, lt70, lt14, lt11, lt40, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c588 : v38 → (¬ v24) → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 4, 2, 5, 7, lt33, lt34, lt42, lt48, lt18, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c589 : v229 → v250 → v257 → False := fun a b c => hn (.inl ⟨8, 10, 11, 13, 14, lt37, lt60, lt38, lt9, a, b, c⟩)
  have c590 : v43 → v198 → (¬ v32) → (¬ v111) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 3, 7, lt6, lt22, lt23, lt41, lt56, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c591 : v6 → v52 → v89 → False := fun a b c => hn (.inl ⟨0, 2, 3, 4, 8, lt70, lt14, lt11, lt36, a, b, c⟩)
  have c592 : v94 → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 4, 6, 9, 12, lt11, lt35, lt21, lt22, lt28, lt29, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c593 : v85 → (¬ v74) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 9, 6, 7, 8, lt67, lt28, lt62, lt44, lt19, lt53, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c594 : v70 → v180 → v236 → False := fun a b c => hn (.inl ⟨2, 5, 8, 13, 14, lt48, lt49, lt57, lt9, a, b, c⟩)
  have c595 : v43 → (¬ v22) → (¬ v53) → (¬ v98) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 3, 5, lt6, lt22, lt42, lt14, lt17, lt55, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c596 : v165 → v201 → v247 → False := fun a b c => hn (.inl ⟨5, 6, 9, 13, 14, lt51, lt22, lt77, lt9, a, b, c⟩)
  have c597 : (¬ v22) → (¬ v53) → (¬ v96) → (¬ v172) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 7, 9, lt42, lt14, lt17, lt18, lt27, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c598 : v124 → (¬ v87) → (¬ v135) → (¬ v201) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 6, 9, lt20, lt8, lt11, lt40, lt22, lt77, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c599 : v20 → (¬ v9) → (¬ v87) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 3, 4, 6, lt81, lt28, lt31, lt11, lt40, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c600 : v148 → v229 → v251 → False := fun a b c => hn (.inl ⟨4, 8, 10, 11, 15, lt36, lt37, lt60, lt63, a, b, c⟩)
  have c601 : v61 → v133 → v190 → False := fun a b c => hn (.inl ⟨2, 4, 5, 13, 14, lt45, lt3, lt82, lt9, a, b, c⟩)
  have c602 : v240 → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨9, 15, 10, 12, 13, 14, lt23, lt26, lt28, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c603 : v176 → v228 → v237 → False := fun a b c => hn (.inl ⟨5, 8, 9, 10, 11, lt49, lt79, lt23, lt60, a, b, c⟩)
  have c604 : v65 → v152 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 4, 9, 5, 7, lt45, lt34, lt23, lt48, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c605 : v110 → v219 → (¬ v100) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 7, 9, 5, 11, lt56, lt27, lt28, lt17, lt4, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c606 : (¬ v22) → (¬ v54) → (¬ v107) → (¬ v211) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 14, 15, lt42, lt14, lt21, lt74, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c607 : v64 → v148 → v229 → False := fun a b c => hn (.inl ⟨2, 4, 8, 10, 11, lt45, lt36, lt37, lt60, a, b, c⟩)
  have c608 : (¬ v23) → (¬ v62) → (¬ v139) → (¬ v211) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 4, 6, 14, 15, lt42, lt45, lt40, lt74, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c609 : v5 → (¬ v6) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 3, 4, lt32, lt69, lt70, lt14, lt11, lt12, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c610 : v0 → v23 → v61 → False := fun a b c => hn (.inl ⟨0, 1, 2, 4, 5, lt32, lt42, lt45, lt3, a, b, c⟩)
  have c611 : (¬ v22) → (¬ v52) → (¬ v88) → (¬ v142) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 7, 9, lt42, lt14, lt11, lt0, lt27, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c612 : v34 → (¬ v25) → (¬ v75) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 3, 2, 6, 9, lt41, lt20, lt42, lt62, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c613 : (¬ v1) → (¬ v29) → (¬ v87) → (¬ v139) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 4, 6, 14, lt32, lt41, lt11, lt40, lt74, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c614 : v172 → v217 → v237 → False := fun a b c => hn (.inl ⟨5, 7, 9, 10, 11, lt18, lt27, lt23, lt60, a, b, c⟩)
  have c615 : v135 → v199 → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 6, 9, 5, 8, lt40, lt22, lt54, lt3, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c616 : v96 → v174 → v226 → False := fun a b c => hn (.inl ⟨3, 5, 7, 12, 13, lt17, lt18, lt65, lt8, a, b, c⟩)
  have c617 : v51 → (¬ v25) → (¬ v76) → (¬ v205) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 2, 6, 10, lt69, lt8, lt42, lt62, lt25, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c618 : v62 → v137 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 4, 6, 5, 8, lt45, lt40, lt68, lt48, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c619 : v57 → v116 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 9, 5, 7, lt14, lt47, lt23, lt48, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c620 : (¬ v1) → (¬ v31) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 6, 9, 12, lt32, lt41, lt21, lt22, lt28, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c621 : v106 → (¬ v98) → (¬ v181) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 6, 5, 9, 10, lt21, lt7, lt17, lt55, lt23, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c622 : v91 → v159 → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 10, 5, 7, lt11, lt75, lt24, lt17, lt18, lt30, a, b, boolFalse c, boolFalse d⟩)))
  have c623 : v124 → (¬ v87) → (¬ v136) → (¬ v205) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 6, 10, lt20, lt8, lt11, lt40, lt25, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c624 : v165 → v198 → v238 → False := fun a b c => hn (.inl ⟨5, 6, 9, 10, 12, lt51, lt22, lt23, lt2, a, b, c⟩)
  have c625 : v4 → v43 → v199 → False := fun a b c => hn (.inl ⟨0, 1, 6, 9, 11, lt32, lt6, lt22, lt54, a, b, c⟩)
  have c626 : v19 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 6, 1, 2, 3, lt80, lt7, lt32, lt42, lt14, lt20, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c627 : v124 → (¬ v102) → (¬ v191) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 6, 7, 8, lt20, lt8, lt21, lt44, lt19, lt57, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c628 : v31 → v102 → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 3, 6, 2, 5, lt41, lt21, lt44, lt42, lt48, lt18, a, b, boolFalse c, boolFalse d⟩)))
  have c629 : v10 → v96 → v171 → False := fun a b c => hn (.inl ⟨0, 3, 5, 7, 8, lt31, lt17, lt18, lt19, a, b, c⟩)
  have c630 : (¬ v43) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 9, 10, 12, 15, lt6, lt22, lt23, lt2, lt29, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c631 : (¬ v22) → (¬ v52) → (¬ v86) → (¬ v126) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 5, 6, lt42, lt14, lt11, lt3, lt51, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c632 : v233 → v257 → v261 → False := fun a b c => hn (.inl ⟨8, 11, 13, 14, 15, lt16, lt38, lt9, lt10, a, b, c⟩)
  have c633 : (¬ v90) → v93 → (¬ v118) → False := packet3A (hp 3 4 9 12 lt11 lt34 lt28)
  have c634 : v128 → v179 → v235 → False := fun a b c => hn (.inl ⟨4, 5, 8, 12, 13, lt3, lt49, lt53, lt8, a, b, c⟩)
  have c635 : v17 → (¬ v9) → (¬ v88) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 3, 4, 7, lt80, lt22, lt31, lt11, lt0, lt27, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c636 : v20 → (¬ v1) → (¬ v31) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 3, 6, lt81, lt28, lt32, lt41, lt21, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c637 : v56 → (¬ v79) → v109 → False := packet0B (hp 2 3 7 8 lt14 lt56 lt19)
  have c638 : (¬ v31) → v33 → (¬ v43) → False := packet3A (hp 1 3 6 9 lt41 lt21 lt22)
  have c639 : v7 → v62 → (¬ v10) → (¬ v95) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 6, 2, 4, 3, 5, lt70, lt45, lt40, lt31, lt17, lt51, a, b, boolFalse c, boolFalse d⟩)))
  have c640 : (¬ v22) → (¬ v53) → (¬ v95) → (¬ v168) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 6, 12, lt42, lt14, lt17, lt51, lt7, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c641 : v52 → v91 → v157 → False := fun a b c => hn (.inl ⟨2, 3, 4, 10, 11, lt14, lt11, lt75, lt60, a, b, c⟩)
  have c642 : (¬ v193) → v195 → (¬ v208) → False := packet3A (hp 6 7 11 13 lt44 lt72 lt38)
  have c643 : v90 → v152 → (¬ v96) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 4, 9, 5, 7, lt11, lt34, lt23, lt17, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c644 : (¬ v1) → v2 → (¬ v29) → False := packet2A (hp 0 1 3 4 lt32 lt41 lt11)
  have c645 : v118 → (¬ v87) → (¬ v136) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 9, 4, 6, 10, lt47, lt28, lt11, lt40, lt25, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c646 : v0 → v24 → v70 → False := fun a b c => hn (.inl ⟨0, 1, 2, 5, 8, lt32, lt42, lt48, lt49, a, b, c⟩)
  have c647 : v43 → (¬ v23) → (¬ v61) → (¬ v129) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 4, 5, lt6, lt22, lt42, lt45, lt3, lt55, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c648 : (¬ v0) → (¬ v22) → (¬ v58) → (¬ v123) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 10, 15, lt32, lt42, lt14, lt39, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c649 : (¬ v1) → (¬ v29) → (¬ v91) → (¬ v160) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 4, 10, 15, lt32, lt41, lt11, lt75, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c650 : v1 → v29 → v92 → False := fun a b c => hn (.inl ⟨0, 1, 3, 4, 11, lt32, lt41, lt11, lt58, a, b, c⟩)
  have c651 : (¬ v22) → v29 → (¬ v52) → False := packet1A (hp 1 2 3 4 lt42 lt14 lt11)
  have c652 : v54 → v104 → (¬ v70) → (¬ v177) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 6, 5, 8, lt14, lt21, lt25, lt48, lt49, lt37, a, b, boolFalse c, boolFalse d⟩)))
  have c653 : v60 → (¬ v69) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 5, 7, 10, lt14, lt20, lt48, lt18, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c654 : (¬ v228) → False := fun a => a f3
  have c655 : (¬ v256) → v257 → (¬ v258) → False := packet1A (hp 11 12 13 14 lt5 lt8 lt9)
  have c656 : (¬ v48) → v49 → (¬ v241) → False := packet2A (hp 1 9 11 12 lt64 lt54 lt5)
  have c657 : v210 → (¬ v195) → (¬ v227) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 12, 7, 13, 14, lt7, lt29, lt44, lt30, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c658 : v127 → v172 → v218 → False := fun a b c => hn (.inl ⟨4, 5, 7, 9, 11, lt3, lt18, lt27, lt54, a, b, c⟩)
  have c659 : (¬ v13) → v14 → (¬ v135) → False := packet2A (hp 0 4 6 9 lt71 lt40 lt22)
  have c660 : v97 → v177 → v229 → False := fun a b c => hn (.inl ⟨3, 5, 8, 10, 11, lt17, lt49, lt37, lt60, a, b, c⟩)
  have c661 : v57 → v116 → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 9, 4, 7, lt14, lt47, lt23, lt45, lt0, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c662 : v6 → v53 → v97 → False := fun a b c => hn (.inl ⟨0, 2, 3, 5, 8, lt70, lt14, lt17, lt49, a, b, c⟩)
  have c663 : v49 → (¬ v32) → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 7, 10, lt64, lt28, lt41, lt56, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c664 : v128 → v180 → v236 → False := fun a b c => hn (.inl ⟨4, 5, 8, 13, 14, lt3, lt49, lt57, lt9, a, b, c⟩)
  have c665 : v21 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 1, 2, 3, lt13, lt2, lt32, lt42, lt14, lt20, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c666 : v124 → (¬ v86) → (¬ v127) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 5, 7, lt20, lt8, lt11, lt3, lt18, lt30, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c667 : v98 → v183 → (¬ v92) → (¬ v161) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 5, 9, 4, 11, lt17, lt55, lt28, lt11, lt58, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c668 : v90 → v154 → (¬ v114) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 8, 11, lt11, lt34, lt28, lt15, lt16, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c669 : v104 → v204 → (¬ v88) → (¬ v145) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 10, 4, 7, lt21, lt25, lt2, lt11, lt0, lt65, a, b, boolFalse c, boolFalse d⟩)))
  have c670 : v140 → (¬ v163) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 6, 12, 13, 14, lt40, lt66, lt12, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c671 : (¬ v13) → (¬ v135) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 9, 10, 12, lt71, lt40, lt22, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c672 : v51 → (¬ v47) → (¬ v237) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 9, 10, 11, lt69, lt8, lt64, lt23, lt60, lt38, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c673 : (¬ v34) → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 12, 13, 14, 15, lt41, lt20, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c674 : v96 → v173 → v221 → False := fun a b c => hn (.inl ⟨3, 5, 7, 10, 11, lt17, lt18, lt1, lt60, a, b, c⟩)
  have c675 : v51 → (¬ v32) → (¬ v111) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 7, 10, lt69, lt8, lt41, lt56, lt1, lt24, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c676 : v1 → v30 → v100 → False := fun a b c => hn (.inl ⟨0, 1, 3, 5, 11, lt32, lt41, lt17, lt4, a, b, c⟩)
  have c677 : (¬ v22) → (¬ v54) → (¬ v103) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 9, 15, lt42, lt14, lt21, lt22, lt61, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c678 : (¬ v86) → (¬ v127) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 5, 7, 10, 12, lt11, lt3, lt18, lt1, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c679 : v90 → v154 → (¬ v96) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 5, 7, lt11, lt34, lt28, lt17, lt18, lt65, a, b, boolFalse c, boolFalse d⟩)))
  have c680 : (¬ v103) → v106 → (¬ v200) → False := packet2A (hp 3 6 9 12 lt21 lt22 lt28)
  have c681 : v59 → (¬ v66) → v92 → False := packet0B (hp 2 3 4 11 lt14 lt11 lt58)
  have c682 : v258 → False := f4
  have c683 : (¬ v96) → v110 → (¬ v172) → False := packet1A (hp 3 5 7 9 lt17 lt18 lt27)
  have c684 : v47 → (¬ v22) → (¬ v55) → (¬ v111) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 2, 3, 7, lt64, lt23, lt42, lt14, lt56, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c685 : v106 → v209 → (¬ v86) → (¬ v133) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 4, 5, lt21, lt7, lt8, lt11, lt3, lt82, a, b, boolFalse c, boolFalse d⟩)))
  have c686 : v81 → v223 → v255 → False := fun a b c => hn (.inl ⟨2, 7, 10, 13, 14, lt43, lt1, lt24, lt9, a, b, c⟩)
  have c687 : v156 → (¬ v163) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 9, 12, 13, 14, lt34, lt61, lt12, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c688 : v126 → v165 → v199 → False := fun a b c => hn (.inl ⟨4, 5, 6, 9, 11, lt3, lt51, lt22, lt54, a, b, c⟩)
  have c689 : v80 → v219 → (¬ v73) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 7, 9, 5, 11, lt43, lt27, lt28, lt48, lt4, lt5, a, b, boolFalse c, boolFalse d⟩)))
  have c690 : v48 → (¬ v29) → (¬ v89) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 9, 3, 4, 8, lt64, lt54, lt41, lt11, lt36, lt16, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c691 : v52 → (¬ v64) → v89 → False := packet1B (hp 2 3 4 8 lt14 lt11 lt36)
  have c692 : v199 → (¬ v191) → (¬ v213) → (¬ v229) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 11, 9, 7, 8, 10, lt22, lt54, lt44, lt19, lt37, lt60, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c693 : v42 → (¬ v22) → (¬ v52) → (¬ v88) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 7, 6, 2, 3, 4, lt6, lt44, lt42, lt14, lt11, lt0, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c694 : (¬ v4) → (¬ v46) → (¬ v209) → (¬ v258) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 12, 13, 14, lt32, lt6, lt7, lt8, lt9, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c695 : v32 → v109 → (¬ v23) → (¬ v64) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 3, 7, 2, 4, lt41, lt56, lt19, lt42, lt45, lt36, a, b, boolFalse c, boolFalse d⟩)))
  have c696 : v149 → v233 → v257 → False := fun a b c => hn (.inl ⟨4, 8, 11, 13, 14, lt36, lt16, lt38, lt9, a, b, c⟩)
  have c697 : v128 → v177 → v229 → False := fun a b c => hn (.inl ⟨4, 5, 8, 10, 11, lt3, lt49, lt37, lt60, a, b, c⟩)
  have c698 : v128 → (¬ v141) → v171 → False := packet0B (hp 4 5 7 8 lt3 lt18 lt19)
  have c699 : v52 → v89 → v148 → False := fun a b c => hn (.inl ⟨2, 3, 4, 8, 10, lt14, lt11, lt36, lt37, a, b, c⟩)
  have c700 : v228 → v238 → v252 → False := fun a b c => hn (.inl ⟨8, 9, 10, 12, 13, lt79, lt23, lt2, lt8, a, b, c⟩)
  have c701 : v20 → (¬ v8) → (¬ v77) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 2, 6, 11, lt81, lt28, lt70, lt62, lt68, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c702 : v230 → v252 → v259 → False := fun a b c => hn (.inl ⟨8, 10, 12, 13, 15, lt37, lt2, lt8, lt85, a, b, c⟩)
  have c703 : v19 → (¬ v1) → (¬ v30) → (¬ v101) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 6, 1, 3, 5, lt80, lt7, lt32, lt41, lt17, lt83, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c704 : v51 → (¬ v31) → (¬ v103) → (¬ v201) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 6, 9, lt69, lt8, lt41, lt21, lt22, lt77, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c705 : (¬ v203) → v205 → (¬ v208) → False := packet3A (hp 6 10 11 13 lt25 lt60 lt38)
  have c706 : (¬ v12) → (¬ v124) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 12, 13, 14, 15, lt31, lt20, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c707 : v165 → v200 → v244 → False := fun a b c => hn (.inl ⟨5, 6, 9, 12, 13, lt51, lt22, lt28, lt8, a, b, c⟩)
  have c708 : v58 → v121 → (¬ v69) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 10, 5, 7, lt14, lt39, lt2, lt48, lt18, lt65, a, b, boolFalse c, boolFalse d⟩)))
  have c709 : (¬ v11) → (¬ v103) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 6, 9, 10, 15, lt31, lt21, lt22, lt23, lt26, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c710 : v178 → v233 → v257 → False := fun a b c => hn (.inl ⟨5, 8, 11, 13, 14, lt49, lt16, lt38, lt9, a, b, c⟩)
  have c711 : v61 → v132 → v189 → False := fun a b c => hn (.inl ⟨2, 4, 5, 12, 13, lt45, lt3, lt83, lt8, a, b, c⟩)
  have c712 : v136 → (¬ v127) → (¬ v172) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 10, 6, 5, 7, 9, lt40, lt25, lt3, lt18, lt27, lt23, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c713 : v47 → (¬ v29) → (¬ v88) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 3, 4, 7, lt64, lt23, lt41, lt11, lt0, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c714 : (¬ v135) → v154 → (¬ v200) → False := packet1A (hp 4 6 9 12 lt40 lt22 lt28)
  have c715 : (¬ v214) → v215 → (¬ v224) → False := packet3A (hp 7 8 11 12 lt19 lt16 lt5)
  have c716 : v47 → (¬ v24) → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 2, 5, 7, lt64, lt23, lt42, lt48, lt18, lt1, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c717 : (¬ v2) → (¬ v38) → (¬ v152) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 4, 9, 10, 12, lt32, lt33, lt34, lt23, lt2, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c718 : v2 → v37 → (¬ v6) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 1, 4, 2, 3, lt32, lt33, lt0, lt70, lt14, lt56, a, b, boolFalse c, boolFalse d⟩)))
  have c719 : v55 → v112 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 3, 7, 5, 8, lt14, lt56, lt72, lt48, lt49, lt16, a, b, boolFalse c, boolFalse d⟩)))
  have c720 : v135 → v198 → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 10, 6, 9, 5, 7, lt40, lt22, lt23, lt3, lt18, lt1, a, b, boolFalse c, boolFalse d⟩)))
  have c721 : v170 → (¬ v189) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 15, 6, 12, 13, 14, lt51, lt66, lt83, lt8, lt9, lt10, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c722 : v154 → (¬ v134) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 9, 6, 7, 8, lt34, lt28, lt40, lt44, lt19, lt53, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c723 : v24 → v70 → v178 → False := fun a b c => hn (.inl ⟨1, 2, 5, 8, 11, lt42, lt48, lt49, lt16, a, b, c⟩)
  have c724 : (¬ v194) → (¬ v226) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 12, 13, 14, 15, lt44, lt65, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c725 : v152 → (¬ v134) → (¬ v191) → (¬ v213) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 10, 9, 6, 7, 8, lt34, lt23, lt40, lt44, lt19, lt37, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c726 : v96 → v171 → v213 → False := fun a b c => hn (.inl ⟨3, 5, 7, 8, 10, lt17, lt18, lt19, lt37, a, b, c⟩)
  have c727 : v12 → (¬ v0) → (¬ v25) → (¬ v78) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 2, 6, lt31, lt20, lt32, lt42, lt62, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c728 : v138 → (¬ v127) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 6, 5, 7, 10, lt40, lt7, lt3, lt18, lt1, lt2, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c729 : v90 → v154 → (¬ v97) → (¬ v179) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 5, 8, lt11, lt34, lt28, lt17, lt49, lt53, a, b, boolFalse c, boolFalse d⟩)))
  have c730 : v121 → (¬ v86) → (¬ v127) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 10, 4, 5, 7, lt39, lt2, lt11, lt3, lt18, lt65, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c731 : (¬ v200) → (¬ v244) → (¬ v258) → (¬ v261) → False := fun a b c d => hn (.inr (.inl ⟨6, 9, 12, 13, 14, 15, lt22, lt28, lt8, lt9, lt10, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c732 : v54 → v103 → v199 → False := fun a b c => hn (.inl ⟨2, 3, 6, 9, 11, lt14, lt21, lt22, lt54, a, b, c⟩)
  have c733 : v228 → v239 → v255 → False := fun a b c => hn (.inl ⟨8, 9, 10, 13, 14, lt79, lt23, lt24, lt9, a, b, c⟩)
  have c734 : v127 → v171 → v213 → False := fun a b c => hn (.inl ⟨4, 5, 7, 8, 10, lt3, lt18, lt19, lt37, a, b, c⟩)
  have c735 : v60 → (¬ v84) → (¬ v237) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 9, 10, 11, lt14, lt20, lt67, lt23, lt60, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c736 : v50 → (¬ v31) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 10, 3, 6, 9, lt76, lt2, lt41, lt21, lt22, lt28, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c737 : v55 → v110 → v218 → False := fun a b c => hn (.inl ⟨2, 3, 7, 9, 11, lt14, lt56, lt27, lt54, a, b, c⟩)
  have c738 : v43 → v198 → (¬ v30) → (¬ v99) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 3, 5, lt6, lt22, lt23, lt41, lt17, lt52, a, b, boolFalse c, boolFalse d⟩)))
  have c739 : v21 → (¬ v6) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 2, 3, 6, lt13, lt2, lt70, lt14, lt21, lt7, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c740 : v200 → (¬ v191) → (¬ v214) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 12, 9, 7, 8, 11, lt22, lt28, lt44, lt19, lt16, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c741 : v49 → (¬ v36) → (¬ v137) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 4, 6, 11, lt64, lt28, lt33, lt40, lt68, lt5, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have g0 : v199 := up1x0 c148
  have g1 : v219 := up1x0 c216
  have g2 : v165 := up1x0 c229
  have g3 : ¬ v68 := un3x0 c286 g2 g0
  have g4 : ¬ v22 := un1x0 c288
  have g5 : ¬ v243 := un3x2 c318 g2 g0
  have g6 : v167 := up3x1 c338 g2 g0
  have g7 : ¬ v212 := un1x0 c364
  have g8 : ¬ v214 := un1x0 c468
  have g9 : v257 := up1x0 c487
  have g10 : ¬ v191 := un1x0 c488
  have g11 : v182 := up3x1 c552 g2 g0
  have g12 : v228 := up1x0 c654
  have g13 : ¬ v258 := un1x0 c682
  have g14 : ¬ v126 := un3x0 c688 g2 g0
  have g15 : ¬ v95 := un3x0 c66 g2 g0
  have g16 : ¬ v196 := un3x1 c84 g10 g8
  have g17 : v171 := up4x2 c202 g2 g0 g8
  have g18 : ¬ v241 := un3x2 c208 g2 g0
  have g19 : ¬ v193 := un3x1 c248 g10 g8
  have g20 : ¬ v242 := un3x1 c356 g0 g9
  have g21 : ¬ v208 := un3x1 c414 g6 g9
  have g22 : ¬ v195 := un3x1 c642 g19 g21
  have g23 : v256 := up3x0 c655 g9 g13
  have g24 : v218 := up3x0 c173 g1 g18
  have g25 : ¬ v207 := un3x1 c274 g6 g23
  have g26 : ¬ v194 := un3x1 c543 g19 g25
  have g27 : ¬ v197 := un3x1 c25 g16 g25
  have c742 : (¬ v261) → (¬ v198) → (¬ v200) → (¬ v0) → (¬ v52) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v93 := up4x3 c462 a3 g4 a4
    have b1 : v238 := up4x3 c158 b0 a5 a1
    have b2 : v91 := up4x3 c285 a3 g4 a4
    have b3 : ¬ v158 := un4x1 c456 b2 a5 a2
    have b4 : ¬ v252 := un3x2 c700 g12 b1
    exact c215 b3 b4 g13 a0
  have c743 : (¬ v135) → v52 → (¬ v200) → (¬ v252) → (¬ v215) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v158 := up4x0 c215 a3 g13 a5
    have b1 : v134 := up4x1 c556 b0 g10 a4
    have b2 : v121 := up4x0 c580 a3 g13 a5
    have b3 : v87 := up4x1 c14 b2 a0 a2
    exact c198 a1 b3 b1
  have c744 : (¬ v135) → (¬ v261) → (¬ v200) → (¬ v216) → (¬ v103) → v52 → (¬ v198) → (¬ v215) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : v252 := fromNegation (fun z => c743 a0 a5 a2 z a7 a1)
    have b1 : ¬ v238 := un3x1 c700 g12 b0
    have b2 : ¬ v93 := un4x0 c158 a4 a6 b1
    have b3 : v87 := up4x0 c568 a0 a6 b1
    have b4 : v163 := up4x1 c2 b2 g13 a1
    have b5 : v134 := up4x1 c157 b4 g10 a3
    exact c198 a5 b3 b5
  have c745 : (¬ v103) → v58 → (¬ v200) → v127 → (¬ v261) → (¬ v198) → (¬ v60) → (¬ v69) → (¬ v0) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v125 := up4x3 c585 a8 g4 a6
    have b1 : v246 := up4x3 c228 b0 a0 a2
    have b2 : v124 := up4x1 c476 a6 g13 a4
    have b3 : v239 := up4x3 c6 b2 a0 a5
    have b4 : v227 := up4x2 c8 g1 b1 a4
    have b5 : ¬ v175 := un3x1 c567 a3 b4
    have b6 : ¬ v255 := un3x2 c733 g12 b3
    have b7 : v122 := up4x1 c197 b0 b6 a4
    exact c303 a1 b7 a7 b5
  have c746 : (¬ v103) → (¬ v261) → (¬ v200) → (¬ v0) → v209 → (¬ v198) → (¬ v238) → v221 → v57 → (¬ v172) → v128 → (¬ v62) → (¬ v118) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v121 := un3x1 c112 a12 a6
    have b1 : v58 := up4x2 c368 a3 g4 b0
    have b2 : v254 := up4x3 c510 a0 a5 a6
    have b3 : v11 := up4x0 c559 a0 a5 a6
    have b4 : v24 := up4x2 c279 b3 a3 g3
    have b5 : v23 := up4x2 c533 b3 a3 a11
    have b6 : ¬ v61 := un3x1 c554 b5 a10
    have b7 : v127 := up4x2 c220 a8 b6 a9
    have b8 : ¬ v69 := un3x1 c249 b4 g17
    have b9 : ¬ v173 := un3x1 c297 b7 a7
    have b10 : v60 := fromNegation (fun z => c745 a0 b1 a2 b7 a1 a5 z b8 a3)
    have b11 : v75 := up4x1 c523 b10 a5 a6
    have b12 : v222 := up4x3 c653 b10 b8 b9
    have b13 : ¬ v25 := un3x0 c221 b11 g0
    have b14 : v227 := up4x2 c355 b12 b2 a1
    have b15 : ¬ v175 := un3x1 c567 b7 b14
    have b16 : ¬ v78 := un4x0 c227 a4 b8 b15
    have b17 : ¬ v124 := un4x1 c264 b10 b8 b15
    have b18 : v12 := up4x0 c706 b17 g13 a1
    exact c727 b18 a3 b13 b16
  have c747 : v226 → (¬ v261) → (¬ v200) → (¬ v0) → (¬ v172) → v221 → (¬ v198) → (¬ v103) → (¬ v178) → (¬ v216) → (¬ v215) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : ¬ v118 := un3x1 c293 a7 a2
    have b1 : v57 := up4x2 c360 a3 g4 b0
    have b2 : ¬ v106 := un3x1 c680 a7 a2
    have b3 : v52 := fromNegation (fun z => c742 a1 a6 a2 a3 z a7)
    have b4 : v135 := fromNegation (fun z => c744 z a1 a2 a9 a7 b3 a6 a10)
    have b5 : v209 := up4x1 c75 b2 g13 a1
    have b6 : ¬ v62 := un3x0 c153 b4 g0
    have b7 : v53 := up4x2 c211 a3 g4 g15
    have b8 : ¬ v96 := un3x1 c415 b7 g17
    have b9 : v128 := up4x2 c615 b4 g0 a8
    have b10 : v238 := fromNegation (fun z => c746 a7 a1 a2 a3 b5 a6 z a5 b1 a4 b9 b6 b0)
    have b11 : ¬ v252 := un3x2 c700 g12 b10
    have b12 : v21 := up4x0 c3 b11 g13 a1
    have b13 : v11 := up4x1 c181 b12 a7 a2
    have b14 : v24 := up4x2 c279 b13 a3 g3
    have b15 : v204 := up4x0 c281 b11 g13 a1
    have b16 : v23 := up4x2 c533 b13 a3 b6
    have b17 : ¬ v61 := un3x1 c554 b16 b9
    have b18 : v121 := up4x0 c580 b11 g13 a1
    have b19 : v60 := up4x3 c665 b12 a3 g4
    have b20 : v127 := up4x2 c220 b1 b17 a4
    have b21 : ¬ v69 := un3x1 c249 b14 g17
    have b22 : ¬ v174 := un3x1 c506 b20 a0
    have b23 : ¬ v58 := un4x0 c708 b18 b21 b22
    have b24 : ¬ v104 := un4x0 c114 b15 b8 b22
    have b25 : v123 := up4x3 c648 a3 g4 b23
    have b26 : v206 := up3x2 c123 b24 b25
    have b27 : v124 := up4x1 c411 b25 g13 a1
    have b28 : v227 := up4x2 c49 b26 g22 a1
    have b29 : v175 := up4x3 c264 b19 b27 b21
    exact c567 b20 b29 b28
  have c748 : v206 → (¬ v261) → v106 → v127 → (¬ v96) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v209 := up4x1 c7 a0 g13 a1
    have b1 : v175 := up4x3 c44 a2 b0 a4
    have b2 : ¬ v227 := un3x2 c567 a3 b1
    exact c49 a0 g22 b2 a1
  have c749 : (¬ v254) → v237 → (¬ v0) → (¬ v238) → v108 → (¬ v198) → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v17 := up4x0 c443 a5 a3 a0
    have b1 : v116 := up4x1 c460 a4 a3 a0
    have b2 : ¬ v57 := un3x0 c53 b1 a1
    exact c392 b0 a2 g4 b2
  have c750 : (¬ v261) → v237 → (¬ v200) → v135 → (¬ v0) → (¬ v96) → v106 → v108 → v124 → (¬ v198) → (¬ v98) → (¬ v6) → (¬ v54) → v226 → v221 → v103 → (¬ v172) → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have b0 : v128 := up4x2 c615 a3 g0 a17
    have b1 : ¬ v87 := un3x0 c29 a3 g0
    have b2 : v141 := up4x2 c117 a3 g0 g8
    have b3 : v52 := up4x2 c458 a4 g4 b1
    have b4 : ¬ v86 := un3x1 c332 b3 b0
    have b5 : v127 := up4x2 c429 a15 b4 a16
    have b6 : ¬ v174 := un3x1 c506 b5 a13
    have b7 : ¬ v61 := un3x0 c582 b5 g17
    have b8 : ¬ v206 := fun z => c748 z a0 a6 b5 a5
    have b9 : ¬ v173 := un3x1 c297 b5 a14
    have b10 : v104 := up4x2 c344 a11 a12 b8
    have b11 : ¬ v204 := un4x1 c114 b10 a5 b6
    have b12 : v222 := up4x3 c151 a6 a5 b9
    have b13 : v252 := up4x1 c281 b11 g13 a0
    have b14 : ¬ v143 := un3x0 c375 b12 b13
    have b15 : ¬ v238 := un3x1 c700 g12 b13
    have b16 : v254 := fromNegation (fun z => c749 z a1 a4 b15 a7 a9)
    have b17 : v227 := up4x2 c355 b12 b16 a0
    have b18 : ¬ v175 := un3x1 c567 b5 b17
    have b19 : v181 := up4x2 c621 a6 a10 b15
    have b20 : ¬ v209 := un4x1 c44 a6 a5 b18
    have b21 : ¬ v129 := un3x0 c86 b19 a1
    have b22 : v19 := up4x0 c304 b20 g13 a0
    have b23 : v60 := up4x3 c626 b22 a4 g4
    have b24 : v46 := up4x0 c1 b20 g13 a0
    have b25 : v69 := up4x2 c264 b23 a8 b18
    have b26 : v17 := up3x0 c266 b22 a2
    have b27 : v43 := up3x0 c378 b24 a2
    have b28 : v23 := up4x1 c647 b27 b7 b21
    have b29 : ¬ v24 := un3x0 c249 b25 g17
    have b30 : v71 := up4x3 c363 b26 a4 b29
    have b31 : ¬ v63 := un3x1 c391 b28 b2
    exact c30 b30 b19 b31 b14
  have c751 : (¬ v261) → (¬ v198) → (¬ v200) → (¬ v0) → (¬ v96) → (¬ v98) → (¬ v6) → v226 → (¬ v172) → (¬ v178) → (¬ v216) → (¬ v215) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v237 := up3x2 c334 a1 g0
    have b1 : v221 := up3x1 c46 g24 b0
    have b2 : v103 := fromNegation (fun z => c747 a7 a0 a2 a3 a8 b1 a1 z a9 a10 a11)
    have b3 : ¬ v54 := un3x0 c732 b2 g0
    have b4 : ¬ v13 := un4x0 c162 a3 g4 b3
    have b5 : v106 := up4x3 c234 a3 g4 b3
    have b6 : v108 := up4x3 c537 a3 g4 b3
    have b7 : v124 := up4x1 c416 b6 g13 a0
    have b8 : ¬ v135 := fun z => c750 a0 b0 a2 z a3 a4 b5 b6 b7 a1 a5 a6 b3 a7 b1 b2 a8 a9
    have b9 : ¬ v21 := un4x0 c428 b4 b8 a2
    have b10 : v238 := up4x3 c671 b4 b8 a1
    have b11 : ¬ v252 := un3x2 c700 g12 b10
    exact c3 b9 b11 g13 a0
  have c752 : (¬ v135) → (¬ v1) → (¬ v200) → v173 → v221 → (¬ v216) → v106 → (¬ v261) → (¬ v69) → (¬ v172) → (¬ v239) → v103 → (¬ v13) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v90 := up3x0 c105 a11 a0
    have b1 : v246 := up4x3 c187 a12 a0 a2
    have b2 : ¬ v52 := un4x0 c302 b0 a8 a9
    have b3 : ¬ v138 := un3x1 c354 a0 a2
    have b4 : ¬ v29 := un3x1 c651 g4 b2
    have b5 : ¬ v14 := un3x1 c659 a12 a0
    have b6 : ¬ v154 := un3x1 c714 a0 a2
    have b7 : v255 := up4x2 c36 b1 a10 a7
    have b8 : ¬ v223 := un3x1 c145 a3 b7
    have b9 : v209 := up4x1 c146 b3 g13 a7
    have b10 : ¬ v15 := un3x1 c421 b5 b6
    have b11 : v111 := up4x2 c503 a6 b9 b8
    have b12 : ¬ v2 := un3x1 c644 a1 b4
    have b13 : v36 := up4x1 c101 b12 a0 a2
    have b14 : v163 := up4x1 c212 b10 g13 a7
    have b15 : ¬ v55 := un3x0 c470 b11 a4
    have b16 : v134 := up4x1 c157 b14 g10 a5
    exact c267 b13 b16 g4 b15
  have c753 : (¬ v216) → (¬ v261) → (¬ v200) → v103 → (¬ v1) → (¬ v0) → v198 → (¬ v172) → (¬ v239) → v244 → v53 → (¬ v96) → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v173 := up4x3 c326 a3 a6 a11
    have b1 : v97 := up4x2 c388 a3 g0 a12
    have b2 : ¬ v54 := un3x0 c732 a3 g0
    have b3 : ¬ v13 := un4x0 c162 a5 g4 b2
    have b4 : v106 := up4x3 c234 a5 g4 b2
    have b5 : ¬ v177 := un3x2 c380 a10 b1
    have b6 : ¬ v213 := un3x2 c13 b0 b5
    have b7 : v229 := up4x3 c692 g0 g10 b6
    have b8 : ¬ v250 := un3x1 c589 b7 g9
    have b9 : v221 := up4x2 c244 g1 a9 b8
    have b10 : ¬ v127 := un3x0 c297 b0 b9
    have b11 : v86 := up4x1 c429 a3 b10 a7
    have b12 : ¬ v69 := un3x0 c507 b0 b9
    have b13 : v135 := fromNegation (fun z => c752 z a4 a2 b0 b9 a0 b4 a1 b12 a7 a8 a3 b3)
    have b14 : ¬ v87 := un3x0 c29 b13 g0
    have b15 : v128 := up4x2 c298 b13 a6 b5
    have b16 : ¬ v52 := un3x0 c332 b11 b15
    exact c458 a5 g4 b16 b14
  have c754 : v244 → (¬ v88) → (¬ v0) → (¬ v216) → v128 → (¬ v239) → (¬ v261) → (¬ v200) → (¬ v103) → (¬ v106) → v31 → (¬ v127) → (¬ v62) → v57 → (¬ v172) → v198 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : v61 := up4x1 c220 a13 a11 a14
    have b1 : ¬ v23 := un3x0 c554 b0 a4
    have b2 : v173 := up4x3 c720 a16 a15 a11
    have b3 : ¬ v177 := un3x2 c92 b0 a4
    have b4 : ¬ v11 := un4x0 c533 a2 b1 a12
    have b5 : ¬ v213 := un3x2 c13 b2 b3
    have b6 : ¬ v12 := un3x1 c193 b4 a9
    have b7 : v246 := up4x3 c472 b4 a8 a7
    have b8 : v229 := up4x3 c692 g0 g10 b5
    have b9 : v124 := up4x1 c706 b6 g13 a6
    have b10 : v255 := up4x2 c36 b7 a5 a6
    have b11 : ¬ v223 := un3x1 c145 b2 b10
    have b12 : v143 := up4x2 c517 b9 a1 b11
    have b13 : ¬ v250 := un3x1 c589 b8 g9
    have b14 : v102 := up4x1 c627 b9 g10 a3
    have b15 : v221 := up4x2 c244 g1 a0 b13
    have b16 : ¬ v63 := un3x0 c348 b12 b15
    exact c473 a10 b14 b1 b16
  have c755 : (¬ v106) → (¬ v173) → (¬ v200) → (¬ v249) → (¬ v0) → (¬ v69) → (¬ v237) → (¬ v35) → v141 → (¬ v261) → (¬ v250) → v252 → v57 → v198 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : ¬ v75 := un4x0 c240 a13 a5 a1
    have b1 : ¬ v85 := un3x1 c489 b0 a2
    have b2 : ¬ v116 := un4x1 c619 a12 a5 a1
    have b3 : ¬ v124 := un4x0 c256 b2 a6 a10
    have b4 : v60 := up4x0 c476 b3 g13 a9
    have b5 : v222 := up4x3 c653 b4 a5 a1
    have b6 : v12 := up4x0 c706 b3 g13 a9
    have b7 : v84 := up4x1 c735 b4 a6 a3
    have b8 : v11 := up3x0 c193 b6 a0
    have b9 : ¬ v143 := un3x0 c375 b5 a11
    have b10 : v28 := up4x2 c508 b6 a4 b1
    have b11 : v2 := up4x1 c27 b8 a7 g14
    have b12 : v37 := up4x2 c91 b10 b7 b9
    exact c358 b11 b12 a8
  have c756 : (¬ v261) → (¬ v96) → (¬ v200) → v135 → (¬ v0) → v57 → (¬ v239) → (¬ v103) → (¬ v106) → (¬ v237) → v252 → v198 → v244 → v31 → (¬ v216) → (¬ v172) → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : ¬ v62 := un3x0 c153 a3 g0
    have b1 : v128 := up4x2 c615 a3 g0 a16
    have b2 : ¬ v87 := un3x0 c29 a3 g0
    have b3 : v141 := up4x2 c117 a3 g0 g8
    have b4 : v52 := up4x2 c458 a4 g4 b2
    have b5 : ¬ v88 := un3x1 c23 b4 b3
    have b6 : v127 := fromNegation (fun z => c754 a12 b5 a4 a14 b1 a6 a0 a2 a7 a8 a13 z b0 a5 a15 a11 a3)
    have b7 : ¬ v35 := un3x0 c100 b6 g17
    have b8 : ¬ v61 := un3x0 c582 b6 g17
    have b9 : ¬ v213 := un3x2 c734 b6 g17
    have b10 : v23 := up4x1 c300 a13 b8 g14
    have b11 : ¬ v63 := un3x1 c391 b10 b3
    have b12 : v229 := up4x3 c692 g0 g10 b9
    have b13 : ¬ v250 := un3x1 c589 b12 g9
    have b14 : ¬ v249 := un3x0 c150 b13 g23
    have b15 : v221 := up4x2 c244 g1 a12 b13
    have b16 : ¬ v173 := un3x1 c297 b6 b15
    have b17 : v69 := fromNegation (fun z => c755 a8 b16 a2 b14 a4 z a9 b7 b3 a0 b13 a10 a5 a11)
    have b18 : ¬ v24 := un3x0 c249 b17 g17
    have b19 : ¬ v11 := un4x0 c279 a4 b18 g3
    have b20 : v246 := up4x3 c472 b19 a7 a2
    have b21 : v255 := up4x2 c36 b20 a6 a0
    have b22 : ¬ v12 := un3x1 c193 b19 a8
    have b23 : v124 := up4x1 c706 b22 g13 a0
    have b24 : v223 := up4x3 c251 b23 a1 b16
    have b25 : v116 := up4x1 c256 b23 a9 b13
    have b26 : v143 := up4x3 c661 a5 b25 b11
    exact c102 b26 b24 b21
  have c757 : (¬ v173) → (¬ v239) → (¬ v200) → (¬ v250) → (¬ v0) → (¬ v96) → v127 → (¬ v261) → (¬ v237) → (¬ v135) → v57 → v31 → v252 → (¬ v106) → (¬ v249) → v198 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have b0 : ¬ v103 := un4x0 c326 a15 a5 a0
    have b1 : v141 := up3x1 c276 a6 g17
    have b2 : ¬ v61 := un3x0 c582 a6 g17
    have b3 : ¬ v35 := un3x0 c100 a6 g17
    have b4 : v23 := up4x1 c300 a11 b2 g14
    have b5 : ¬ v63 := un3x1 c391 b4 b1
    have b6 : v69 := fromNegation (fun z => c755 a13 a0 a2 a14 a4 z a8 b3 b1 a7 a3 a12 a10 a15)
    have b7 : ¬ v24 := un3x0 c249 b6 g17
    have b8 : ¬ v11 := un4x0 c279 a4 b7 g3
    have b9 : ¬ v13 := un4x0 c315 a4 b7 g3
    have b10 : v246 := up4x3 c472 b8 b0 a2
    have b11 : ¬ v12 := un4x0 c475 b9 a9 a2
    have b12 : v124 := up4x1 c706 b11 g13 a7
    have b13 : v255 := up4x2 c36 b10 a1 a7
    have b14 : v223 := up4x3 c251 b12 a5 a0
    have b15 : v116 := up4x1 c256 b12 a8 a3
    have b16 : v143 := up4x3 c661 a10 b15 b5
    exact c102 b16 b14 b13
  have c758 : v69 → (¬ v173) → (¬ v200) → (¬ v0) → (¬ v216) → (¬ v96) → (¬ v135) → (¬ v127) → (¬ v261) → (¬ v237) → (¬ v250) → (¬ v154) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v198 := up3x0 c334 g0 a9
    have b1 : ¬ v24 := un3x0 c249 a0 g17
    have b2 : ¬ v11 := un4x0 c279 a3 b1 g3
    have b3 : ¬ v13 := un4x0 c315 a3 b1 g3
    have b4 : ¬ v103 := un4x0 c326 b0 a5 a1
    have b5 : ¬ v213 := un3x2 c419 a0 g17
    have b6 : v246 := up4x3 c472 b2 b4 a2
    have b7 : ¬ v12 := un4x0 c475 b3 a6 a2
    have b8 : ¬ v14 := un3x1 c659 b3 a6
    have b9 : v124 := up4x1 c706 b7 g13 a8
    have b10 : v227 := up4x2 c8 g1 b6 a8
    have b11 : ¬ v15 := un3x1 c421 b8 a11
    have b12 : ¬ v175 := un3x1 c425 a0 b10
    have b13 : v86 := up4x1 c666 b9 a7 b12
    have b14 : ¬ v9 := un4x0 c39 b13 a3 b1
    have b15 : v87 := up4x1 c65 b14 a6 a2
    have b16 : v163 := up4x1 c212 b11 g13 a8
    have b17 : v152 := up4x1 c370 b16 a9 a10
    have b18 : ¬ v90 := un4x0 c643 b17 a5 a1
    have b19 : v134 := up4x1 c725 b17 g10 b5
    have b20 : v52 := up4x1 c17 g4 b18 a11
    exact c198 b20 b15 b19
  have c759 : (¬ v154) → (¬ v173) → (¬ v0) → (¬ v135) → (¬ v200) → (¬ v237) → (¬ v216) → (¬ v261) → v57 → (¬ v96) → (¬ v239) → v31 → v252 → (¬ v106) → v198 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : v221 := up4x3 c365 g2 g0 a1
    have b1 : ¬ v250 := un3x1 c502 b0 g9
    have b2 : ¬ v249 := un3x0 c150 b1 g23
    have b3 : ¬ v127 := fun z => c757 a1 a10 a4 b1 a2 a9 z a7 a5 a3 a8 a11 a12 a13 b2 a14
    have b4 : ¬ v69 := fun z => c758 z a1 a4 a2 a6 a9 a3 b3 a7 a5 b1 a0
    have b5 : ¬ v116 := un4x1 c619 a8 b4 a1
    have b6 : ¬ v124 := un4x0 c256 b5 a5 b1
    have b7 : ¬ v93 := un4x0 c407 b5 a5 b2
    have b8 : v60 := up4x0 c476 b6 g13 a7
    have b9 : v62 := up4x1 c482 b8 a3 a4
    have b10 : v163 := up4x1 c2 b7 g13 a7
    have b11 : v134 := up4x1 c157 b10 g10 a6
    have b12 : ¬ v23 := un3x0 c191 b9 b11
    have b13 : v152 := up4x1 c370 b10 a5 b1
    have b14 : v65 := up4x2 c393 a2 b12 a0
    exact c604 b14 b13 b4 a1
  have c760 : (¬ v124) → (¬ v261) → (¬ v200) → v173 → (¬ v69) → (¬ v216) → (¬ v0) → (¬ v239) → (¬ v135) → (¬ v118) → v244 → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v12 := up4x0 c706 a0 g13 a1
    have b1 : ¬ v94 := un4x0 c156 a0 g13 a1
    have b2 : v13 := up4x1 c475 b0 a8 a2
    have b3 : v60 := up4x0 c476 a0 g13 a1
    have b4 : v62 := up4x1 c482 b3 a8 a2
    have b5 : v52 := up4x2 c570 a6 g4 b1
    have b6 : ¬ v90 := un4x1 c302 b5 a4 a11
    have b7 : ¬ v93 := un3x1 c633 b6 a9
    have b8 : v163 := up4x1 c2 b7 g13 a1
    have b9 : v134 := up4x1 c157 b8 g10 a5
    have b10 : ¬ v23 := un3x0 c191 b4 b9
    have b11 : ¬ v87 := un3x1 c198 b5 b9
    have b12 : v26 := up4x3 c118 b2 b9 a6
    have b13 : v246 := up4x3 c172 b11 a8 a2
    have b14 : v67 := up4x3 c190 b0 a6 b10
    have b15 : v79 := up4x2 c389 b14 b8 a5
    have b16 : v255 := up4x2 c36 b13 a7 a1
    have b17 : ¬ v223 := un3x1 c145 a3 b16
    have b18 : ¬ v213 := un3x2 c149 b12 b15
    have b19 : v81 := up4x2 c512 b14 b8 b17
    have b20 : v229 := up4x3 c692 g0 g10 b18
    have b21 : ¬ v221 := un3x2 c496 b12 b19
    have b22 : ¬ v250 := un3x1 c589 b20 g9
    exact c244 g1 a10 b21 b22
  have c761 : v137 → (¬ v261) → (¬ v200) → (¬ v247) → (¬ v0) → (¬ v135) → v57 → (¬ v178) → (¬ v70) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v117 := un4x1 c403 a6 a8 a7
    have b1 : ¬ v62 := un4x0 c618 a0 a8 a7
    have b2 : ¬ v119 := un3x1 c406 b0 g20
    have b3 : ¬ v60 := un4x0 c482 b1 a5 a2
    have b4 : v125 := up4x3 c585 a4 g4 b3
    exact c292 b4 b2 a3 a1
  have c762 : (¬ v223) → v221 → (¬ v0) → v9 → v23 → v57 → (¬ v247) → (¬ v261) → v124 → (¬ v178) → (¬ v135) → (¬ v200) → v61 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : ¬ v62 := un3x1 c191 a4 a13
    have b1 : ¬ v60 := un4x0 c482 b0 a10 a11
    have b2 : ¬ v128 := un3x2 c554 a4 a12
    have b3 : v125 := up4x3 c585 a2 g4 b1
    have b4 : v119 := up4x1 c292 b3 a6 a7
    have b5 : ¬ v143 := un4x0 c405 a1 b2 a9
    have b6 : v88 := up4x1 c517 a8 b5 a0
    have b7 : v26 := up4x3 c22 a3 b6 a2
    have b8 : v81 := up4x2 c130 a5 b4 a0
    exact c496 b7 b8 a1
  have c763 : (¬ v135) → (¬ v261) → (¬ v200) → (¬ v0) → v52 → v31 → v102 → (¬ v178) → v61 → v57 → v124 → v244 → v173 → v24 → (¬ v239) → (¬ v216) → (¬ v118) → (¬ v69) → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : ¬ v90 := un4x1 c302 a4 a17 a18
    have b1 : ¬ v93 := un3x1 c633 b0 a16
    have b2 : v163 := up4x1 c2 b1 g13 a1
    have b3 : v134 := up4x1 c157 b2 g10 a15
    have b4 : ¬ v87 := un3x1 c198 a4 b3
    have b5 : v137 := up4x2 c500 a10 b4 g21
    have b6 : v201 := up4x3 c598 a10 b4 a0
    have b7 : v9 := up4x0 c65 b4 a0 a2
    have b8 : v246 := up4x3 c172 b4 a0 a2
    have b9 : ¬ v247 := un3x2 c596 g2 b6
    have b10 : v70 := fromNegation (fun z => c761 b5 a1 a2 b9 a3 a0 a9 a7 z)
    have b11 : v255 := up4x2 c36 b8 a14 a1
    have b12 : ¬ v223 := un3x1 c145 a12 b11
    have b13 : ¬ v177 := un3x2 c366 a13 b10
    have b14 : ¬ v213 := un3x2 c13 a12 b13
    have b15 : v229 := up4x3 c692 g0 g10 b14
    have b16 : ¬ v250 := un3x1 c589 b15 g9
    have b17 : v221 := up4x2 c244 g1 a11 b16
    have b18 : ¬ v23 := fun z => c762 b12 b17 a3 b7 z a9 b9 a1 a10 a7 a0 a2 a8 b3
    have b19 : v63 := up4x3 c473 a5 a6 b18
    have b20 : ¬ v143 := un3x1 c348 b19 b17
    have b21 : v88 := up4x1 c517 a10 b20 b12
    have b22 : v26 := up4x3 c22 b7 b21 a3
    have b23 : ¬ v81 := un3x1 c496 b22 b17
    have b24 : ¬ v60 := un4x0 c78 a10 b23 b12
    have b25 : ¬ v119 := un4x1 c130 a9 b23 b12
    have b26 : ¬ v125 := un4x0 c292 b25 b9 a1
    exact c585 a3 g4 b24 b26
  have c764 : (¬ v223) → (¬ v80) → (¬ v0) → v221 → v124 → (¬ v154) → (¬ v261) → v93 → v55 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v111 := un3x1 c470 a8 a3
    have b1 : ¬ v163 := un4x1 c141 a7 b0 a0
    have b2 : v15 := up4x0 c212 b1 g13 a6
    have b3 : v60 := up4x3 c346 b2 a2 g4
    have b4 : v14 := up3x0 c421 b2 a5
    have b5 : v26 := up4x2 c466 b4 a2 a1
    have b6 : ¬ v81 := un3x1 c496 b5 a3
    exact c78 b3 a4 b6 a0
  have c765 : (¬ v80) → (¬ v154) → (¬ v0) → (¬ v216) → v31 → (¬ v261) → (¬ v69) → v244 → v173 → (¬ v239) → (¬ v200) → (¬ v103) → v61 → v55 → (¬ v178) → (¬ v135) → v57 → (¬ v118) → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : v124 := fromNegation (fun z => c760 z a5 a10 a8 a6 a3 a2 a9 a15 a17 a7 a18)
    have b1 : v102 := up4x1 c627 b0 g10 a3
    have b2 : v24 := up4x2 c628 a4 b1 a6
    have b3 : ¬ v52 := fun z => c763 a15 a5 a10 a2 z a4 b1 a14 a12 a16 b0 a7 a8 b2 a9 a3 a17 a6 a18
    have b4 : v93 := up4x3 c462 a2 g4 b3
    have b5 : v94 := up4x3 c570 a2 g4 b3
    have b6 : v246 := up4x3 c592 b5 a11 a10
    have b7 : v255 := up4x2 c36 b6 a9 a5
    have b8 : ¬ v223 := un3x1 c145 a8 b7
    have b9 : ¬ v221 := fun z => c764 b8 a0 a2 z b0 a1 a5 b4 a13
    have b10 : v250 := up4x3 c244 g1 a7 b9
    have b11 : ¬ v229 := un3x0 c589 b10 g9
    have b12 : v213 := up4x2 c692 g0 g10 b11
    have b13 : ¬ v109 := un3x1 c167 a13 b12
    have b14 : ¬ v163 := un4x1 c495 b4 b13 a3
    have b15 : v15 := up4x0 c212 b14 g13 a5
    have b16 : v60 := up4x3 c346 b15 a2 g4
    have b17 : v14 := up3x0 c421 b15 a1
    have b18 : v79 := up4x2 c452 b16 b0 a3
    have b19 : v26 := up4x2 c466 b17 a2 a0
    exact c149 b19 b18 b12
  have c766 : v244 → v69 → v173 → False := fun a0 a1 a2 => by
    have b0 : ¬ v221 := un3x2 c507 a1 a2
    have b1 : v250 := up4x3 c244 g1 a0 b0
    have b2 : ¬ v213 := un3x2 c419 a1 g17
    have b3 : ¬ v229 := un3x0 c589 b1 g9
    exact c692 g0 g10 b2 b3
  have c767 : v244 → (¬ v0) → (¬ v172) → (¬ v80) → (¬ v216) → (¬ v261) → (¬ v200) → (¬ v178) → v226 → (¬ v215) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : ¬ v1 := un3x1 c154 a1 g4
    have b1 : v53 := up4x2 c211 a1 g4 g15
    have b2 : ¬ v6 := un3x1 c383 b0 g4
    have b3 : ¬ v96 := un3x1 c415 b1 g17
    have b4 : ¬ v98 := un3x1 c459 b1 g11
    have b5 : v198 := fromNegation (fun z => c751 a5 z a6 a1 b3 b4 b2 a8 a2 a7 a4 a9)
    have b6 : ¬ v239 := un3x2 c444 g2 b5
    have b7 : ¬ v237 := un3x2 c560 g2 b5
    have b8 : ¬ v238 := un3x2 c624 g2 b5
    have b9 : ¬ v103 := fun z => c753 a4 a5 a6 z b0 a1 b5 a2 b6 a0 b1 b3 a7
    have b10 : v54 := up4x2 c217 a1 g4 b9
    have b11 : ¬ v118 := un3x1 c293 b9 a6
    have b12 : v57 := up4x2 c360 a1 g4 b11
    have b13 : v252 := up4x1 c437 b8 g13 a5
    have b14 : v74 := up4x1 c442 b12 g10 g7
    have b15 : v31 := up4x1 c620 b0 b9 a6
    have b16 : ¬ v106 := un3x1 c680 b9 a6
    have b17 : ¬ v135 := fun z => c756 a5 b3 a6 z a1 b12 b6 b9 b16 b7 b13 b5 a0 b15 a4 a2 a7
    have b18 : v55 := up3x1 c394 b10 b14
    have b19 : ¬ v154 := un3x1 c714 b17 a6
    have b20 : v173 := fromNegation (fun z => c759 b19 z a1 b17 a6 b7 a4 a5 b12 b3 b6 b15 b13 b16 b5)
    have b21 : ¬ v69 := un3x1 c766 a0 b20
    have b22 : ¬ v61 := fun z => c765 a3 b19 a1 a4 b15 a5 b21 a0 b20 b6 a6 b9 z b18 a7 b17 b12 b11 a2
    have b23 : v127 := up4x2 c220 b12 b22 a2
    have b24 : ¬ v221 := un3x2 c297 b23 b20
    have b25 : ¬ v213 := un3x2 c734 b23 g17
    have b26 : v250 := up4x3 c244 g1 a0 b24
    have b27 : ¬ v229 := un3x0 c589 b26 g9
    exact c692 g0 g10 b25 b27
  have c768 : v62 → (¬ v69) → v177 → (¬ v135) → (¬ v216) → v124 → (¬ v178) → v213 → v52 → (¬ v200) → (¬ v261) → (¬ v118) → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v90 := un4x1 c302 a8 a1 a12
    have b1 : ¬ v93 := un3x1 c633 b0 a11
    have b2 : v163 := up4x1 c2 b1 g13 a10
    have b3 : v134 := up4x1 c157 b2 g10 a4
    have b4 : ¬ v87 := un3x1 c198 a8 b3
    have b5 : v29 := up4x0 c219 b4 a3 a9
    have b6 : v137 := up4x2 c500 a5 b4 g21
    have b7 : v63 := up3x1 c522 a0 b3
    have b8 : v70 := up4x2 c618 a0 b6 a6
    have b9 : ¬ v141 := un3x1 c169 b7 a7
    have b10 : ¬ v24 := un3x0 c366 b8 a2
    have b11 : v88 := up4x1 c122 a5 b9 a4
    exact c194 b5 b11 b10 a1
  have c769 : (¬ v155) → (¬ v261) → (¬ v200) → (¬ v103) → (¬ v6) → (¬ v31) → (¬ v52) → (¬ v216) → (¬ v109) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v39 := un4x0 c310 a5 a3 a2
    have b1 : v163 := up4x1 c278 b0 g13 a1
    have b2 : ¬ v93 := un4x0 c495 b1 a8 a7
    have b3 : ¬ v5 := un4x0 c609 a4 a6 b2
    have b4 : v51 := up4x1 c271 b3 g13 a1
    have b5 : v164 := up4x3 c373 g4 a6 b2
    have b6 : v247 := up4x2 c492 b5 a0 a1
    have b7 : ¬ v201 := un3x1 c596 g2 b6
    exact c704 b4 a5 a3 b7
  have c770 : v213 → (¬ v216) → (¬ v200) → v177 → (¬ v178) → v0 → (¬ v69) → (¬ v261) → (¬ v154) → v124 → (¬ v103) → (¬ v135) → (¬ v118) → (¬ v172) → v54 → (¬ v127) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have b0 : v102 := up4x1 c627 a9 g10 a1
    have b1 : v61 := up4x2 c18 a14 b0 a15
    have b2 : v74 := up3x1 c245 a14 b0
    have b3 : v55 := up3x1 c394 a14 b2
    have b4 : ¬ v6 := un3x0 c399 a14 b0
    have b5 : ¬ v25 := un3x1 c579 a5 b2
    have b6 : ¬ v23 := un3x1 c610 a5 b1
    have b7 : ¬ v109 := un3x1 c167 b3 a0
    have b8 : v62 := up4x1 c280 b6 a11 a2
    have b9 : ¬ v52 := fun z => c768 b8 a6 a3 a11 a1 a9 a4 a0 z a2 a7 a12 a13
    have b10 : v90 := up4x2 c17 g4 b9 a8
    have b11 : ¬ v155 := un4x1 c558 b10 b7 a1
    have b12 : v31 := fromNegation (fun z => c769 b11 a7 a2 a10 b4 z b9 a1 b7)
    have b13 : v24 := up4x2 c628 b12 b0 a6
    have b14 : ¬ v70 := un3x2 c646 a5 b13
    have b15 : ¬ v75 := un4x0 c481 g0 b14 a4
    have b16 : ¬ v39 := un4x0 c486 b5 b15 a2
    have b17 : v163 := up4x1 c278 b16 g13 a7
    have b18 : ¬ v93 := un4x0 c495 b17 b7 a1
    have b19 : ¬ v5 := un4x0 c609 b4 b9 b18
    have b20 : v51 := up4x1 c271 b19 g13 a7
    have b21 : v164 := up4x3 c373 g4 b9 b18
    have b22 : v247 := up4x2 c492 b21 b11 a7
    have b23 : ¬ v201 := un3x1 c596 g2 b22
    exact c241 b20 b5 b15 b23
  have c771 : (¬ v74) → v54 → False := fun a0 a1 => by
    have b0 : ¬ v102 := un3x2 c245 a1 a0
    have b1 : ¬ v117 := un4x0 c139 b0 g10 g8
    have b2 : ¬ v57 := un4x0 c442 a0 g10 g7
    exact c569 g4 b2 b1 g5
  have c772 : v213 → (¬ v154) → (¬ v200) → (¬ v172) → (¬ v178) → v0 → (¬ v261) → (¬ v216) → v173 → (¬ v135) → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : v177 := up3x1 c13 a8 a0
    have b1 : ¬ v96 := un3x0 c726 g17 a0
    have b2 : ¬ v127 := un3x0 c734 g17 a0
    have b3 : v53 := up4x1 c597 g4 b1 a3
    have b4 : ¬ v97 := un3x1 c380 b3 b0
    have b5 : ¬ v103 := un4x0 c388 g0 b4 a4
    have b6 : v54 := up4x1 c260 g4 b5 a2
    have b7 : ¬ v118 := un3x1 c293 b5 a2
    have b8 : ¬ v124 := fun z => c770 a0 a7 a2 b0 a4 a5 a10 a6 a1 z b5 a9 b7 a3 b6 b2
    have b9 : v74 := up2x0 c771 b6
    have b10 : ¬ v25 := un3x1 c579 a5 b9
    have b11 : v34 := up4x0 c673 b8 g13 a6
    have b12 : v75 := up4x2 c612 b11 b10 a2
    have b13 : v70 := up4x2 c481 b12 g0 a4
    have b14 : ¬ v24 := un3x1 c646 a5 b13
    have b15 : ¬ v33 := un4x0 c21 b14 a10 a3
    have b16 : v49 := up3x2 c184 b15 b11
    have b17 : ¬ v43 := un4x0 c540 b14 a10 a3
    exact c41 b17 b16 a2
  have c773 : v34 → (¬ v24) → (¬ v200) → (¬ v69) → (¬ v172) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : ¬ v33 := un4x0 c21 a1 a3 a4
    have b1 : v49 := up3x2 c184 b0 a0
    have b2 : ¬ v43 := un4x0 c540 a1 a3 a4
    exact c41 b2 b1 a2
  have c774 : v34 → (¬ v69) → (¬ v200) → (¬ v178) → v0 → v53 → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v24 := fromNegation (fun z => c773 a0 z a2 a1 a6)
    have b1 : ¬ v70 := un3x2 c646 a4 b0
    have b2 : ¬ v97 := un3x2 c116 a5 b1
    have b3 : ¬ v103 := un4x0 c388 g0 b2 a3
    have b4 : ¬ v75 := un4x0 c481 g0 b1 a3
    have b5 : v25 := up4x1 c612 a0 b4 a2
    have b6 : v54 := up4x1 c260 g4 b3 a2
    have b7 : ¬ v74 := un3x2 c579 a4 b5
    exact c771 b7 b6
  have c775 : v124 → (¬ v261) → (¬ v200) → v173 → (¬ v25) → v62 → (¬ v216) → (¬ v178) → (¬ v6) → (¬ v250) → (¬ v70) → (¬ v177) → v54 → (¬ v111) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : ¬ v75 := un4x0 c481 g0 a10 a7
    have b1 : ¬ v39 := un4x0 c486 a4 b0 a2
    have b2 : ¬ v137 := un4x1 c618 a5 a10 a7
    have b3 : ¬ v104 := un4x1 c652 a12 a10 a11
    have b4 : ¬ v50 := un4x0 c189 a4 b0 a2
    have b5 : v246 := up4x3 c232 a4 b0 a2
    have b6 : v203 := up4x2 c263 a0 b3 a9
    have b7 : v163 := up4x1 c278 b1 g13 a1
    have b8 : v87 := up4x1 c500 a0 b2 g21
    have b9 : ¬ v76 := un4x0 c521 b6 a10 a7
    have b10 : v252 := up4x1 c129 b4 g13 a1
    have b11 : v134 := up4x1 c157 b7 g10 a6
    have b12 : ¬ v52 := un3x0 c198 b8 b11
    have b13 : ¬ v238 := un3x1 c700 g12 b10
    have b14 : v198 := up4x2 c441 a4 b0 b13
    have b15 : ¬ v239 := un3x2 c444 g2 b14
    have b16 : v255 := up4x2 c36 b5 b15 a1
    have b17 : ¬ v223 := un3x1 c145 a3 b16
    have b18 : v166 := up3x1 c369 g2 b14
    have b19 : ¬ v205 := un3x1 c62 b18 b16
    have b20 : ¬ v93 := un4x0 c141 b7 a13 b17
    have b21 : ¬ v5 := un4x0 c609 a8 b12 b20
    have b22 : ¬ v51 := un4x0 c617 a4 b9 b19
    exact c271 b21 b22 g13 a1
  have c776 : (¬ v135) → (¬ v154) → (¬ v261) → v173 → (¬ v103) → (¬ v200) → (¬ v216) → (¬ v69) → v124 → v221 → v102 → v0 → (¬ v178) → (¬ v250) → (¬ v177) → (¬ v127) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have b0 : v54 := up4x1 c260 g4 a4 a5
    have b1 : ¬ v6 := un3x0 c399 b0 a10
    have b2 : v74 := up2x0 c771 b0
    have b3 : v61 := up4x2 c18 b0 a10 a15
    have b4 : v55 := up3x1 c394 b0 b2
    have b5 : ¬ v111 := un3x1 c470 b4 a9
    have b6 : ¬ v25 := un3x1 c579 a11 b2
    have b7 : ¬ v23 := un3x1 c610 a11 b3
    have b8 : v62 := up4x1 c280 b7 a0 a5
    have b9 : v70 := fromNegation (fun z => c775 a8 a2 a5 a3 b6 b8 a6 a12 b1 a13 z a14 b0 b5)
    have b10 : ¬ v24 := un3x1 c646 a11 b9
    have b11 : ¬ v31 := un4x0 c628 a10 b10 a7
    have b12 : ¬ v50 := un4x0 c736 b11 a4 a5
    have b13 : v252 := up4x1 c129 b12 g13 a2
    have b14 : v246 := up4x3 c166 b11 a4 a5
    have b15 : ¬ v39 := un4x0 c310 b11 a4 a5
    have b16 : v1 := up4x0 c620 b11 a4 a5
    have b17 : ¬ v238 := un3x1 c700 g12 b13
    have b18 : v163 := up4x1 c278 b15 g13 a2
    have b19 : v198 := up4x2 c448 b11 a4 b17
    have b20 : v134 := up4x1 c157 b18 g10 a6
    have b21 : ¬ v239 := un3x2 c444 g2 b19
    have b22 : v63 := up3x1 c522 b8 b20
    have b23 : v255 := up4x2 c36 b14 b21 a2
    have b24 : ¬ v223 := un3x1 c145 a3 b23
    have b25 : ¬ v143 := un3x1 c348 b22 a9
    have b26 : v88 := up4x1 c517 a8 b25 b24
    have b27 : ¬ v93 := un4x0 c141 b18 b5 b24
    have b28 : ¬ v29 := un4x0 c194 b26 b10 a7
    have b29 : v87 := up4x1 c219 b28 a0 a5
    have b30 : ¬ v52 := un3x0 c198 b29 b20
    have b31 : ¬ v5 := un4x0 c609 b1 b30 b27
    have b32 : v90 := up4x2 c17 g4 b30 a1
    have b33 : v51 := up4x1 c271 b31 g13 a2
    have b34 : v32 := up4x1 c675 b33 b5 b24
    have b35 : ¬ v109 := un3x2 c418 b16 b34
    have b36 : ¬ v155 := un4x1 c558 b32 b35 a6
    exact c769 b36 a2 a5 a4 b1 b11 b30 a6 b35
  have c777 : v51 → (¬ v223) → (¬ v6) → v2 → v221 → (¬ v32) → (¬ v143) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v37 := up4x1 c133 a0 a6 a1
    have b1 : v111 := up4x2 c675 a0 a5 a1
    have b2 : v55 := up4x3 c718 a3 b0 a2
    exact c470 b2 b1 a4
  have c778 : v209 → (¬ v200) → v173 → v221 → v198 → (¬ v6) → (¬ v135) → (¬ v261) → (¬ v54) → (¬ v143) → v109 → (¬ v29) → (¬ v69) → (¬ v24) → (¬ v213) → (¬ v249) → (¬ v38) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : ¬ v239 := un3x2 c444 g2 a4
    have b1 : ¬ v237 := un3x2 c560 g2 a4
    have b2 : v152 := up4x1 c314 a16 b1 a15
    have b3 : v134 := up4x1 c725 b2 g10 a14
    have b4 : ¬ v36 := un4x0 c222 b3 a13 a12
    have b5 : v246 := up4x3 c98 b4 a6 a1
    have b6 : v2 := up4x0 c101 b4 a6 a1
    have b7 : v1 := up3x0 c644 b6 a11
    have b8 : v255 := up4x2 c36 b5 b0 a7
    have b9 : ¬ v223 := un3x1 c145 a2 b8
    have b10 : ¬ v32 := un3x1 c418 b7 a10
    have b11 : ¬ v51 := fun z => c777 z b9 a5 b6 a3 b10 a9
    have b12 : v5 := up4x0 c271 b11 g13 a7
    have b13 : v106 := up4x3 c386 b12 a5 a8
    have b14 : v111 := up4x2 c503 b13 a0 b9
    have b15 : v13 := up4x1 c576 b12 a6 a1
    have b16 : v55 := up4x3 c347 b15 b3 a5
    exact c470 b16 b14 a3
  have c779 : (¬ v135) → (¬ v36) → (¬ v200) → (¬ v198) → (¬ v261) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v238 := up4x3 c171 a1 a0 a3
    have b1 : ¬ v50 := un4x0 c289 a1 a0 a2
    have b2 : ¬ v252 := un3x2 c700 g12 b0
    exact c129 b1 b2 g13 a4
  have c780 : (¬ v135) → (¬ v261) → (¬ v215) → (¬ v200) → v173 → v209 → (¬ v172) → (¬ v142) → v0 → (¬ v178) → (¬ v154) → (¬ v216) → v244 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v69 := un3x1 c766 a12 a4
    have b1 : ¬ v213 := fun z => c772 z a10 a3 a6 a9 a8 a1 a11 a4 a0 b0
    have b2 : v229 := up4x3 c692 g0 g10 b1
    have b3 : ¬ v177 := un3x0 c376 a9 b2
    have b4 : ¬ v250 := un3x1 c589 b2 g9
    have b5 : ¬ v249 := un3x0 c150 b4 g23
    have b6 : v221 := up4x2 c244 g1 a12 b4
    have b7 : ¬ v127 := un3x0 c297 a4 b6
    have b8 : ¬ v96 := un3x0 c674 a4 b6
    have b9 : v53 := up4x1 c597 g4 b8 a6
    have b10 : ¬ v34 := fun z => c774 z b0 a3 a9 a8 b9 a6
    have b11 : v124 := up4x1 c673 b10 g13 a1
    have b12 : v102 := up4x1 c627 b11 g10 a11
    have b13 : v103 := fromNegation (fun z => c776 a0 a10 a1 a4 z a3 a11 b0 b11 b6 b12 a8 a9 b4 b3 b7)
    have b14 : v90 := up3x0 c105 b13 a0
    have b15 : ¬ v52 := un4x0 c302 b14 b0 a6
    have b16 : v97 := up4x2 c388 b13 g0 a9
    have b17 : v109 := up4x2 c548 b13 g0 g8
    have b18 : v88 := up4x2 c611 g4 b15 a7
    have b19 : ¬ v29 := un3x1 c651 g4 b15
    have b20 : ¬ v6 := un3x0 c662 b9 b16
    have b21 : ¬ v54 := un3x0 c732 b13 g0
    have b22 : v70 := up3x1 c116 b9 b16
    have b23 : ¬ v143 := un3x1 c439 b18 b6
    have b24 : ¬ v24 := un3x1 c646 a8 b22
    have b25 : ¬ v38 := un4x0 c588 b24 b0 a6
    have b26 : ¬ v198 := fun z => c778 a5 a3 a4 b6 z b20 a0 a1 b21 b23 b17 b19 b0 b24 b1 b5 b25
    have b27 : v36 := fromNegation (fun z => c779 a0 z a3 b26 a1)
    have b28 : ¬ v134 := un4x1 c222 b27 b24 b0
    have b29 : ¬ v2 := un4x0 c431 b27 b20 b21
    have b30 : ¬ v158 := un4x0 c556 b28 g10 a2
    have b31 : ¬ v152 := un4x0 c725 b28 g10 b1
    have b32 : v252 := up4x1 c215 b30 g13 a1
    have b33 : ¬ v238 := un3x1 c700 g12 b32
    exact c717 b29 b25 b31 b33
  have c781 : (¬ v261) → (¬ v69) → (¬ v215) → (¬ v172) → (¬ v173) → v0 → v36 → v103 → (¬ v96) → v53 → (¬ v135) → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v90 := up3x0 c105 a7 a10
    have b1 : v97 := up4x2 c388 a7 g0 a11
    have b2 : ¬ v152 := un4x1 c643 b0 a8 a4
    have b3 : ¬ v6 := un3x0 c662 a9 b1
    have b4 : ¬ v54 := un3x0 c732 a7 g0
    have b5 : v70 := up3x1 c116 a9 b1
    have b6 : ¬ v2 := un4x0 c431 a6 b3 b4
    have b7 : ¬ v24 := un3x1 c646 a5 b5
    have b8 : ¬ v134 := un4x1 c222 a6 b7 a1
    have b9 : ¬ v158 := un4x0 c556 b8 g10 a2
    have b10 : ¬ v38 := un4x0 c588 b7 a1 a3
    have b11 : v238 := up4x3 c717 b6 b10 b2
    have b12 : v252 := up4x1 c215 b9 g13 a0
    exact c700 g12 b11 b12
  have c782 : (¬ v261) → (¬ v198) → (¬ v200) → (¬ v31) → (¬ v103) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v238 := up4x3 c448 a3 a4 a1
    have b1 : ¬ v252 := un3x2 c700 g12 b0
    have b2 : ¬ v50 := un4x0 c736 a3 a4 a2
    exact c129 b2 b1 g13 a0
  have c783 : (¬ v135) → (¬ v198) → (¬ v200) → (¬ v178) → v0 → (¬ v261) → (¬ v69) → (¬ v215) → (¬ v172) → (¬ v173) → v102 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : v36 := fromNegation (fun z => c779 a0 z a2 a1 a5)
    have b1 : v53 := up4x2 c400 b0 g4 g15
    have b2 : ¬ v96 := un3x1 c415 b1 g17
    have b3 : ¬ v103 := fun z => c781 a5 a6 a7 a8 a9 a4 b0 z b2 b1 a0 a3
    have b4 : v31 := fromNegation (fun z => c782 a5 a1 a2 z b3)
    have b5 : v54 := up4x1 c260 g4 b3 a2
    have b6 : v24 := up4x2 c628 b4 a10 a6
    have b7 : ¬ v70 := un3x2 c646 a4 b6
    have b8 : v74 := up2x0 c771 b5
    have b9 : ¬ v75 := un4x0 c481 g0 b7 a3
    have b10 : ¬ v25 := un3x1 c579 a4 b8
    have b11 : ¬ v50 := un4x0 c189 b10 b9 a2
    have b12 : v238 := up4x3 c441 b10 b9 a1
    have b13 : ¬ v252 := un3x2 c700 g12 b12
    exact c129 b11 b13 g13 a5
  have c784 : (¬ v103) → (¬ v69) → (¬ v200) → v0 → (¬ v173) → (¬ v178) → (¬ v250) → (¬ v237) → (¬ v239) → (¬ v261) → (¬ v57) → (¬ v75) → v124 → v166 → v102 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v118 := un3x1 c293 a0 a2
    have b1 : v54 := up4x1 c260 g4 a0 a2
    have b2 : ¬ v6 := un3x0 c399 b1 a14
    have b3 : v74 := up2x0 c771 b1
    have b4 : ¬ v104 := un4x1 c188 b1 a1 a4
    have b5 : ¬ v5 := un4x0 c233 b2 a10 b0
    have b6 : v203 := up4x2 c263 a12 b4 a6
    have b7 : v51 := up4x1 c271 b5 g13 a9
    have b8 : ¬ v25 := un3x1 c579 a3 b3
    have b9 : v47 := up4x1 c672 b7 a7 a6
    have b10 : v24 := up4x1 c716 b9 a1 a4
    have b11 : v246 := up4x3 c232 b8 a11 a2
    have b12 : ¬ v70 := un3x2 c646 a3 b10
    have b13 : v255 := up4x2 c36 b11 a8 a9
    have b14 : ¬ v205 := un3x1 c62 a13 b13
    have b15 : ¬ v76 := un4x0 c521 b6 b12 a5
    exact c617 b7 b8 b15 b14
  have c785 : (¬ v135) → (¬ v154) → (¬ v250) → (¬ v261) → (¬ v69) → (¬ v173) → (¬ v249) → v124 → (¬ v200) → v209 → (¬ v172) → v0 → (¬ v178) → (¬ v215) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : v102 := up4x1 c627 a7 g10 a14
    have b1 : v198 := fromNegation (fun z => c783 a0 z a8 a12 a11 a3 a4 a13 a10 a5 b0)
    have b2 : ¬ v75 := un4x0 c240 b1 a4 a5
    have b3 : v166 := up3x1 c369 g2 b1
    have b4 : ¬ v239 := un3x2 c444 g2 b1
    have b5 : ¬ v237 := un3x2 c560 g2 b1
    have b6 : v116 := up4x1 c256 a7 b5 a2
    have b7 : ¬ v57 := un4x0 c619 b6 a4 a5
    have b8 : v103 := fromNegation (fun z => c784 z a4 a8 a11 a5 a12 a2 b5 b4 a3 b7 b2 a7 b3 b0)
    have b9 : v90 := up3x0 c105 b8 a0
    have b10 : ¬ v52 := un4x0 c302 b9 a4 a10
    have b11 : v96 := up4x2 c326 b8 b1 a5
    have b12 : ¬ v53 := un3x0 c415 b11 g17
    have b13 : v109 := up4x2 c548 b8 g0 g8
    have b14 : ¬ v10 := un3x0 c629 b11 g17
    have b15 : v86 := up4x2 c631 g4 b10 g14
    have b16 : v168 := up4x3 c640 g4 b12 g15
    have b17 : ¬ v29 := un3x1 c651 g4 b10
    have b18 : ¬ v23 := un3x1 c205 g4 b17
    have b19 : ¬ v127 := un3x1 c273 b15 g17
    have b20 : v62 := up4x1 c280 b18 a0 a8
    have b21 : v223 := up4x3 c385 b16 a9 a5
    have b22 : ¬ v36 := un4x0 c400 g4 b12 g15
    have b23 : ¬ v7 := un4x0 c639 b20 b14 g15
    have b24 : v246 := up4x3 c98 b22 a0 a8
    have b25 : v2 := up4x0 c101 b22 a0 a8
    have b26 : v1 := up3x0 c644 b25 b17
    have b27 : v255 := up4x2 c36 b24 b4 a3
    have b28 : ¬ v32 := un3x1 c418 b26 b13
    have b29 : ¬ v111 := un3x0 c566 b21 b27
    have b30 : ¬ v43 := un4x0 c590 b1 b28 b29
    have b31 : ¬ v38 := un3x1 c353 b22 b30
    have b32 : v152 := up4x1 c314 b31 b5 a6
    have b33 : ¬ v65 := un4x0 c604 b32 a4 a5
    have b34 : ¬ v5 := un4x0 c201 b23 b33 a1
    have b35 : v51 := up4x1 c271 b34 g13 a3
    have b36 : v47 := up4x1 c672 b35 b5 a2
    have b37 : v55 := up4x2 c684 b36 g4 b29
    have b38 : v35 := up4x1 c63 b36 b19 a5
    have b39 : v6 := up4x2 c110 b25 b38 b12
    exact c455 b39 b37 b13
  have c786 : (¬ v135) → (¬ v178) → (¬ v200) → v0 → (¬ v69) → (¬ v172) → (¬ v261) → (¬ v250) → (¬ v154) → (¬ v173) → (¬ v249) → v209 → (¬ v215) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : ¬ v124 := fun z => c785 a0 a8 a7 a6 a4 a9 a10 z a2 a11 a5 a3 a1 a12 a13
    have b1 : v34 := up4x0 c673 b0 g13 a6
    have b2 : ¬ v53 := fun z => c774 b1 a4 a2 a1 a3 z a5
    have b3 : ¬ v36 := un4x0 c400 g4 b2 g15
    exact c426 b1 b3 a0 a2
  have c787 : (¬ v163) → v254 → (¬ v54) → (¬ v96) → v69 → (¬ v261) → v209 → (¬ v6) → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v93 := up4x0 c2 a0 g13 a5
    have b1 : v222 := up4x3 c9 b0 a3 a8
    have b2 : v15 := up4x0 c212 a0 g13 a5
    have b3 : v106 := up4x3 c322 b2 a7 a2
    have b4 : v227 := up4x2 c355 b1 a1 a5
    have b5 : ¬ v175 := un3x1 c425 a4 b4
    exact c44 b3 a6 a3 b5
  have c788 : (¬ v175) → (¬ v52) → (¬ v255) → (¬ v261) → (¬ v96) → v163 → v91 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : ¬ v93 := un4x0 c67 a5 a4 a0
    have b1 : v164 := up4x3 c373 g4 a1 b0
    have b2 : ¬ v159 := un4x1 c622 a6 a4 a0
    exact c335 b1 b2 a2 a3
  have c789 : (¬ v135) → (¬ v54) → (¬ v173) → (¬ v96) → (¬ v261) → (¬ v198) → (¬ v138) → (¬ v238) → (¬ v216) → v209 → v69 → (¬ v6) → (¬ v154) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v158 := un3x1 c111 a12 a7
    have b1 : v87 := up4x0 c568 a0 a5 a7
    have b2 : v254 := up4x3 c577 a0 a5 a7
    have b3 : v163 := fromNegation (fun z => c787 z b2 a1 a3 a10 a4 a9 a11 a2)
    have b4 : v134 := up4x1 c157 b3 g10 a8
    have b5 : ¬ v52 := un3x0 c198 b1 b4
    have b6 : v239 := up4x3 c584 b3 a0 a5
    have b7 : ¬ v255 := un3x2 c733 g12 b6
    have b8 : v91 := up4x2 c128 g4 b5 b0
    have b9 : v175 := fromNegation (fun z => c788 z b5 b7 a4 a3 b3 b8)
    have b10 : ¬ v227 := un3x2 c425 a10 b9
    have b11 : ¬ v210 := un4x0 c657 g22 b10 a4
    have b12 : ¬ v164 := un3x1 c301 a6 b11
    have b13 : ¬ v222 := un4x0 c355 b2 b10 a4
    have b14 : v93 := up4x2 c373 g4 b5 b12
    exact c9 b14 a3 a2 b13
  have c790 : (¬ v154) → (¬ v173) → v53 → (¬ v261) → (¬ v135) → (¬ v54) → (¬ v138) → v69 → v209 → (¬ v216) → (¬ v174) → v103 → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v6 := un3x0 c662 a2 a12
    have b1 : ¬ v96 := un3x1 c415 a2 g17
    have b2 : ¬ v198 := un4x1 c326 a11 b1 a1
    have b3 : v238 := fromNegation (fun z => c789 a4 a5 a1 b1 a3 b2 a6 z a9 a8 a7 b0 a0)
    have b4 : ¬ v252 := un3x2 c700 g12 b3
    have b5 : v21 := up4x0 c3 b4 g13 a3
    have b6 : v204 := up4x0 c281 b4 g13 a3
    have b7 : v106 := up4x3 c739 b5 b0 a5
    have b8 : v175 := up4x3 c44 b7 a8 b1
    have b9 : ¬ v104 := un4x0 c114 b6 b1 a10
    have b10 : v206 := up4x3 c344 b0 a5 b9
    have b11 : ¬ v227 := un3x2 c425 a7 b8
    exact c49 b10 g22 b11 a3
  have c791 : (¬ v261) → (¬ v35) → (¬ v200) → (¬ v173) → (¬ v237) → (¬ v127) → (¬ v4) → (¬ v172) → (¬ v250) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v47 := un4x0 c63 a1 a5 a3
    have b1 : ¬ v43 := un4x0 c82 a1 a5 a7
    have b2 : ¬ v46 := un3x1 c378 b1 a2
    have b3 : ¬ v51 := un4x0 c672 b0 a4 a8
    have b4 : ¬ v5 := un3x1 c19 a6 b2
    exact c271 b4 b3 g13 a0
  have c792 : v88 → v127 → False := fun a0 a1 => by
    have b0 : ¬ v86 := un3x0 c273 a1 g17
    have b1 : v141 := up3x1 c276 a1 g17
    have b2 : v52 := up4x1 c631 g4 b0 g14
    exact c23 b2 a0 b1
  have c793 : (¬ v261) → (¬ v173) → (¬ v250) → (¬ v200) → (¬ v237) → (¬ v127) → (¬ v172) → (¬ v53) → (¬ v6) → v2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : ¬ v35 := un4x1 c110 a9 a8 a7
    have b1 : v4 := fromNegation (fun z => c791 a0 b0 a3 a1 a4 a5 z a6 a2)
    exact c270 b1 a8 a7 g15
  have c794 : (¬ v135) → (¬ v154) → (¬ v249) → (¬ v261) → v103 → (¬ v200) → (¬ v250) → (¬ v172) → (¬ v173) → v209 → v69 → (¬ v174) → (¬ v138) → (¬ v216) → (¬ v178) → (¬ v149) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have b0 : v97 := up4x2 c388 a4 g0 a14
    have b1 : v89 := up4x2 c505 a4 g0 a15
    have b2 : v109 := up4x2 c548 a4 g0 g8
    have b3 : ¬ v54 := un3x0 c732 a4 g0
    have b4 : ¬ v53 := fun z => c790 a1 a8 z a3 a0 b3 a12 a10 a9 a13 a11 a4 b0
    have b5 : ¬ v36 := un4x0 c400 g4 b4 g15
    have b6 : v96 := up4x2 c597 g4 b4 a7
    have b7 : ¬ v10 := un3x0 c629 b6 g17
    have b8 : v168 := up4x3 c640 g4 b4 g15
    have b9 : v198 := fromNegation (fun z => c779 a0 b5 a5 z a3)
    have b10 : v246 := up4x3 c98 b5 a0 a5
    have b11 : v2 := up4x0 c101 b5 a0 a5
    have b12 : v223 := up4x3 c385 b8 a9 a8
    have b13 : ¬ v239 := un3x2 c444 g2 b9
    have b14 : ¬ v237 := un3x2 c560 g2 b9
    have b15 : v255 := up4x2 c36 b10 b13 a3
    have b16 : ¬ v143 := un3x0 c102 b12 b15
    have b17 : v88 := up4x2 c161 a4 b9 b16
    have b18 : ¬ v111 := un3x0 c566 b12 b15
    have b19 : ¬ v127 := un2x1 c792 b17
    have b20 : v6 := fromNegation (fun z => c793 a3 a8 a6 a5 b14 b19 a7 b4 z b11)
    have b21 : v1 := up3x0 c383 b20 g4
    have b22 : ¬ v32 := un3x1 c418 b21 b2
    have b23 : ¬ v55 := un3x1 c455 b20 b2
    have b24 : ¬ v29 := un3x1 c479 b21 b1
    have b25 : ¬ v43 := un4x0 c590 b9 b22 b18
    have b26 : ¬ v47 := un4x0 c684 g4 b23 b18
    have b27 : ¬ v23 := un3x1 c205 g4 b24
    have b28 : v62 := up4x1 c280 b27 a0 a5
    have b29 : ¬ v38 := un3x1 c353 b5 b25
    have b30 : ¬ v7 := un4x0 c639 b28 b7 g15
    have b31 : ¬ v51 := un4x0 c672 b26 b14 a6
    have b32 : v5 := up4x0 c271 b31 g13 a3
    have b33 : v152 := up4x1 c314 b29 b14 a2
    have b34 : ¬ v65 := un4x0 c331 b33 b23 b18
    exact c201 b32 b30 b34 a1
  have c795 : (¬ v102) → (¬ v135) → (¬ v173) → (¬ v261) → (¬ v26) → (¬ v200) → (¬ v239) → (¬ v154) → (¬ v250) → (¬ v237) → (¬ v216) → (¬ v106) → (¬ v118) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v124 := un4x0 c627 a0 g10 a10
    have b1 : v12 := up4x0 c706 b0 g13 a3
    have b2 : v11 := up3x0 c193 b1 a11
    have b3 : ¬ v90 := un4x0 c436 a0 g10 g7
    have b4 : ¬ v93 := un3x1 c633 b3 a12
    have b5 : v34 := up4x0 c673 b0 g13 a3
    have b6 : v163 := up4x1 c2 b4 g13 a3
    have b7 : v52 := up4x1 c17 g4 b3 a7
    have b8 : v134 := up4x1 c157 b6 g10 a10
    have b9 : ¬ v87 := un3x1 c198 b7 b8
    have b10 : v152 := up4x1 c370 b6 a9 a8
    have b11 : v36 := up4x1 c426 b5 a1 a5
    have b12 : v246 := up4x3 c172 b9 a1 a5
    have b13 : ¬ v2 := un3x0 c284 b11 b8
    have b14 : v38 := up4x2 c10 b1 b13 a7
    have b15 : v35 := up4x2 c27 b2 b13 g14
    have b16 : v81 := up4x3 c35 b14 b10 a4
    have b17 : v255 := up4x2 c36 b12 a6 a3
    have b18 : ¬ v127 := un3x1 c100 b15 g17
    have b19 : v223 := up4x3 c433 b6 b18 a2
    exact c686 b16 b19 b17
  have c796 : (¬ v163) → (¬ v118) → (¬ v26) → (¬ v237) → v102 → (¬ v103) → (¬ v200) → (¬ v249) → v252 → (¬ v173) → (¬ v96) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v93 := up4x0 c2 a0 g13 a11
    have b1 : v222 := up4x3 c9 b0 a10 a9
    have b2 : v15 := up4x0 c212 a0 g13 a11
    have b3 : v39 := up4x0 c278 a0 g13 a11
    have b4 : v31 := up4x1 c310 b3 a5 a6
    have b5 : ¬ v81 := un3x0 c316 b1 a8
    have b6 : v116 := up4x1 c407 b0 a3 a7
    have b7 : ¬ v33 := un4x0 c430 b6 a2 b5
    have b8 : ¬ v1 := un3x0 c64 b4 a4
    exact c121 b2 b8 b7 a1
  have c797 : (¬ v135) → (¬ v154) → (¬ v124) → v134 → (¬ v38) → (¬ v200) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v12 := up4x0 c706 a2 g13 a6
    have b1 : v2 := up4x1 c10 b0 a4 a1
    have b2 : ¬ v36 := un3x1 c284 b1 a3
    have b3 : ¬ v34 := un4x0 c426 b2 a0 a5
    exact c673 b3 a2 g13 a6
  have c798 : (¬ v175) → (¬ v103) → (¬ v250) → (¬ v200) → v29 → (¬ v178) → (¬ v26) → v52 → (¬ v127) → (¬ v87) → (¬ v205) → v134 → (¬ v154) → (¬ v135) → (¬ v261) → v152 → v255 → (¬ v173) → v163 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : v223 := up4x3 c433 a18 a8 a17
    have b1 : ¬ v81 := un3x0 c686 b0 a16
    have b2 : ¬ v38 := un4x0 c35 a15 a6 b1
    have b3 : v124 := fromNegation (fun z => c797 a13 a12 z a11 b2 a3 a14)
    have b4 : v136 := up4x2 c623 b3 a9 a10
    have b5 : v86 := up4x1 c666 b3 a8 a0
    have b6 : ¬ v1 := un3x0 c195 a4 b5
    have b7 : ¬ v128 := un3x2 c332 a7 b5
    have b8 : ¬ v203 := un4x1 c343 b4 b7 a5
    have b9 : v31 := up4x1 c620 b6 a1 a3
    have b10 : ¬ v104 := un4x1 c16 b9 a6 b1
    exact c263 b3 b10 b8 a2
  have c799 : v124 → (¬ v149) → (¬ v61) → (¬ v250) → v0 → v76 → v31 → (¬ v26) → (¬ v81) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v104 := un4x1 c16 a6 a7 a8
    have b1 : v203 := up4x2 c263 a0 b0 a3
    have b2 : v64 := up4x2 c207 a5 b1 a1
    have b3 : v23 := up4x1 c300 a6 a2 g14
    exact c55 a4 b3 b2
  have c800 : v51 → v54 → (¬ v200) → (¬ v61) → v141 → (¬ v103) → v124 → (¬ v205) → (¬ v149) → v0 → (¬ v143) → (¬ v250) → (¬ v26) → (¬ v81) → (¬ v25) → (¬ v96) → (¬ v175) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : v30 := up4x1 c313 a0 a15 a16
    have b1 : v76 := up4x2 c617 a0 a14 a7
    have b2 : ¬ v31 := fun z => c799 a6 a8 a3 a11 a9 b1 z a12 a13
    have b3 : v104 := up4x2 c107 a0 b2 a7
    have b4 : v1 := up4x0 c620 b2 a5 a2
    have b5 : v63 := up4x2 c26 a1 b3 a10
    have b6 : ¬ v7 := un3x0 c223 b5 a4
    exact c515 b4 b0 b6 a3
  have c801 : (¬ v175) → (¬ v103) → (¬ v200) → (¬ v26) → (¬ v172) → (¬ v96) → v141 → (¬ v118) → v124 → (¬ v261) → v54 → (¬ v6) → (¬ v149) → v0 → (¬ v250) → (¬ v205) → (¬ v25) → (¬ v61) → v255 → (¬ v237) → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have b0 : v223 := up4x3 c251 a8 a5 a20
    have b1 : v116 := up4x1 c256 a8 a19 a14
    have b2 : ¬ v81 := un3x0 c686 b0 a18
    have b3 : ¬ v143 := un3x0 c102 b0 a18
    have b4 : ¬ v51 := fun z => c800 z a10 a2 a17 a6 a1 a8 a15 a12 a13 b3 a14 a3 b2 a16 a5 a0
    have b5 : v5 := up4x0 c271 b4 g13 a9
    have b6 : v57 := up4x2 c233 b5 a11 a7
    have b7 : v63 := up4x2 c661 b6 b1 b3
    have b8 : ¬ v7 := un3x0 c223 b7 a6
    have b9 : ¬ v23 := un3x0 c391 b7 a6
    have b10 : ¬ v4 := un4x0 c474 b8 a17 g14
    have b11 : v46 := up3x2 c19 b10 b5
    have b12 : ¬ v31 := un4x0 c300 b9 a17 g14
    have b13 : v43 := up3x0 c378 b11 a2
    have b14 : v30 := up4x1 c401 b13 a5 a4
    have b15 : ¬ v1 := un4x0 c515 b14 b8 a17
    exact c620 b15 b12 a1 a2
  have c802 : (¬ v106) → v198 → (¬ v200) → (¬ v135) → (¬ v261) → (¬ v172) → (¬ v96) → (¬ v103) → (¬ v118) → v54 → (¬ v149) → v0 → (¬ v250) → (¬ v26) → (¬ v25) → (¬ v173) → (¬ v178) → (¬ v154) → v69 → (¬ v216) → (¬ v249) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have b0 : v221 := up4x3 c365 g2 g0 a15
    have b1 : v166 := up3x1 c369 g2 a1
    have b2 : ¬ v239 := un3x2 c444 g2 a1
    have b3 : ¬ v237 := un3x2 c560 g2 a1
    have b4 : ¬ v238 := un3x2 c624 g2 a1
    have b5 : v102 := fromNegation (fun z => c795 z a3 a15 a4 a13 a2 b2 a17 a12 b3 a19 a0 a8)
    have b6 : v209 := up4x1 c75 a0 g13 a4
    have b7 : ¬ v158 := un3x1 c111 a17 b4
    have b8 : v252 := up4x1 c215 b7 g13 a4
    have b9 : ¬ v6 := un3x0 c399 a9 b5
    have b10 : v163 := fromNegation (fun z => c796 z a8 a13 b3 b5 a7 a2 a20 b8 a15 a6 a4)
    have b11 : v134 := up4x1 c157 b10 g10 a19
    have b12 : v152 := up4x1 c370 b10 b3 a12
    have b13 : ¬ v90 := un4x0 c643 b12 a6 a15
    have b14 : v52 := up4x1 c17 g4 b13 a17
    have b15 : ¬ v87 := un3x1 c198 b14 b11
    have b16 : v29 := up4x0 c219 b15 a3 a2
    have b17 : v246 := up4x3 c172 b15 a3 a2
    have b18 : v227 := up4x2 c8 g1 b17 a4
    have b19 : v255 := up4x2 c36 b17 b2 a4
    have b20 : ¬ v205 := un3x1 c62 b1 b19
    have b21 : ¬ v175 := un3x1 c425 a18 b18
    have b22 : v127 := fromNegation (fun z => c798 b21 a7 a12 a2 b16 a16 a13 b14 z b15 b20 b11 a17 a3 a4 b12 b19 a15 b10)
    have b23 : v141 := up3x1 c276 b22 g17
    have b24 : ¬ v61 := un3x0 c582 b22 g17
    have b25 : ¬ v124 := fun z => c801 b21 a7 a2 a13 a5 a6 b23 a8 z a4 a9 b9 a10 a11 a12 b20 a14 b24 b19 b3 a15
    have b26 : v38 := fromNegation (fun z => c797 a3 a17 b25 b11 z a2 a4)
    have b27 : v81 := up4x3 c35 b26 b12 a13
    have b28 : v64 := up4x2 c48 b27 b0 a10
    have b29 : ¬ v23 := un3x1 c55 a11 b28
    have b30 : v168 := up4x3 c214 b29 b24 g14
    have b31 : v223 := up4x3 c385 b30 b6 a15
    exact c686 b27 b31 b19
  have c803 : (¬ v163) → (¬ v261) → (¬ v200) → (¬ v103) → (¬ v29) → (¬ v1) → (¬ v198) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v93 := up4x0 c2 a0 g13 a1
    have b1 : v238 := up4x3 c158 b0 a3 a6
    have b2 : ¬ v160 := un4x0 c395 a0 g13 a1
    have b3 : v91 := up4x2 c649 a5 a4 b2
    have b4 : ¬ v252 := un3x2 c700 g12 b1
    have b5 : v158 := up4x0 c215 b4 g13 a1
    exact c456 b3 b5 a3 a2
  have c804 : v163 → (¬ v261) → (¬ v200) → (¬ v29) → v69 → (¬ v252) → (¬ v96) → (¬ v1) → (¬ v103) → (¬ v136) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : v21 := up4x0 c3 a5 g13 a1
    have b1 : v93 := up4x3 c210 b0 a7 a3
    have b2 : v158 := up4x0 c215 a5 g13 a1
    have b3 : ¬ v91 := un4x0 c456 b2 a8 a2
    have b4 : v160 := up4x3 c649 a7 a3 b3
    have b5 : v175 := up4x3 c67 b1 a0 a6
    have b6 : v206 := up3x2 c104 a9 b4
    have b7 : ¬ v227 := un3x2 c425 a4 b5
    exact c49 b6 g22 b7 a1
  have c805 : (¬ v135) → (¬ v261) → (¬ v200) → (¬ v216) → (¬ v215) → (¬ v172) → (¬ v149) → v0 → (¬ v178) → v226 → (¬ v142) → v244 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : ¬ v138 := un3x1 c354 a0 a2
    have b1 : ¬ v154 := un3x1 c714 a0 a2
    have b2 : v209 := up4x1 c146 b0 g13 a1
    have b3 : ¬ v173 := fun z => c780 a0 a1 a4 a2 z b2 a5 a10 a7 a8 b1 a3 a11
    have b4 : v221 := up4x3 c365 g2 g0 b3
    have b5 : ¬ v250 := un3x1 c502 b4 g9
    have b6 : ¬ v249 := un3x0 c150 b5 g23
    have b7 : v69 := fromNegation (fun z => c786 a0 a8 a2 a7 z a5 a1 b5 b1 b3 b6 b2 a4 a3)
    have b8 : ¬ v174 := un3x1 c272 b7 a9
    have b9 : v79 := up3x1 c553 b7 g17
    have b10 : ¬ v103 := fun z => c794 a0 b1 b6 a1 z a2 b5 a5 b3 b2 b7 b8 b0 a3 a8 a6
    have b11 : v54 := up4x1 c260 g4 b10 a2
    have b12 : ¬ v118 := un3x1 c293 b10 a2
    have b13 : ¬ v26 := un3x1 c317 a7 b9
    have b14 : v53 := up3x0 c490 b11 g15
    have b15 : ¬ v106 := un3x1 c680 b10 a2
    have b16 : v74 := up2x0 c771 b11
    have b17 : ¬ v96 := un3x1 c415 b14 g17
    have b18 : ¬ v25 := un3x1 c579 a7 b16
    have b19 : ¬ v198 := fun z => c802 b15 z a2 a0 a1 a5 b17 b10 b12 b11 a6 a7 b5 b13 b18 b3 a8 b1 b7 a3 b6
    have b20 : ¬ v52 := fun z => c744 a0 a1 a2 a3 b10 z b19 a4
    have b21 : v31 := fromNegation (fun z => c782 a1 b19 a2 z b10)
    have b22 : v90 := up4x2 c17 g4 b20 b1
    have b23 : v87 := up4x2 c106 g4 b20 b0
    have b24 : v102 := up4x1 c436 b22 g10 g7
    have b25 : ¬ v136 := un4x1 c461 b23 b17 b3
    have b26 : ¬ v29 := un3x1 c651 g4 b20
    have b27 : ¬ v1 := un3x0 c64 b21 b24
    have b28 : v163 := fromNegation (fun z => c803 z a1 a2 b10 b26 b27 b19)
    have b29 : v252 := fromNegation (fun z => c804 b28 a1 a2 b26 b7 z b17 b27 b10 b25)
    have b30 : v239 := up4x3 c584 b28 a0 b19
    have b31 : ¬ v238 := un3x1 c700 g12 b29
    have b32 : ¬ v255 := un3x2 c733 g12 b30
    have b33 : ¬ v158 := un3x1 c111 b1 b31
    have b34 : v91 := up4x2 c128 g4 b20 b33
    have b35 : ¬ v93 := un4x0 c158 b10 b19 b31
    have b36 : v164 := up4x3 c373 g4 b20 b35
    have b37 : v175 := fromNegation (fun z => c788 z b20 b32 a1 b17 b28 b34)
    have b38 : v210 := up3x2 c301 b0 b36
    have b39 : ¬ v227 := un3x2 c425 b7 b37
    exact c657 b38 g22 b39 a1
  have c806 : (¬ v103) → v138 → (¬ v87) → v69 → (¬ v261) → (¬ v174) → v209 → (¬ v198) → v128 → (¬ v173) → (¬ v23) → (¬ v200) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v31 := fromNegation (fun z => c782 a4 a7 a11 z a0)
    have b1 : v61 := up4x2 c300 b0 a10 g14
    have b2 : ¬ v127 := un3x1 c582 b1 g17
    have b3 : v222 := up4x3 c728 a1 b2 a9
    have b4 : v175 := up4x3 c308 a1 a6 b2
    have b5 : ¬ v227 := un3x2 c425 a3 b4
    have b6 : ¬ v254 := un4x1 c355 b3 b5 a4
    have b7 : v238 := up4x2 c510 a0 a7 b6
    have b8 : ¬ v252 := un3x2 c700 g12 b7
    have b9 : v204 := up4x0 c281 b8 g13 a4
    have b10 : ¬ v136 := un4x0 c485 b9 b2 a5
    have b11 : v121 := up4x0 c580 b8 g13 a4
    have b12 : v86 := up4x1 c730 b11 b2 a5
    have b13 : v52 := up4x1 c294 g4 a2 b10
    exact c332 b13 b12 a8
  have c807 : v34 → (¬ v43) → (¬ v200) → (¬ v31) → False := fun a0 a1 a2 a3 => by
    have b0 : ¬ v49 := un3x1 c41 a1 a2
    have b1 : v33 := up3x0 c184 a0 b0
    exact c638 a3 b1 a1
  have c808 : v34 → (¬ v103) → (¬ v200) → (¬ v96) → (¬ v142) → (¬ v172) → (¬ v174) → v135 → (¬ v173) → (¬ v87) → v141 → (¬ v261) → v69 → v209 → v128 → (¬ v62) → v0 → (¬ v149) → (¬ v25) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : v75 := up4x2 c612 a0 a18 a2
    have b1 : v64 := up4x2 c239 b0 g0 a17
    have b2 : ¬ v23 := un3x1 c55 a16 b1
    have b3 : v138 := up4x3 c51 a0 b2 a15
    have b4 : v198 := fromNegation (fun z => c806 a1 b3 a9 a12 a11 a6 a13 z a14 a8 b2 a2)
    have b5 : v127 := up4x2 c720 a7 b4 a8
    have b6 : ¬ v61 := un3x0 c582 b5 g17
    have b7 : ¬ v31 := un4x0 c300 b2 b6 g14
    have b8 : v1 := up4x0 c620 b7 a1 a2
    have b9 : v43 := up4x1 c807 a0 a2 b7
    have b10 : v63 := up4x2 c68 b9 b2 a4
    have b11 : ¬ v7 := un3x0 c223 b10 a10
    have b12 : v30 := up4x1 c401 b9 a3 a5
    exact c515 b8 b12 b11 b6
  have c809 : (¬ v103) → (¬ v96) → (¬ v200) → (¬ v26) → (¬ v173) → v141 → (¬ v118) → (¬ v172) → (¬ v261) → v54 → v124 → (¬ v149) → v0 → (¬ v250) → (¬ v6) → (¬ v25) → (¬ v31) → v69 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : v246 := up4x3 c166 a16 a0 a2
    have b1 : v198 := fromNegation (fun z => c782 a8 z a2 a16 a0)
    have b2 : v227 := up4x2 c8 g1 b0 a8
    have b3 : v166 := up3x1 c369 g2 b1
    have b4 : ¬ v175 := un3x1 c425 a17 b2
    have b5 : ¬ v239 := un3x2 c444 g2 b1
    have b6 : ¬ v237 := un3x2 c560 g2 b1
    have b7 : v127 := up4x2 c720 a18 b1 a4
    have b8 : v255 := up4x2 c36 b0 b5 a8
    have b9 : ¬ v205 := un3x1 c62 b3 b8
    have b10 : ¬ v61 := un3x0 c582 b7 g17
    exact c801 b4 a0 a2 a3 a7 a1 a5 a6 a10 a8 a9 a14 a11 a12 a13 b9 a15 b10 b8 b6 a4
  have c810 : (¬ v103) → (¬ v96) → (¬ v200) → (¬ v26) → v69 → v141 → (¬ v118) → (¬ v172) → (¬ v261) → v54 → v124 → (¬ v149) → v0 → (¬ v250) → (¬ v6) → (¬ v25) → (¬ v173) → v198 → v31 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have b0 : v166 := up3x1 c369 g2 a17
    have b1 : ¬ v239 := un3x2 c444 g2 a17
    have b2 : ¬ v237 := un3x2 c560 g2 a17
    have b3 : v127 := up4x2 c720 a19 a17 a16
    have b4 : ¬ v61 := un3x0 c582 b3 g17
    have b5 : v23 := up4x1 c300 a18 b4 g14
    have b6 : ¬ v64 := un3x2 c55 a12 b5
    have b7 : ¬ v75 := un4x0 c239 g0 b6 a11
    have b8 : v246 := up4x3 c232 a15 b7 a2
    have b9 : v227 := up4x2 c8 g1 b8 a8
    have b10 : v255 := up4x2 c36 b8 b1 a8
    have b11 : ¬ v205 := un3x1 c62 b0 b10
    have b12 : ¬ v175 := un3x1 c425 a4 b9
    exact c801 b12 a0 a2 a3 a7 a1 a5 a6 a10 a8 a9 a14 a11 a12 a13 b11 a15 b4 b10 b2 a16
  have c811 : (¬ v75) → (¬ v25) → (¬ v200) → (¬ v198) → (¬ v261) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : ¬ v50 := un4x0 c189 a1 a0 a2
    have b1 : v238 := up4x3 c441 a1 a0 a3
    have b2 : ¬ v252 := un3x2 c700 g12 b1
    exact c129 b0 b2 g13 a4
  have c812 : (¬ v261) → v69 → (¬ v200) → (¬ v173) → (¬ v103) → (¬ v87) → v128 → v209 → v0 → (¬ v149) → (¬ v25) → (¬ v96) → v141 → (¬ v118) → (¬ v172) → v54 → (¬ v250) → v135 → (¬ v216) → (¬ v142) → (¬ v62) → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have b0 : ¬ v174 := un3x1 c272 a1 a21
    have b1 : ¬ v34 := fun z => c808 z a4 a2 a11 a19 a14 b0 a17 a3 a5 a12 a0 a1 a7 a6 a20 a8 a9 a10
    have b2 : v79 := up3x1 c553 a1 g17
    have b3 : v124 := up4x1 c673 b1 g13 a0
    have b4 : ¬ v26 := un3x1 c317 a8 b2
    have b5 : v102 := up4x1 c627 b3 g10 a18
    have b6 : ¬ v6 := un3x0 c399 a15 b5
    have b7 : v31 := fromNegation (fun z => c809 a4 a11 a2 b4 a3 a12 a13 a14 a0 a15 b3 a9 a8 a16 b6 a10 z a1 a17)
    have b8 : ¬ v198 := fun z => c810 a4 a11 a2 b4 a1 a12 a13 a14 a0 a15 b3 a9 a8 a16 b6 a10 a3 z b7 a17
    have b9 : v75 := fromNegation (fun z => c811 z a10 a2 b8 a0)
    have b10 : v64 := up4x2 c239 b9 g0 a9
    have b11 : ¬ v23 := un3x1 c55 a8 b10
    have b12 : v61 := up4x2 c300 b7 b11 g14
    have b13 : ¬ v127 := un3x1 c582 b12 g17
    have b14 : ¬ v138 := fun z => c806 a4 z a5 a1 a0 b0 a7 b8 a6 a3 b11 a2
    have b15 : v52 := up4x1 c106 g4 a5 b14
    have b16 : ¬ v86 := un3x1 c332 b15 a6
    have b17 : v175 := up4x3 c666 b3 b16 b13
    have b18 : v222 := up4x3 c678 b16 b13 a3
    have b19 : ¬ v121 := un4x0 c730 b16 b13 b0
    have b20 : ¬ v227 := un3x2 c425 a1 b17
    have b21 : v252 := up4x1 c580 b19 g13 a0
    have b22 : ¬ v238 := un3x1 c700 g12 b21
    have b23 : ¬ v254 := un4x1 c355 b18 b20 a0
    exact c510 a4 b8 b22 b23
  have c813 : (¬ v103) → (¬ v198) → (¬ v200) → v0 → (¬ v25) → (¬ v178) → (¬ v69) → (¬ v261) → v102 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v31 := fromNegation (fun z => c782 a7 a1 a2 z a0)
    have b1 : v75 := fromNegation (fun z => c811 z a4 a2 a1 a7)
    have b2 : v70 := up4x2 c481 b1 g0 a5
    have b3 : v24 := up4x2 c628 b0 a8 a6
    exact c646 a3 b3 b2
  have c814 : (¬ v103) → (¬ v173) → (¬ v200) → (¬ v250) → (¬ v178) → (¬ v261) → v0 → (¬ v216) → (¬ v172) → v128 → (¬ v87) → (¬ v149) → v141 → v135 → (¬ v142) → (¬ v62) → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : ¬ v118 := un3x1 c293 a0 a2
    have b1 : ¬ v106 := un3x1 c680 a0 a2
    have b2 : v209 := up4x1 c75 b1 g13 a5
    have b3 : v54 := up4x1 c260 g4 a0 a2
    have b4 : v53 := up3x0 c490 b3 g15
    have b5 : v74 := up2x0 c771 b3
    have b6 : ¬ v96 := un3x1 c415 b4 g17
    have b7 : ¬ v25 := un3x1 c579 a6 b5
    have b8 : ¬ v69 := fun z => c812 a5 z a2 a1 a0 a10 a9 b2 a6 a11 b7 b6 a12 b0 a8 b3 a3 a13 a7 a14 a15 a16
    have b9 : ¬ v34 := fun z => c774 z b8 a2 a4 a6 b4 a8
    have b10 : v124 := up4x1 c673 b9 g13 a5
    have b11 : v102 := up4x1 c627 b10 g10 a7
    have b12 : v198 := fromNegation (fun z => c813 a0 z a2 a6 b7 a4 b8 a5 b11)
    have b13 : ¬ v75 := un4x0 c240 b12 b8 a1
    have b14 : v166 := up3x1 c369 g2 b12
    have b15 : ¬ v239 := un3x2 c444 g2 b12
    have b16 : ¬ v237 := un3x2 c560 g2 b12
    have b17 : v57 := fromNegation (fun z => c784 a0 b8 a2 a6 a1 a4 a3 b16 b15 a5 z b13 b10 b14 b11)
    have b18 : v116 := up4x1 c256 b10 b16 a3
    exact c619 b17 b18 b8 a1
  have c815 : (¬ v261) → v198 → (¬ v200) → (¬ v173) → (¬ v142) → v0 → v221 → v89 → v103 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : v96 := up4x2 c326 a8 a1 a3
    have b1 : ¬ v239 := un3x2 c444 g2 a1
    have b2 : v127 := up4x2 c720 a9 a1 a3
    have b3 : ¬ v88 := un2x0 c792 b2
    have b4 : v143 := up4x3 c161 a8 a1 b3
    have b5 : ¬ v63 := un3x0 c348 b4 a6
    have b6 : ¬ v53 := un3x0 c415 b0 g17
    have b7 : v52 := up4x1 c611 g4 b3 a4
    have b8 : v168 := up4x3 c640 g4 b6 g15
    have b9 : v64 := up3x1 c691 b7 a7
    have b10 : ¬ v23 := un3x1 c55 a5 b9
    have b11 : ¬ v43 := un4x0 c68 b10 b5 a4
    have b12 : ¬ v46 := un3x1 c378 b11 a2
    have b13 : ¬ v6 := un3x0 c591 b7 a7
    have b14 : v209 := up4x1 c1 b12 g13 a0
    have b15 : ¬ v4 := un4x0 c270 b13 b6 g15
    have b16 : v246 := up4x3 c312 b15 b11 a2
    have b17 : v223 := up4x3 c385 b8 b14 a3
    have b18 : v255 := up4x2 c36 b16 b1 a0
    exact c102 b4 b17 b18
  have c816 : (¬ v43) → (¬ v198) → (¬ v200) → (¬ v261) → (¬ v4) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : ¬ v21 := un4x0 c42 a4 a0 a2
    have b1 : v238 := up4x3 c136 a4 a0 a1
    have b2 : ¬ v252 := un3x2 c700 g12 b1
    exact c3 b0 b2 g13 a3
  have c817 : v254 → (¬ v31) → (¬ v227) → (¬ v88) → (¬ v1) → (¬ v143) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : ¬ v222 := un4x0 c355 a0 a2 a6
    have b1 : ¬ v106 := un4x0 c287 a3 a5 b0
    have b2 : v210 := up4x3 c518 a4 a1 b1
    exact c657 b2 g22 a2 a6
  have c818 : (¬ v261) → (¬ v181) → (¬ v88) → v252 → v168 → (¬ v30) → (¬ v31) → (¬ v1) → v189 → v63 → (¬ v143) → v170 → (¬ v54) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : ¬ v238 := un3x1 c700 g12 a3
    have b1 : v254 := up4x3 c79 a11 a1 b0
    have b2 : ¬ v204 := un4x0 c81 a3 g10 a13
    have b3 : v104 := up4x2 c336 g4 a12 b2
    have b4 : v227 := fromNegation (fun z => c817 b1 a6 z a2 a7 a10 a0)
    have b5 : ¬ v146 := un3x1 c536 a9 b4
    have b6 : ¬ v205 := un4x1 c96 b3 a2 b5
    have b7 : ¬ v101 := un4x0 c450 a8 a2 b5
    have b8 : ¬ v19 := un4x0 c703 a7 a5 b7
    have b9 : v209 := up4x1 c304 b8 g13 a0
    have b10 : ¬ v106 := un4x0 c47 b9 a2 b5
    have b11 : v239 := up4x3 c77 a4 b9 a1
    have b12 : v210 := up4x3 c518 a7 a6 b10
    have b13 : ¬ v255 := un3x2 c733 g12 b11
    exact c427 b12 b6 b13 a0
  have c819 : (¬ v261) → (¬ v142) → (¬ v200) → (¬ v54) → v127 → (¬ v31) → v168 → (¬ v30) → (¬ v216) → v221 → v226 → v237 → v89 → v170 → (¬ v198) → v189 → v0 → (¬ v53) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have b0 : ¬ v88 := un2x0 c792 a4
    have b1 : ¬ v61 := un3x0 c582 a4 g17
    have b2 : v52 := up4x1 c611 g4 b0 a1
    have b3 : v64 := up3x1 c691 b2 a12
    have b4 : ¬ v23 := un3x1 c55 a16 b3
    have b5 : ¬ v6 := un3x0 c591 b2 a12
    have b6 : ¬ v4 := un4x0 c270 b5 a17 g15
    have b7 : v43 := fromNegation (fun z => c816 z a14 a2 a0 b6)
    have b8 : v63 := up4x2 c68 b7 b4 a1
    have b9 : v29 := up4x1 c113 b7 b0 a1
    have b10 : ¬ v143 := un3x1 c348 b8 a9
    have b11 : ¬ v145 := un3x1 c372 b8 a10
    have b12 : ¬ v1 := un3x0 c479 b9 a12
    have b13 : v129 := up4x3 c647 b7 b4 b1
    have b14 : ¬ v181 := un3x1 c86 b13 a11
    have b15 : ¬ v252 := fun z => c818 a0 b14 b0 z a6 a7 a5 b12 a15 b8 b10 a13 a3 a8
    have b16 : v21 := up4x0 c3 b15 g13 a0
    have b17 : v204 := up4x0 c281 b15 g13 a0
    have b18 : ¬ v104 := un4x0 c669 b17 b0 b11
    have b19 : v106 := up4x3 c739 b16 b5 a3
    have b20 : v206 := up4x3 c344 b5 a3 b18
    have b21 : v209 := up4x1 c7 b20 g13 a0
    have b22 : v146 := up4x3 c47 b19 b21 b0
    have b23 : v227 := up4x2 c49 b20 g22 a0
    exact c536 b8 b22 b23
  have c820 : (¬ v261) → v96 → (¬ v200) → (¬ v127) → (¬ v198) → (¬ v53) → v237 → (¬ v174) → (¬ v173) → (¬ v87) → v128 → v103 → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v86 := up4x1 c429 a11 a3 a12
    have b1 : ¬ v129 := un3x1 c180 b0 g11
    have b2 : ¬ v52 := un3x0 c332 b0 a10
    have b3 : v138 := up4x3 c106 g4 b2 a9
    have b4 : v136 := up4x3 c294 g4 b2 a9
    have b5 : ¬ v204 := un4x1 c485 b4 a3 a7
    have b6 : v222 := up4x3 c728 b3 a3 a8
    have b7 : v252 := up4x1 c281 b5 g13 a0
    have b8 : ¬ v238 := un3x1 c700 g12 b7
    have b9 : v181 := up4x2 c115 b3 b1 b8
    have b10 : ¬ v98 := un3x0 c209 b9 a6
    have b11 : ¬ v43 := un4x0 c595 g4 a5 b10
    have b12 : v254 := up4x3 c630 b11 a4 b8
    have b13 : v227 := up4x2 c355 b6 b12 a0
    have b14 : ¬ v46 := un3x1 c378 b11 a2
    have b15 : v209 := up4x1 c1 b14 g13 a0
    have b16 : ¬ v175 := un3x1 c243 a1 b13
    exact c308 b3 b15 a3 b16
  have c821 : (¬ v261) → v96 → (¬ v200) → v0 → v221 → (¬ v216) → v89 → v226 → (¬ v54) → (¬ v142) → (¬ v198) → v237 → (¬ v173) → (¬ v87) → v128 → v103 → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : ¬ v174 := un3x1 c616 a1 a7
    have b1 : ¬ v53 := un3x0 c415 a1 g17
    have b2 : ¬ v30 := un3x0 c423 a1 g17
    have b3 : v170 := up4x3 c511 g4 b1 g15
    have b4 : v168 := up4x3 c640 g4 b1 g15
    have b5 : v189 := up4x1 c721 b3 g13 a0
    have b6 : v127 := fromNegation (fun z => c820 a0 a1 a2 z a10 b1 a11 b0 a12 a13 a14 a15 a16)
    have b7 : ¬ v86 := un3x0 c273 b6 g17
    have b8 : ¬ v61 := un3x0 c582 b6 g17
    have b9 : v52 := up4x1 c631 g4 b7 g14
    have b10 : v64 := up3x1 c691 b9 a6
    have b11 : v31 := fromNegation (fun z => c819 a0 a9 a2 a8 b6 z b4 b2 a5 a4 a7 a11 a6 b3 a10 b5 a3 b1)
    have b12 : ¬ v23 := un3x1 c55 a3 b10
    exact c300 b11 b12 b8 g14
  have c822 : v31 → v0 → v89 → v127 → False := fun a0 a1 a2 a3 => by
    have b0 : ¬ v86 := un3x0 c273 a3 g17
    have b1 : ¬ v61 := un3x0 c582 a3 g17
    have b2 : v52 := up4x1 c631 g4 b0 g14
    have b3 : v64 := up3x1 c691 b2 a2
    have b4 : ¬ v23 := un3x1 c55 a1 b3
    exact c300 a0 b4 b1 g14
  have c823 : v31 → (¬ v261) → (¬ v200) → v0 → v226 → (¬ v172) → (¬ v54) → (¬ v198) → (¬ v24) → (¬ v173) → (¬ v87) → (¬ v6) → v128 → v103 → v89 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v127 := un4x3 c822 a0 a3 a14
    have b1 : v86 := up4x1 c429 a13 b0 a5
    have b2 : ¬ v52 := un3x0 c332 b1 a12
    have b3 : ¬ v4 := un4x0 c587 a11 b2 a10
    have b4 : v43 := fromNegation (fun z => c816 z a7 a2 a1 b3)
    have b5 : v138 := up4x3 c106 g4 b2 a10
    have b6 : v136 := up4x3 c294 g4 b2 a10
    have b7 : v69 := up4x2 c540 b4 a8 a5
    have b8 : v79 := up3x1 c553 b7 g17
    have b9 : v222 := up4x3 c728 b5 b0 a9
    have b10 : ¬ v174 := un3x1 c272 b7 a4
    have b11 : ¬ v26 := un3x1 c317 a3 b8
    have b12 : ¬ v204 := un4x1 c485 b6 b0 b10
    have b13 : v252 := up4x1 c281 b12 g13 a1
    have b14 : ¬ v81 := un3x0 c316 b9 b13
    have b15 : v104 := up4x2 c336 g4 a6 b12
    exact c16 a0 b15 b11 b14
  have c824 : (¬ v261) → (¬ v6) → (¬ v200) → (¬ v173) → (¬ v172) → v226 → (¬ v96) → (¬ v127) → (¬ v198) → (¬ v24) → (¬ v87) → v128 → v103 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v86 := up4x1 c429 a12 a7 a4
    have b1 : ¬ v52 := un3x0 c332 b0 a11
    have b2 : ¬ v4 := un4x0 c587 a1 b1 a10
    have b3 : v43 := fromNegation (fun z => c816 z a8 a2 a0 b2)
    have b4 : v138 := up4x3 c106 g4 b1 a10
    have b5 : v136 := up4x3 c294 g4 b1 a10
    have b6 : v140 := up4x3 c296 g4 b1 a10
    have b7 : v90 := up4x3 c451 b3 g4 b1
    have b8 : v69 := up4x2 c540 b3 a9 a4
    have b9 : ¬ v152 := un4x1 c643 b7 a6 a3
    have b10 : v163 := up4x1 c670 b6 g13 a0
    have b11 : v222 := up4x3 c728 b4 a7 a3
    have b12 : ¬ v174 := un3x1 c272 b8 a5
    have b13 : ¬ v204 := un4x1 c485 b5 a7 b12
    have b14 : v252 := up4x1 c281 b13 g13 a0
    have b15 : ¬ v238 := un3x1 c700 g12 b14
    have b16 : v254 := up4x3 c531 b6 b9 b15
    have b17 : v227 := up4x2 c355 b11 b16 a0
    have b18 : ¬ v175 := un3x1 c425 b8 b17
    have b19 : ¬ v93 := un4x0 c67 b10 a6 b18
    have b20 : ¬ v209 := un4x1 c308 b4 a7 b18
    have b21 : ¬ v19 := un4x0 c583 a1 b1 b19
    exact c304 b21 b20 g13 a0
  have c825 : v237 → (¬ v61) → (¬ v98) → (¬ v238) → (¬ v23) → (¬ v209) → (¬ v200) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : v46 := up4x0 c1 a5 g13 a7
    have b1 : v106 := up4x0 c75 a5 g13 a7
    have b2 : v43 := up3x0 c378 b0 a6
    have b3 : v181 := up4x2 c621 b1 a2 a3
    have b4 : v129 := up4x3 c647 b2 a4 a1
    exact c86 b4 b3 a0
  have c826 : v209 → (¬ v31) → v237 → (¬ v261) → v104 → (¬ v88) → v43 → (¬ v98) → (¬ v238) → v168 → v89 → (¬ v23) → (¬ v142) → (¬ v61) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : v63 := up4x2 c68 a6 a11 a12
    have b1 : v29 := up4x1 c113 a6 a5 a12
    have b2 : ¬ v1 := un3x0 c479 b1 a10
    have b3 : v129 := up4x3 c647 a6 a11 a13
    have b4 : ¬ v181 := un3x1 c86 b3 a2
    have b5 : ¬ v106 := un4x0 c621 a7 b4 a8
    have b6 : v239 := up4x3 c77 a9 a0 b4
    have b7 : v210 := up4x3 c518 b2 a1 b5
    have b8 : v227 := up4x2 c657 b7 g22 a3
    have b9 : ¬ v255 := un3x2 c733 g12 b6
    have b10 : v205 := up4x1 c427 b7 b9 a3
    have b11 : ¬ v146 := un3x1 c536 b0 b8
    exact c96 a4 b10 a5 b11
  have c827 : (¬ v261) → v252 → v127 → (¬ v96) → (¬ v54) → (¬ v6) → (¬ v173) → v97 → (¬ v31) → (¬ v198) → (¬ v200) → (¬ v88) → v168 → (¬ v98) → v237 → v89 → (¬ v23) → (¬ v142) → (¬ v61) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have b0 : ¬ v238 := un3x1 c700 g12 a1
    have b1 : v209 := fromNegation (fun z => c825 a14 a18 a13 b0 a16 z a10 a0)
    have b2 : ¬ v204 := un4x0 c81 a1 g10 a19
    have b3 : v104 := up4x2 c336 g4 a4 b2
    have b4 : ¬ v43 := fun z => c826 b1 a8 a14 a0 b3 a11 z a13 b0 a12 a15 a16 a17 a18
    have b5 : v4 := up4x0 c136 b4 a9 b0
    have b6 : v254 := up4x3 c630 b4 a9 b0
    have b7 : v1 := up3x0 c120 b5 a8
    have b8 : ¬ v30 := un3x1 c529 b7 a7
    have b9 : v222 := up4x3 c168 b8 a3 a6
    have b10 : v227 := up4x2 c355 b9 b6 a0
    have b11 : ¬ v175 := un3x1 c567 a2 b10
    have b12 : ¬ v106 := un4x0 c44 b1 a3 b11
    have b13 : ¬ v51 := un4x0 c313 b8 a3 b11
    have b14 : ¬ v5 := un4x0 c386 a5 a4 b12
    exact c271 b14 b13 g13 a0
  have c828 : (¬ v261) → (¬ v173) → (¬ v200) → (¬ v142) → (¬ v216) → v0 → v226 → (¬ v172) → (¬ v87) → v128 → v135 → (¬ v178) → (¬ v149) → v141 → (¬ v62) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : v221 := up4x3 c365 g2 g0 a1
    have b1 : ¬ v250 := un3x1 c502 b0 g9
    have b2 : v103 := fromNegation (fun z => c814 z a1 a2 b1 a11 a0 a5 a4 a7 a9 a8 a12 a13 a10 a3 a14 a6)
    have b3 : v97 := up4x2 c388 b2 g0 a11
    have b4 : v89 := up4x2 c505 b2 g0 a12
    have b5 : ¬ v54 := un3x0 c732 b2 g0
    have b6 : ¬ v198 := fun z => c815 a0 z a2 a1 a3 a5 b0 b4 b2 a10
    have b7 : v237 := up3x2 c334 b6 g0
    have b8 : ¬ v96 := fun z => c821 a0 z a2 a5 b0 a4 b4 a6 b5 a3 b6 b7 a1 a8 a9 b2 a7
    have b9 : v53 := up4x1 c597 g4 b8 a7
    have b10 : ¬ v6 := un3x0 c662 b9 b3
    have b11 : v70 := up3x1 c116 b9 b3
    have b12 : ¬ v98 := un3x1 c459 b9 g11
    have b13 : ¬ v24 := un3x1 c646 a5 b11
    have b14 : ¬ v31 := fun z => c823 z a0 a2 a5 a6 a7 b5 b6 b13 a1 a8 b10 a9 b2 b4
    have b15 : v127 := fromNegation (fun z => c824 a0 b10 a2 a1 a7 a6 b8 z b6 b13 a8 a9 b2)
    have b16 : ¬ v86 := un3x0 c273 b15 g17
    have b17 : ¬ v174 := un3x1 c506 b15 a6
    have b18 : ¬ v61 := un3x0 c582 b15 g17
    have b19 : v52 := up4x1 c631 g4 b16 g14
    have b20 : v64 := up3x1 c691 b19 b4
    have b21 : ¬ v88 := un2x0 c792 b15
    have b22 : ¬ v23 := un3x1 c55 a5 b20
    have b23 : v168 := up4x3 c214 b22 b18 g14
    have b24 : ¬ v252 := fun z => c827 a0 z b15 b8 b5 b10 a1 b3 b14 b6 a2 b21 b23 b12 b7 b4 b22 a3 b18 a4
    have b25 : v21 := up4x0 c3 b24 g13 a0
    have b26 : v204 := up4x0 c281 b24 g13 a0
    have b27 : v106 := up4x3 c739 b25 b10 b5
    have b28 : ¬ v206 := fun z => c748 z a0 b27 b15 b8
    have b29 : ¬ v104 := un4x0 c114 b26 b8 b17
    exact c344 b10 b5 b29 b28
  have c829 : (¬ v261) → (¬ v198) → (¬ v200) → v103 → (¬ v69) → (¬ v172) → (¬ v87) → v0 → v128 → v53 → (¬ v127) → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v97 := up4x2 c388 a3 g0 a11
    have b1 : v86 := up4x1 c429 a3 a10 a5
    have b2 : ¬ v6 := un3x0 c662 a9 b0
    have b3 : v70 := up3x1 c116 a9 b0
    have b4 : ¬ v52 := un3x0 c332 b1 a8
    have b5 : ¬ v4 := un4x0 c587 b2 b4 a6
    have b6 : ¬ v24 := un3x1 c646 a7 b3
    have b7 : v43 := fromNegation (fun z => c816 z a1 a2 a0 b5)
    exact c540 b7 b6 a4 a5
  have c830 : (¬ v69) → v0 → (¬ v200) → (¬ v178) → (¬ v198) → (¬ v261) → (¬ v172) → (¬ v87) → v128 → (¬ v216) → v173 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : v237 := up3x2 c334 a4 g0
    have b1 : v221 := up3x1 c46 g24 b0
    have b2 : ¬ v127 := un3x0 c297 a10 b1
    have b3 : ¬ v96 := un3x0 c674 a10 b1
    have b4 : v53 := up4x1 c597 g4 b3 a6
    have b5 : ¬ v34 := fun z => c774 z a0 a2 a3 a1 b4 a6
    have b6 : ¬ v103 := fun z => c829 a5 a4 a2 z a0 a6 a7 a1 a8 b4 b2 a3
    have b7 : v54 := up4x1 c260 g4 b6 a2
    have b8 : v124 := up4x1 c673 b5 g13 a5
    have b9 : v74 := up2x0 c771 b7
    have b10 : ¬ v25 := un3x1 c579 a1 b9
    have b11 : v102 := up4x1 c627 b8 g10 a9
    exact c813 b6 a4 a2 a1 b10 a3 a0 a5 b11
  have c831 : v244 → v127 → v173 → False := fun a0 a1 a2 => by
    have b0 : ¬ v221 := un3x2 c297 a1 a2
    have b1 : v250 := up4x3 c244 g1 a0 b0
    have b2 : ¬ v229 := un3x0 c589 b1 g9
    have b3 : v213 := up4x2 c692 g0 g10 b2
    exact c734 a1 g17 b3
  have c832 : v31 → v209 → (¬ v87) → v141 → v173 → (¬ v239) → v124 → (¬ v261) → (¬ v200) → (¬ v25) → (¬ v178) → v221 → v0 → v102 → (¬ v23) → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have b0 : v63 := up4x3 c473 a0 a13 a14
    have b1 : v24 := up4x2 c628 a0 a13 a15
    have b2 : ¬ v70 := un3x2 c646 a12 b1
    have b3 : ¬ v143 := un3x1 c348 b0 a11
    have b4 : ¬ v75 := un4x0 c481 g0 b2 a10
    have b5 : v246 := up4x3 c232 a9 b4 a8
    have b6 : v255 := up4x2 c36 b5 a5 a7
    have b7 : ¬ v223 := un3x1 c145 a4 b6
    have b8 : ¬ v138 := un4x0 c513 a1 b3 b7
    have b9 : v88 := up4x1 c517 a6 b3 b7
    have b10 : ¬ v52 := un3x0 c23 b9 a3
    exact c106 g4 b10 a2 b8
  have c833 : (¬ v261) → (¬ v63) → (¬ v200) → (¬ v103) → (¬ v111) → (¬ v223) → v102 → (¬ v7) → v1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v11 := un4x0 c147 a6 a7 a1
    have b1 : ¬ v32 := un4x1 c477 a8 a7 a1
    have b2 : ¬ v5 := un4x0 c491 b0 a3 a2
    have b3 : ¬ v51 := un4x0 c675 b1 a4 a5
    exact c271 b2 b3 g13 a0
  have c834 : (¬ v103) → v141 → (¬ v200) → (¬ v261) → (¬ v87) → v173 → (¬ v239) → (¬ v178) → v0 → (¬ v69) → v244 → v128 → (¬ v127) → (¬ v216) → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v106 := un3x1 c680 a0 a2
    have b1 : v209 := up4x1 c75 b0 g13 a3
    have b2 : v54 := up4x1 c260 g4 a0 a2
    have b3 : v53 := up3x0 c490 b2 g15
    have b4 : v74 := up2x0 c771 b2
    have b5 : ¬ v34 := fun z => c774 z a9 a2 a7 a8 b3 a14
    have b6 : v55 := up3x1 c394 b2 b4
    have b7 : ¬ v25 := un3x1 c579 a8 b4
    have b8 : v124 := up4x1 c673 b5 g13 a3
    have b9 : v102 := up4x1 c627 b8 g10 a13
    have b10 : v61 := up4x2 c18 b2 b9 a12
    have b11 : ¬ v177 := un3x2 c92 b10 a11
    have b12 : ¬ v7 := un3x0 c224 b10 a11
    have b13 : ¬ v23 := un3x0 c554 b10 a11
    have b14 : ¬ v213 := un3x2 c13 a5 b11
    have b15 : v229 := up4x3 c692 g0 g10 b14
    have b16 : ¬ v250 := un3x1 c589 b15 g9
    have b17 : v221 := up4x2 c244 g1 a10 b16
    have b18 : ¬ v111 := un3x1 c470 b6 b17
    have b19 : ¬ v31 := fun z => c832 z b1 a4 a1 a5 a6 b8 a3 a2 b7 a7 b17 a8 b9 b13 a9
    have b20 : v246 := up4x3 c166 b19 a0 a2
    have b21 : v1 := up4x0 c620 b19 a0 a2
    have b22 : v255 := up4x2 c36 b20 a6 a3
    have b23 : ¬ v223 := un3x1 c145 a5 b22
    have b24 : v63 := fromNegation (fun z => c833 a3 z a2 a0 b18 b23 b9 b12 b21)
    have b25 : ¬ v143 := un3x1 c348 b24 b17
    have b26 : ¬ v138 := un4x0 c513 b1 b25 b23
    have b27 : v88 := up4x1 c517 b8 b25 b23
    have b28 : ¬ v52 := un3x0 c23 b27 a1
    exact c106 g4 b28 a4 b26
  have c835 : v244 → v138 → v53 → v88 → v173 → v209 → (¬ v239) → (¬ v261) → (¬ v200) → (¬ v69) → (¬ v172) → (¬ v87) → (¬ v52) → v0 → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : v70 := up3x1 c116 a2 a14
    have b1 : ¬ v177 := un3x2 c380 a2 a14
    have b2 : ¬ v24 := un3x1 c646 a13 b0
    have b3 : ¬ v6 := un3x0 c662 a2 a14
    have b4 : ¬ v213 := un3x2 c13 a4 b1
    have b5 : ¬ v43 := un4x0 c540 b2 a9 a10
    have b6 : ¬ v4 := un4x0 c587 b3 a12 a11
    have b7 : v229 := up4x3 c692 g0 g10 b4
    have b8 : v246 := up4x3 c312 b6 b5 a8
    have b9 : ¬ v250 := un3x1 c589 b7 g9
    have b10 : v255 := up4x2 c36 b8 a6 a7
    have b11 : ¬ v223 := un3x1 c145 a4 b10
    have b12 : v221 := up4x2 c244 g1 a0 b9
    have b13 : ¬ v143 := un3x1 c439 a3 b12
    exact c513 a1 a5 b13 b11
  have c836 : v244 → v96 → v173 → False := fun a0 a1 a2 => by
    have b0 : ¬ v221 := un3x2 c674 a1 a2
    have b1 : v250 := up4x3 c244 g1 a0 b0
    have b2 : ¬ v229 := un3x0 c589 b1 g9
    have b3 : v213 := up4x2 c692 g0 g10 b2
    exact c726 a1 g17 b3
  have c837 : (¬ v261) → (¬ v200) → v226 → (¬ v215) → False := fun a0 a1 a2 a3 => by
    have b0 : v244 := up4x1 c731 a1 g13 a0
    have b1 : v233 := up4x3 c295 g1 b0 g8
    have b2 : v236 := up3x1 c306 b1 g9
    have b3 : ¬ v172 := un3x0 c463 g1 b0
    have b4 : ¬ v142 := un3x0 c501 g1 b0
    have b5 : ¬ v80 := un3x0 c544 g1 b0
    have b6 : ¬ v149 := un3x0 c696 b1 g9
    have b7 : ¬ v178 := un3x0 c710 b1 g9
    have b8 : ¬ v216 := un3x1 c33 g17 b2
    have b9 : v0 := fromNegation (fun z => c767 b0 z b3 b5 b8 a0 a1 b7 a2 a3)
    have b10 : v135 := fromNegation (fun z => c805 z a0 a1 b8 a3 b3 b6 b9 b7 a2 b4 b0)
    have b11 : ¬ v87 := un3x0 c29 b10 g0
    have b12 : v141 := up4x2 c117 b10 g0 g8
    have b13 : ¬ v62 := un3x0 c153 b10 g0
    have b14 : v128 := up4x2 c615 b10 g0 b7
    have b15 : v173 := fromNegation (fun z => c828 a0 z a1 b4 b8 b9 a2 b3 b11 b14 b10 b7 b6 b12 b13)
    have b16 : ¬ v127 := un3x1 c831 b0 b15
    have b17 : ¬ v96 := un3x1 c836 b0 b15
    have b18 : v53 := up4x1 c597 g4 b17 b3
    have b19 : ¬ v69 := un3x1 c766 b0 b15
    have b20 : v198 := fromNegation (fun z => c830 b19 b9 a1 b7 z a0 b3 b11 b14 b8 b15)
    have b21 : ¬ v239 := un3x2 c444 g2 b20
    have b22 : v103 := fromNegation (fun z => c834 z b12 a1 a0 b11 b15 b21 b7 b9 b19 b0 b14 b16 b8 b3)
    have b23 : v97 := up4x2 c388 b22 g0 b7
    have b24 : v86 := up4x1 c429 b22 b16 b3
    have b25 : v70 := up3x1 c116 b18 b23
    have b26 : ¬ v52 := un3x0 c332 b24 b14
    have b27 : v88 := up4x2 c611 g4 b26 b4
    have b28 : ¬ v24 := un3x1 c646 b9 b25
    have b29 : v138 := up4x3 c106 g4 b26 b11
    have b30 : ¬ v43 := un4x0 c540 b28 b19 b3
    have b31 : ¬ v209 := fun z => c835 b0 b29 b18 b27 b15 z b21 a0 a1 b19 b3 b11 b26 b9 b23
    have b32 : v46 := up4x0 c1 b31 g13 a0
    exact c378 b30 b32 a1
  have c838 : v200 → v173 → v135 → v88 → (¬ v222) → (¬ v178) → v61 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v143 := up4x2 c59 a2 a0 a4
    have b1 : ¬ v221 := un3x2 c439 a3 b0
    have b2 : v128 := up4x2 c615 a2 g0 a5
    have b3 : ¬ v177 := un3x2 c92 a6 b2
    have b4 : ¬ v213 := un3x2 c13 a1 b3
    have b5 : ¬ v192 := un3x1 c138 g10 b4
    have b6 : v249 := up4x3 c196 a0 b5 b1
    have b7 : v229 := up4x3 c692 g0 g10 b4
    have b8 : v250 := up3x1 c150 b6 g23
    exact c589 b7 b8 g9
  have c839 : (¬ v202) → v200 → (¬ v222) → v97 → v88 → v53 → (¬ v135) → v49 → (¬ v69) → v134 → v173 → v0 → v111 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v70 := up3x1 c116 a5 a3
    have b1 : ¬ v177 := un3x2 c380 a5 a3
    have b2 : ¬ v24 := un3x1 c646 a11 b0
    have b3 : ¬ v6 := un3x0 c662 a5 a3
    have b4 : ¬ v213 := un3x2 c13 a10 b1
    have b5 : ¬ v192 := un3x1 c138 g10 b4
    have b6 : ¬ v36 := un4x0 c222 a9 b2 a8
    have b7 : v2 := up4x0 c225 b6 a6 a0
    have b8 : v229 := up4x3 c692 g0 g10 b4
    have b9 : ¬ v250 := un3x1 c589 b8 g9
    have b10 : ¬ v249 := un3x0 c150 b9 g23
    have b11 : v221 := up4x2 c196 a1 b5 b10
    have b12 : ¬ v143 := un3x1 c439 a4 b11
    have b13 : ¬ v55 := un3x0 c470 a12 b11
    have b14 : ¬ v37 := un4x1 c718 b7 b3 b13
    exact c83 a7 b14 b12 a2
  have c840 : v200 → v96 → v173 → False := fun a0 a1 a2 => by
    have b0 : ¬ v221 := un3x2 c674 a1 a2
    have b1 : ¬ v213 := un3x2 c726 a1 g17
    have b2 : ¬ v192 := un3x1 c138 g10 b1
    have b3 : v249 := up4x3 c196 a0 b2 b0
    have b4 : v229 := up4x3 c692 g0 g10 b1
    have b5 : v250 := up3x1 c150 b3 g23
    exact c589 b4 b5 g9
  have c841 : (¬ v261) → (¬ v55) → (¬ v52) → (¬ v6) → (¬ v36) → v20 → v53 → v111 → (¬ v222) → v200 → v49 → (¬ v69) → v134 → v173 → v0 → v97 → v61 → (¬ v178) → v221 → v42 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have b0 : v88 := up4x3 c693 a19 g4 a2
    have b1 : ¬ v135 := fun z => c838 a9 a13 z b0 a8 a17 a16
    have b2 : v202 := fromNegation (fun z => c839 z a9 a8 a15 b0 a6 b1 a10 a11 a12 a13 a14 a7)
    have b3 : v87 := up4x2 c226 g4 a2 b1
    have b4 : v209 := up4x1 c321 b2 g13 a0
    have b5 : ¬ v143 := un3x1 c439 b0 a18
    have b6 : ¬ v138 := un3x1 c575 b3 b4
    have b7 : v37 := up4x1 c83 a10 b5 a8
    have b8 : v2 := up4x1 c550 a5 a4 b6
    exact c718 b8 b7 a3 a1
  have c842 : (¬ v261) → v53 → v173 → v49 → v0 → v200 → (¬ v216) → v134 → v97 → v103 → (¬ v69) → v198 → (¬ v24) → v221 → (¬ v178) → (¬ v36) → (¬ v6) → v20 → v42 → v184 → (¬ v127) → (¬ v149) → (¬ v26) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 => by
    have b0 : ¬ v238 := un3x2 c624 g2 a11
    have b1 : ¬ v244 := un3x2 c707 g2 a5
    have b2 : v118 := up4x0 c374 b1 g13 a0
    have b3 : v252 := up4x1 c437 b0 g13 a0
    have b4 : ¬ v222 := un3x1 c52 a2 b3
    have b5 : v81 := up4x2 c165 a3 a22 b4
    have b6 : v111 := up4x2 c200 a9 a5 b4
    have b7 : ¬ v55 := un3x0 c470 b6 a13
    have b8 : v64 := up4x2 c48 b5 a13 a21
    have b9 : ¬ v23 := un3x1 c55 a4 b8
    have b10 : v61 := up4x2 c142 a18 b9 a20
    have b11 : ¬ v130 := un3x1 c351 b10 a19
    have b12 : v52 := fromNegation (fun z => c841 a0 b7 z a16 a15 a17 a1 b6 b4 a5 a3 a10 a7 a2 a4 a8 b10 a14 a13 a18)
    have b13 : ¬ v87 := un3x1 c198 b12 a7
    have b14 : v86 := up4x2 c247 a9 a11 b11
    have b15 : ¬ v128 := un3x2 c332 b12 b14
    have b16 : ¬ v143 := un4x0 c405 a13 b15 a14
    have b17 : ¬ v135 := un4x0 c615 g0 b15 a14
    have b18 : v88 := up4x1 c126 b2 b16 b4
    have b19 : ¬ v29 := un4x0 c194 b18 a12 a10
    have b20 : v202 := up4x3 c551 b19 b13 b17
    have b21 : v138 := up4x3 c581 a3 b19 b13
    have b22 : ¬ v141 := un3x2 c23 b12 b18
    have b23 : ¬ v209 := un4x1 c309 b21 b22 a6
    exact c321 b20 b23 g13 a0
  have c843 : v226 → v200 → v103 → v121 → (¬ v127) → (¬ v86) → v61 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v132 := up4x3 c578 a2 a1 a5
    have b1 : ¬ v189 := un3x2 c711 a6 b0
    have b2 : v174 := up4x3 c730 a3 a5 a4
    exact c417 b2 b1 a0
  have c844 : v226 → v200 → v42 → v173 → v53 → (¬ v240) → (¬ v261) → (¬ v149) → (¬ v178) → (¬ v216) → (¬ v25) → v49 → v0 → v134 → v103 → v20 → v56 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : v97 := up4x2 c388 a14 g0 a8
    have b1 : v109 := up4x2 c548 a14 g0 g8
    have b2 : v79 := up3x1 c637 a16 b1
    have b3 : ¬ v6 := un3x0 c662 a4 b0
    have b4 : v70 := up3x1 c116 a4 b0
    have b5 : ¬ v26 := un3x1 c317 a12 b2
    have b6 : ¬ v177 := un3x2 c380 a4 b0
    have b7 : ¬ v24 := un3x1 c646 a12 b4
    have b8 : ¬ v213 := un3x2 c13 a3 b6
    have b9 : ¬ v192 := un3x1 c138 g10 b8
    have b10 : v229 := up4x3 c692 g0 g10 b8
    have b11 : ¬ v250 := un3x1 c589 b10 g9
    have b12 : ¬ v249 := un3x0 c150 b11 g23
    have b13 : v221 := up4x2 c196 a1 b9 b12
    have b14 : ¬ v127 := un3x0 c297 a3 b13
    have b15 : v184 := up4x2 c478 g2 a1 b12
    have b16 : ¬ v69 := un3x0 c507 a3 b13
    have b17 : ¬ v36 := un4x0 c222 a13 b7 b16
    have b18 : ¬ v198 := fun z => c842 a6 a4 a3 a11 a12 a1 a9 a13 b0 a14 b16 z b7 b13 a8 b17 b3 a15 a2 b15 b14 a7 b5
    have b19 : v75 := up4x1 c76 a10 b18 a5
    have b20 : v135 := up4x1 c236 b17 b18 a5
    have b21 : v64 := up4x2 c239 b19 g0 a7
    have b22 : v237 := up3x2 c334 b18 g0
    have b23 : v204 := up3x2 c561 b18 a1
    have b24 : v128 := up4x2 c615 b20 g0 a8
    have b25 : ¬ v87 := un3x0 c29 b20 g0
    have b26 : ¬ v23 := un3x1 c55 a12 b21
    have b27 : ¬ v252 := un4x1 c81 b23 g10 a9
    have b28 : v61 := up4x2 c142 a2 b26 b14
    have b29 : v121 := up4x0 c580 b27 g13 a6
    have b30 : v86 := fromNegation (fun z => c843 a0 a1 a14 b29 b14 z b28)
    have b31 : ¬ v52 := un3x0 c332 b30 b24
    have b32 : ¬ v4 := un4x0 c587 b3 b31 b25
    have b33 : v88 := up4x3 c693 a2 g4 b31
    have b34 : ¬ v142 := un3x1 c87 b33 g1
    have b35 : v140 := up4x3 c296 g4 b31 b25
    have b36 : v43 := up4x1 c361 b32 b18 a5
    have b37 : v217 := up4x2 c387 b35 b34 a5
    have b38 : v172 := up4x3 c540 b36 b7 b16
    exact c614 b38 b37 b22
  have c845 : v0 → (¬ v69) → v102 → (¬ v178) → (¬ v198) → (¬ v240) → (¬ v103) → (¬ v25) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : v31 := up4x0 c38 a6 a4 a5
    have b1 : v75 := up4x1 c76 a7 a4 a5
    have b2 : v70 := up4x2 c481 b1 g0 a3
    have b3 : v24 := up4x2 c628 b0 a2 a1
    exact c646 a0 b3 b2
  have c846 : (¬ v261) → v221 → v173 → (¬ v70) → (¬ v52) → v76 → v134 → v93 → (¬ v6) → v49 → v153 → (¬ v178) → (¬ v135) → v62 → v53 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v97 := un3x2 c116 a14 a3
    have b1 : ¬ v90 := un4x0 c454 a10 b0 a11
    have b2 : ¬ v203 := un4x1 c521 a5 a3 a11
    have b3 : ¬ v137 := un4x1 c618 a13 a3 a11
    have b4 : v156 := up4x3 c398 a8 a4 b1
    have b5 : v202 := up3x2 c438 a12 b4
    have b6 : v163 := up4x1 c687 b4 g13 a0
    have b7 : ¬ v205 := un3x1 c705 b2 g21
    have b8 : v255 := up4x2 c379 b5 b7 a0
    have b9 : v36 := up4x1 c741 a9 b3 g25
    have b10 : ¬ v223 := un3x1 c145 a2 b8
    have b11 : v55 := up4x3 c267 b9 a6 g4
    have b12 : ¬ v111 := un3x1 c470 b11 a1
    exact c141 a7 b6 b12 b10
  have c847 : (¬ v138) → (¬ v216) → (¬ v222) → (¬ v261) → (¬ v6) → v49 → v221 → v154 → (¬ v52) → v37 → (¬ v29) → v20 → v93 → (¬ v69) → v134 → v0 → (¬ v135) → v173 → v153 → (¬ v178) → v76 → v62 → v53 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 => by
    have b0 : v70 := fromNegation (fun z => c846 a3 a6 a17 z a8 a20 a14 a12 a4 a5 a18 a19 a16 a21 a22)
    have b1 : ¬ v24 := un3x1 c646 a15 b0
    have b2 : ¬ v36 := un4x0 c222 a14 b1 a13
    have b3 : v2 := up4x1 c550 a11 b2 a0
    have b4 : v1 := up3x0 c644 b3 a10
    have b5 : v55 := up4x3 c718 b3 a9 a4
    have b6 : ¬ v111 := un3x1 c470 b5 a6
    have b7 : v32 := up4x1 c663 a5 b6 a2
    have b8 : ¬ v90 := un4x0 c412 a7 b6 a2
    have b9 : ¬ v109 := un3x2 c418 b4 b7
    have b10 : ¬ v163 := un4x1 c495 a12 b9 a1
    have b11 : ¬ v156 := un4x0 c687 b10 g13 a3
    exact c398 a4 a8 b8 b11
  have c848 : v236 → (¬ v261) → v37 → (¬ v178) → (¬ v222) → (¬ v216) → (¬ v52) → v102 → v134 → v49 → v209 → v154 → v221 → v53 → (¬ v29) → v20 → v93 → (¬ v69) → v0 → (¬ v135) → v173 → v153 → v76 → (¬ v23) → v87 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => by
    have b0 : ¬ v138 := un3x1 c575 a24 a10
    have b1 : v62 := up4x2 c440 a9 a23 b0
    have b2 : v6 := fromNegation (fun z => c847 b0 a5 a4 a1 z a9 a12 a11 a6 a2 a14 a15 a16 a17 a8 a18 a19 a20 a21 a3 a22 b1 a13)
    have b3 : ¬ v54 := un3x1 c399 b2 a7
    have b4 : v106 := up4x3 c539 a9 g4 b3
    have b5 : ¬ v97 := un3x2 c662 b2 a13
    have b6 : v180 := up4x3 c43 b4 a10 b5
    have b7 : v109 := up4x2 c45 b4 a10 a5
    have b8 : ¬ v55 := un3x1 c455 b2 b7
    have b9 : ¬ v70 := un3x0 c594 b6 a0
    have b10 : ¬ v137 := un4x1 c618 b1 b9 a3
    have b11 : v36 := up4x1 c741 a9 b10 g25
    exact c267 b11 a8 g4 b8
  have c849 : (¬ v103) → (¬ v222) → v221 → v154 → v74 → v102 → (¬ v52) → (¬ v261) → v134 → (¬ v178) → v236 → (¬ v216) → v53 → v49 → v20 → (¬ v69) → v0 → v173 → v153 → v76 → v200 → v42 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have b0 : ¬ v29 := un3x1 c651 g4 a6
    have b1 : v88 := up4x3 c693 a21 g4 a6
    have b2 : v93 := up4x3 c159 a13 g4 a6
    have b3 : ¬ v23 := un3x1 c205 g4 b0
    have b4 : ¬ v143 := un3x1 c439 b1 a2
    have b5 : ¬ v135 := un4x0 c59 a20 b4 a1
    have b6 : v37 := up4x1 c83 a13 b4 a1
    have b7 : v87 := up4x2 c226 g4 a6 b5
    have b8 : ¬ v209 := fun z => c848 a10 a7 b6 a9 a1 a11 a6 a5 a8 a13 z a3 a2 a12 b0 a14 b2 a15 a16 b5 a17 a18 a19 b3 b7
    have b9 : ¬ v202 := un4x0 c321 b8 g13 a7
    have b10 : ¬ v156 := un3x1 c438 b5 b9
    have b11 : v54 := up4x1 c677 g4 a0 b9
    have b12 : v55 := up3x1 c394 b11 a4
    have b13 : ¬ v6 := un3x0 c399 b11 a5
    have b14 : ¬ v111 := un3x1 c470 b12 a2
    have b15 : v90 := up4x2 c398 b13 a6 b10
    exact c412 b15 a3 b14 a1
  have c850 : v49 → v0 → (¬ v178) → v221 → (¬ v87) → (¬ v222) → (¬ v69) → v102 → (¬ v103) → v74 → (¬ v127) → (¬ v209) → (¬ v135) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : v106 := up4x0 c75 a11 g13 a13
    have b1 : ¬ v202 := un4x0 c321 a11 g13 a13
    have b2 : v29 := up4x0 c551 a4 a12 b1
    have b3 : v54 := up4x1 c677 g4 a8 b1
    have b4 : v61 := up4x2 c18 b3 a7 a10
    have b5 : v55 := up3x1 c394 b3 a9
    have b6 : ¬ v111 := un3x1 c470 b5 a3
    have b7 : ¬ v23 := un3x1 c610 a1 b4
    have b8 : v32 := up4x1 c663 a0 b6 a5
    have b9 : v105 := up3x0 c93 b0 g25
    have b10 : v70 := up4x2 c480 b3 b9 a2
    have b11 : ¬ v24 := un3x1 c646 a1 b10
    have b12 : ¬ v88 := un4x1 c194 b2 b11 a6
    have b13 : v143 := up4x2 c287 b0 b12 a5
    have b14 : ¬ v63 := un3x0 c348 b13 a3
    have b15 : v128 := up4x2 c405 b13 a3 a2
    have b16 : ¬ v31 := un4x0 c473 a7 b7 b14
    have b17 : ¬ v7 := un3x0 c224 b4 b15
    have b18 : v1 := up4x0 c464 b16 a8 b1
    exact c477 b18 b8 b17 b14
  have c851 : (¬ v31) → v61 → (¬ v86) → (¬ v1) → (¬ v261) → v20 → v209 → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : v202 := up4x3 c464 a3 a0 a7
    have b1 : v106 := up4x3 c636 a5 a3 a0
    have b2 : v133 := up4x3 c685 b1 a6 a2
    have b3 : v190 := up4x2 c254 g2 b0 a4
    exact c601 a1 b2 b3
  have c852 : v209 → (¬ v86) → v61 → v221 → (¬ v63) → v49 → v74 → (¬ v103) → (¬ v222) → (¬ v31) → v20 → (¬ v261) → v128 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v7 := un3x0 c224 a2 a12
    have b1 : v1 := fromNegation (fun z => c851 a9 a2 a1 z a11 a10 a0 a7)
    have b2 : ¬ v32 := un4x1 c477 b1 b0 a4
    have b3 : v111 := up4x2 c663 a5 b2 a8
    have b4 : ¬ v55 := un3x0 c470 b3 a3
    have b5 : ¬ v54 := un3x0 c394 b4 a6
    have b6 : v106 := up4x3 c539 a5 g4 b5
    have b7 : v202 := up4x3 c677 g4 b5 a7
    have b8 : v133 := up4x3 c685 b6 a0 a1
    have b9 : v190 := up4x2 c254 g2 b7 a11
    exact c601 a2 b8 b9
  have c853 : v209 → (¬ v222) → v49 → v221 → v56 → v0 → (¬ v149) → (¬ v61) → (¬ v216) → v42 → (¬ v127) → v102 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : ¬ v54 := un4x0 c18 a11 a7 a10
    have b1 : v23 := up4x1 c142 a9 a7 a10
    have b2 : v106 := up4x3 c539 a2 g4 b0
    have b3 : v109 := up4x2 c45 b2 a0 a8
    have b4 : ¬ v64 := un3x2 c55 a5 b1
    have b5 : v79 := up3x1 c637 a4 b3
    have b6 : ¬ v81 := un4x0 c48 a3 b4 a6
    have b7 : v26 := up4x1 c165 a2 b6 a1
    exact c317 a5 b7 b5
  have c854 : v88 → (¬ v69) → v0 → v52 → v117 → (¬ v178) → v209 → (¬ v87) → v49 → (¬ v247) → (¬ v23) → (¬ v216) → (¬ v6) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : ¬ v141 := un3x2 c23 a3 a0
    have b1 : ¬ v138 := un4x0 c309 a6 b0 a11
    have b2 : v62 := up4x2 c440 a8 a10 b1
    have b3 : v29 := up4x1 c581 a8 a7 b1
    have b4 : v24 := up4x2 c194 b3 a0 a1
    have b5 : ¬ v70 := un3x2 c646 a2 b4
    have b6 : ¬ v57 := un4x0 c403 a4 b5 a5
    have b7 : ¬ v137 := un4x1 c618 b2 b5 a5
    have b8 : ¬ v119 := un4x0 c359 a7 b7 g21
    exact c402 a12 b6 b8 a9
  have c855 : (¬ v103) → v74 → (¬ v222) → v49 → v0 → (¬ v6) → v20 → (¬ v261) → v102 → v221 → (¬ v178) → v118 → v52 → (¬ v87) → v117 → v209 → (¬ v69) → (¬ v247) → (¬ v216) → v56 → (¬ v149) → v42 → (¬ v127) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 => by
    have b0 : v61 := fromNegation (fun z => c853 a15 a2 a3 a9 a19 a4 a20 z a18 a21 a22 a8)
    have b1 : ¬ v23 := un3x1 c610 a4 b0
    have b2 : ¬ v88 := fun z => c854 z a16 a4 a12 a14 a10 a15 a13 a3 a17 b1 a18 a5
    have b3 : v143 := up4x2 c126 a11 b2 a2
    have b4 : ¬ v63 := un3x0 c348 b3 a9
    have b5 : v128 := up4x2 c405 b3 a9 a10
    have b6 : ¬ v31 := un4x0 c473 a8 b1 b4
    have b7 : v86 := fromNegation (fun z => c852 a15 z b0 a9 b4 a3 a1 a0 a2 b6 a6 a7 b5)
    exact c332 a12 b7 b5
  have c856 : (¬ v103) → v221 → v0 → (¬ v209) → v102 → (¬ v222) → v49 → (¬ v127) → v74 → v200 → (¬ v178) → (¬ v69) → (¬ v87) → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : v135 := fromNegation (fun z => c850 a6 a2 a10 a1 a12 a5 a11 a4 a0 a8 a7 a3 z a13)
    have b1 : v143 := up4x2 c59 b0 a9 a5
    have b2 : ¬ v202 := un4x0 c321 a3 g13 a13
    have b3 : ¬ v63 := un3x0 c348 b1 a1
    have b4 : v128 := up4x2 c405 b1 a1 a10
    have b5 : v54 := up4x1 c677 g4 a0 b2
    have b6 : v61 := up4x2 c18 b5 a4 a7
    have b7 : ¬ v7 := un3x0 c224 b6 b4
    have b8 : v55 := up3x1 c394 b5 a8
    have b9 : ¬ v111 := un3x1 c470 b8 a1
    have b10 : ¬ v23 := un3x0 c554 b6 b4
    have b11 : v32 := up4x1 c663 a6 b9 a5
    have b12 : ¬ v31 := un4x0 c473 a4 b10 b3
    have b13 : ¬ v1 := un4x0 c477 b11 b7 b3
    exact c464 b13 b12 a0 b2
  have c857 : (¬ v149) → v49 → v0 → (¬ v222) → v221 → v102 → v48 → v74 → v236 → v20 → (¬ v261) → (¬ v178) → v118 → (¬ v103) → v117 → (¬ v69) → (¬ v247) → (¬ v216) → v56 → v42 → (¬ v127) → v200 → v134 → v154 → v53 → v173 → v153 → v76 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => by
    have b0 : v52 := fromNegation (fun z => c849 a13 a3 a4 a23 a7 a5 z a10 a22 a11 a8 a17 a24 a1 a9 a15 a2 a25 a26 a27 a21 a19)
    have b1 : ¬ v87 := un3x1 c198 b0 a22
    have b2 : v209 := fromNegation (fun z => c856 a13 a4 a2 z a5 a3 a1 a20 a7 a21 a11 a15 b1 a10)
    have b3 : v61 := fromNegation (fun z => c853 b2 a3 a1 a4 a18 a2 a0 z a17 a19 a20 a5)
    have b4 : v6 := fromNegation (fun z => c855 a13 a7 a3 a1 a2 z a9 a10 a5 a4 a11 a12 b0 b1 a14 b2 a15 a16 a17 a18 a0 a19 a20)
    have b5 : v1 := up3x0 c383 b4 g4
    have b6 : ¬ v54 := un3x1 c399 b4 a5
    have b7 : v106 := up4x3 c539 a1 g4 b6
    have b8 : ¬ v89 := un3x2 c591 b4 b0
    have b9 : v202 := up4x3 c677 g4 b6 a13
    have b10 : v29 := up4x1 c690 a6 b8 a0
    have b11 : ¬ v86 := un3x2 c195 b5 b10
    have b12 : v190 := up4x2 c254 g2 b9 a10
    have b13 : ¬ v133 := un3x1 c601 b3 b12
    exact c685 b7 b2 b11 b13
  have c858 : v200 → (¬ v221) → (¬ v213) → False := fun a0 a1 a2 => by
    have b0 : v229 := up4x3 c692 g0 g10 a2
    have b1 : ¬ v192 := un3x1 c138 g10 a2
    have b2 : v249 := up4x3 c196 a0 b1 a1
    have b3 : ¬ v250 := un3x1 c589 b0 g9
    exact c150 b2 b3 g23
  have c859 : v213 → v49 → (¬ v87) → v0 → (¬ v247) → (¬ v178) → (¬ v6) → (¬ v216) → v117 → v209 → v61 → v102 → (¬ v69) → v20 → v48 → (¬ v149) → v52 → v118 → (¬ v222) → v236 → v177 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have b0 : ¬ v128 := un3x1 c92 a10 a20
    have b1 : ¬ v23 := un3x1 c610 a3 a10
    have b2 : ¬ v88 := fun z => c854 z a12 a3 a16 a8 a5 a9 a2 a1 a4 b1 a7 a6
    have b3 : v86 := up4x1 c72 a8 b0 a5
    have b4 : v143 := up4x2 c126 a17 b2 a18
    have b5 : v64 := up4x2 c381 a14 b1 a15
    have b6 : ¬ v151 := un3x1 c94 b5 a19
    have b7 : v148 := up3x1 c99 b4 a0
    have b8 : ¬ v89 := un3x1 c699 a16 b7
    have b9 : ¬ v106 := un4x0 c422 a9 b8 b6
    have b10 : v29 := up4x1 c690 a14 b8 a15
    have b11 : ¬ v1 := un3x0 c195 b10 b3
    have b12 : v31 := up4x2 c636 a13 b11 b9
    have b13 : v63 := up4x3 c473 b12 a11 b1
    have b14 : v24 := up4x2 c628 b12 a11 a12
    have b15 : ¬ v70 := un3x2 c646 a3 b14
    have b16 : ¬ v141 := un3x1 c169 b13 a0
    have b17 : ¬ v138 := un4x0 c309 a9 b16 a7
    have b18 : ¬ v57 := un4x0 c403 a8 b15 a5
    have b19 : v62 := up4x2 c440 a1 b1 b17
    have b20 : ¬ v137 := un4x1 c618 b19 b15 a5
    have b21 : ¬ v119 := un4x0 c359 a2 b20 g21
    exact c402 a6 b18 b21 a4
  have c860 : v213 → v236 → (¬ v87) → v20 → v0 → (¬ v6) → v49 → v209 → v102 → (¬ v178) → (¬ v247) → (¬ v216) → v117 → (¬ v127) → (¬ v97) → (¬ v69) → v48 → (¬ v149) → v52 → v118 → (¬ v222) → v177 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have b0 : ¬ v61 := fun z => c859 a0 a6 a2 a4 a10 a9 a5 a11 a12 a7 z a8 a15 a3 a16 a17 a18 a19 a20 a1 a21
    have b1 : ¬ v54 := un4x0 c18 a8 b0 a13
    have b2 : ¬ v8 := un3x1 c307 a5 b1
    have b3 : v106 := up4x3 c539 a6 g4 b1
    have b4 : v180 := up4x3 c43 b3 a7 a14
    have b5 : ¬ v128 := un3x0 c664 b4 a1
    have b6 : v77 := up4x2 c701 a3 b2 g25
    exact c311 b6 b0 b5 a9
  have c861 : v213 → (¬ v178) → (¬ v97) → v236 → v0 → v117 → v48 → (¬ v149) → v49 → v102 → v20 → v52 → (¬ v247) → (¬ v216) → (¬ v127) → v209 → (¬ v69) → v118 → (¬ v222) → v177 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have b0 : ¬ v87 := un3x1 c198 a11 a20
    have b1 : v6 := fromNegation (fun z => c860 a0 a3 b0 a10 a4 z a8 a15 a9 a1 a12 a13 a5 a14 a2 a16 a6 a7 a11 a17 a18 a19)
    have b2 : v1 := up3x0 c383 b1 g4
    have b3 : ¬ v54 := un3x1 c399 b1 a9
    have b4 : v106 := up4x3 c539 a8 g4 b3
    have b5 : ¬ v89 := un3x2 c591 b1 a11
    have b6 : v29 := up4x1 c690 a6 b5 a7
    have b7 : v180 := up4x3 c43 b4 a15 a2
    have b8 : ¬ v86 := un3x2 c195 b2 b6
    have b9 : ¬ v128 := un3x0 c664 b7 a3
    exact c72 a5 b8 b9 a1
  have c862 : v213 → v49 → (¬ v97) → (¬ v178) → v134 → v236 → v209 → v106 → v62 → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : v180 := up4x3 c43 a7 a6 a2
    have b1 : v109 := up4x2 c45 a7 a6 a9
    have b2 : ¬ v55 := un3x0 c167 b1 a0
    have b3 : ¬ v70 := un3x0 c594 b0 a5
    have b4 : ¬ v137 := un4x1 c618 a8 b3 a3
    have b5 : ¬ v36 := un4x0 c267 a4 g4 b2
    have b6 : v207 := up4x3 c741 a1 b5 b4
    exact g25 b6
  have c863 : (¬ v261) → (¬ v216) → v0 → (¬ v222) → v209 → v102 → v74 → v49 → (¬ v178) → v134 → v236 → v213 → v173 → v200 → (¬ v97) → v42 → (¬ v127) → v117 → v48 → (¬ v149) → v20 → (¬ v247) → (¬ v90) → (¬ v69) → v118 → v177 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 => by
    have b0 : ¬ v52 := fun z => c861 a11 a8 a14 a10 a2 a17 a18 a19 a7 a5 a20 z a21 a1 a16 a4 a23 a24 a3 a25 a9
    have b1 : v93 := up4x3 c159 a7 g4 b0
    have b2 : ¬ v29 := un3x1 c651 g4 b0
    have b3 : v88 := up4x3 c693 a15 g4 b0
    have b4 : ¬ v23 := un3x1 c205 g4 b2
    have b5 : v61 := up4x2 c142 a15 b4 a16
    have b6 : ¬ v135 := fun z => c838 a13 a12 z b3 a3 a8 b5
    have b7 : v87 := up4x2 c226 g4 b0 b6
    have b8 : ¬ v138 := un3x1 c575 b7 a4
    have b9 : v62 := up4x2 c440 a7 b4 b8
    have b10 : ¬ v106 := fun z => c862 a11 a7 a14 a8 a9 a10 a4 z b9 a1
    have b11 : v54 := up4x2 c539 a7 g4 b10
    have b12 : v55 := up3x1 c394 b11 a6
    have b13 : ¬ v6 := un3x0 c399 b11 a5
    have b14 : ¬ v109 := un3x1 c167 b12 a11
    have b15 : v156 := up4x3 c398 b13 b0 a22
    have b16 : ¬ v163 := un4x1 c495 b1 b14 a1
    exact c687 b15 b16 g13 a0
  have c864 : v0 → (¬ v69) → v117 → v173 → (¬ v178) → v102 → (¬ v103) → v134 → (¬ v261) → (¬ v216) → v74 → v49 → v236 → (¬ v127) → v200 → v42 → v48 → (¬ v149) → v20 → (¬ v247) → v118 → v153 → v53 → v56 → v154 → (¬ v25) → (¬ v240) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 => by
    have b0 : v198 := fromNegation (fun z => c845 a0 a1 a5 a4 z a26 a6 a25)
    have b1 : ¬ v238 := un3x2 c624 g2 b0
    have b2 : v252 := up4x1 c437 b1 g13 a8
    have b3 : ¬ v222 := un3x1 c52 a3 b2
    have b4 : ¬ v204 := un4x0 c81 b2 g10 a9
    have b5 : v76 := up4x2 c339 a11 a25 b4
    have b6 : ¬ v221 := fun z => c857 a17 a11 a0 b3 z a5 a16 a10 a12 a18 a8 a4 a20 a6 a2 a1 a19 a9 a23 a15 a13 a14 a7 a24 a22 a3 a21 b5
    have b7 : v213 := up3x2 c858 a14 b6
    have b8 : v177 := up3x1 c13 a3 b7
    have b9 : ¬ v97 := un3x1 c380 a22 b8
    have b10 : ¬ v90 := un4x0 c454 a21 b9 a4
    have b11 : ¬ v209 := fun z => c863 a8 a9 a0 b3 z a5 a10 a11 a4 a7 a12 b7 a3 a14 b9 a15 a13 a2 a16 a17 a18 a19 b10 a1 a20 b8
    have b12 : v106 := up4x0 c75 b11 g13 a8
    have b13 : v105 := up3x0 c93 b12 g25
    have b14 : ¬ v202 := un4x0 c321 b11 g13 a8
    have b15 : v54 := up4x1 c677 g4 a6 b14
    have b16 : v61 := up4x2 c18 b15 a5 a13
    have b17 : ¬ v128 := un3x1 c92 b16 b8
    have b18 : ¬ v6 := un3x0 c399 b15 a5
    have b19 : v70 := up4x2 c480 b15 b13 a4
    have b20 : ¬ v135 := un4x0 c615 g0 b17 a4
    have b21 : ¬ v24 := un3x1 c646 a0 b19
    have b22 : v86 := up4x1 c72 a2 b17 a4
    have b23 : ¬ v156 := un3x1 c438 b20 b14
    have b24 : ¬ v31 := un4x0 c628 a5 b21 a1
    have b25 : v52 := up4x1 c398 b18 b10 b23
    have b26 : v1 := up4x0 c464 b24 a6 b14
    have b27 : ¬ v29 := un3x1 c195 b26 b22
    have b28 : ¬ v87 := un3x1 c198 b25 a7
    exact c551 b27 b28 b20 b14
  have c865 : v200 → v173 → v69 → False := fun a0 a1 a2 => by
    have b0 : ¬ v221 := un3x2 c507 a2 a1
    have b1 : v213 := up3x2 c858 a0 b0
    exact c419 a2 g17 b1
  have c866 : v200 → v173 → v127 → False := fun a0 a1 a2 => by
    have b0 : ¬ v221 := un3x2 c297 a2 a1
    have b1 : v213 := up3x2 c858 a0 b0
    exact c734 a2 g17 b1
  have c867 : (¬ v69) → v0 → v117 → v173 → v102 → (¬ v178) → v134 → (¬ v261) → (¬ v216) → v74 → v49 → v236 → (¬ v127) → v200 → v42 → v48 → (¬ v149) → v20 → (¬ v247) → v118 → v153 → v53 → v56 → v154 → (¬ v240) → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 => by
    have b0 : ¬ v25 := un3x1 c579 a1 a9
    have b1 : ¬ v103 := fun z => c844 a25 a13 a14 a3 a21 a24 a7 a16 a5 a8 b0 a10 a1 a6 z a17 a22
    exact c864 a1 a0 a2 a3 a5 a4 b1 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 b0 a24
  have c868 : v213 → (¬ v178) → v105 → (¬ v0) → v24 → v55 → v173 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v177 := up3x1 c13 a6 a0
    have b1 : ¬ v109 := un3x1 c167 a5 a0
    have b2 : ¬ v70 := un3x1 c366 a4 b0
    have b3 : ¬ v54 := un4x0 c480 a2 b2 a1
    have b4 : ¬ v103 := un4x0 c548 g0 b1 g8
    exact c217 a3 g4 b3 b4
  have c869 : v31 → v221 → v118 → (¬ v222) → v102 → v128 → v52 → v61 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : ¬ v23 := un3x0 c554 a7 a5
    have b1 : v63 := up4x3 c473 a0 a4 b0
    have b2 : v141 := up3x1 c698 a5 g17
    have b3 : ¬ v88 := un3x1 c23 a6 b2
    have b4 : v143 := up4x2 c126 a2 b3 a3
    exact c348 b1 b4 a1
  have c870 : v31 → (¬ v202) → v106 → (¬ v222) → (¬ v87) → v221 → (¬ v178) → v118 → v102 → (¬ v0) → v52 → v61 → v57 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v81 := up4x2 c377 a12 a7 a3
    have b1 : ¬ v26 := un3x0 c496 b0 a5
    have b2 : ¬ v128 := fun z => c869 a0 a5 a7 a3 a8 z a10 a11
    have b3 : ¬ v143 := un4x0 c405 a5 b2 a6
    have b4 : ¬ v135 := un4x0 c615 g0 b2 a6
    have b5 : v88 := up4x1 c126 a7 b3 a3
    have b6 : v9 := up4x0 c528 a4 b4 a1
    exact c22 b6 b5 a9 b1
  have c871 : (¬ v202) → (¬ v240) → (¬ v0) → v173 → (¬ v178) → (¬ v261) → v106 → (¬ v87) → (¬ v103) → v221 → v118 → v102 → v52 → (¬ v127) → (¬ v1) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v120 := un3x1 c258 a8 a0
    have b1 : v57 := up4x2 c350 a2 g4 b0
    have b2 : v31 := up4x1 c464 a14 a8 a0
    have b3 : v54 := up4x1 c677 g4 a8 a0
    have b4 : v61 := up4x2 c18 b3 a11 a13
    have b5 : v222 := fromNegation (fun z => c870 b2 a0 a6 z a7 a9 a4 a10 a11 a2 a12 b4 b1)
    have b6 : ¬ v252 := un3x2 c52 a3 b5
    have b7 : v238 := up4x0 c437 b6 g13 a5
    have b8 : ¬ v198 := un3x1 c624 g2 b7
    have b9 : v11 := up4x0 c709 a8 b8 a1
    have b10 : v135 := up4x1 c397 a7 b8 a1
    have b11 : v128 := up4x2 c615 b10 g0 a4
    have b12 : ¬ v62 := un3x0 c153 b10 g0
    have b13 : v23 := up4x2 c533 b9 a2 b12
    exact c554 b13 b4 b11
  have c872 : (¬ v202) → (¬ v261) → (¬ v178) → v173 → (¬ v240) → (¬ v110) → v106 → (¬ v0) → v200 → (¬ v127) → (¬ v111) → v52 → v221 → v118 → v102 → (¬ v1) → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : ¬ v87 := un3x1 c198 a11 a16
    have b1 : v103 := fromNegation (fun z => c871 a0 a4 a7 a3 a2 a1 a6 b0 z a12 a13 a14 a11 a9 a15)
    have b2 : v222 := up4x3 c200 b1 a8 a10
    have b3 : ¬ v54 := un3x0 c732 b1 g0
    have b4 : ¬ v252 := un3x2 c52 a3 b2
    have b5 : ¬ v13 := un4x0 c162 a7 g4 b3
    have b6 : v238 := up4x0 c437 b4 g13 a1
    have b7 : v108 := up4x3 c537 a7 g4 b3
    have b8 : v217 := up4x2 c555 b7 a5 a4
    have b9 : ¬ v198 := un3x1 c624 g2 b6
    have b10 : v135 := up4x1 c324 b5 b9 a4
    have b11 : v237 := up3x2 c334 b9 g0
    have b12 : ¬ v172 := un3x0 c614 b8 b11
    have b13 : v128 := up4x2 c615 b10 g0 a2
    have b14 : ¬ v86 := un3x1 c332 a11 b13
    exact c429 b1 b14 a9 b12
  have c873 : (¬ v261) → (¬ v240) → (¬ v209) → v173 → (¬ v0) → v154 → (¬ v178) → (¬ v110) → v200 → (¬ v127) → v118 → v102 → (¬ v1) → v134 → v55 → v24 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have b0 : v106 := up4x0 c75 a2 g13 a0
    have b1 : ¬ v202 := un4x0 c321 a2 g13 a0
    have b2 : v105 := up3x0 c93 b0 g25
    have b3 : ¬ v213 := fun z => c868 z a6 b2 a4 a15 a14 a3
    have b4 : v221 := up3x1 c858 a8 b3
    have b5 : ¬ v111 := un3x1 c470 a14 b4
    have b6 : ¬ v52 := fun z => c872 b1 a0 a6 a3 a1 a7 b0 a4 a8 a9 b5 z b4 a10 a11 a12 a13
    have b7 : v87 := up4x3 c458 a4 g4 b6
    have b8 : v90 := up4x3 c532 a4 g4 b6
    have b9 : v94 := up4x3 c570 a4 g4 b6
    have b10 : ¬ v135 := un3x1 c29 b7 g0
    have b11 : v222 := up4x3 c412 b8 a5 b5
    have b12 : ¬ v252 := un3x2 c52 a3 b11
    have b13 : v238 := up4x0 c437 b12 g13 a0
    have b14 : ¬ v198 := un3x1 c624 g2 b13
    have b15 : v103 := up4x1 c11 b9 b14 a1
    have b16 : v13 := up4x0 c324 b10 b14 a1
    have b17 : ¬ v54 := un3x0 c732 b15 g0
    exact c162 b16 a4 g4 b17
  have c874 : (¬ v261) → (¬ v240) → (¬ v52) → v173 → (¬ v111) → v154 → (¬ v0) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v87 := up4x3 c458 a6 g4 a2
    have b1 : v90 := up4x3 c532 a6 g4 a2
    have b2 : v94 := up4x3 c570 a6 g4 a2
    have b3 : ¬ v135 := un3x1 c29 b0 g0
    have b4 : v222 := up4x3 c412 b1 a5 a4
    have b5 : ¬ v252 := un3x2 c52 a3 b4
    have b6 : v238 := up4x0 c437 b5 g13 a0
    have b7 : ¬ v198 := un3x1 c624 g2 b6
    have b8 : v103 := up4x1 c11 b2 b7 a1
    have b9 : v13 := up4x0 c324 b3 b7 a1
    have b10 : ¬ v54 := un3x0 c732 b8 g0
    exact c162 b9 a6 g4 b10
  have c875 : (¬ v240) → (¬ v127) → (¬ v0) → (¬ v86) → (¬ v110) → v103 → v237 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v172 := up4x3 c429 a5 a3 a1
    have b1 : ¬ v217 := un3x1 c614 b0 a6
    have b2 : ¬ v54 := un3x0 c732 a5 g0
    have b3 : v108 := up4x3 c537 a2 g4 b2
    exact c555 b3 a4 b1 a0
  have c876 : (¬ v240) → (¬ v198) → (¬ v0) → v52 → (¬ v110) → v102 → (¬ v127) → (¬ v178) → (¬ v87) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v237 := up3x2 c334 a1 g0
    have b1 : v135 := up4x1 c397 a8 a1 a0
    have b2 : v128 := up4x2 c615 b1 g0 a7
    have b3 : ¬ v62 := un3x0 c153 b1 g0
    have b4 : ¬ v86 := un3x1 c332 a3 b2
    have b5 : ¬ v103 := fun z => c875 a0 a6 a2 b4 a4 z b0
    have b6 : v54 := up4x2 c217 a2 g4 b5
    have b7 : v11 := up4x0 c709 b5 a1 a0
    have b8 : v61 := up4x2 c18 b6 a5 a6
    have b9 : v23 := up4x2 c533 b7 a2 b3
    exact c554 b9 b8 b2
  have c877 : v209 → (¬ v222) → v61 → (¬ v261) → v20 → v128 → (¬ v103) → v52 → v118 → v221 → v102 → (¬ v1) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : ¬ v86 := un3x1 c332 a7 a5
    have b1 : v31 := fromNegation (fun z => c851 z a2 b0 a11 a3 a4 a0 a6)
    exact c869 b1 a9 a8 a1 a10 a5 a7 a2
  have c878 : (¬ v261) → v173 → v221 → v60 → (¬ v0) → v118 → v20 → v209 → (¬ v216) → (¬ v178) → (¬ v1) → v102 → (¬ v127) → v200 → (¬ v240) → (¬ v110) → v134 → v154 → v55 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : ¬ v111 := un3x1 c470 a18 a2
    have b1 : v52 := fromNegation (fun z => c874 a0 a14 z a1 b0 a17 a4)
    have b2 : ¬ v87 := un3x1 c198 b1 a16
    have b3 : v198 := fromNegation (fun z => c876 a14 z a4 b1 a15 a11 a12 a9 b2)
    have b4 : ¬ v238 := un3x2 c624 g2 b3
    have b5 : v252 := up4x1 c437 b4 g13 a0
    have b6 : ¬ v222 := un3x1 c52 a1 b5
    have b7 : ¬ v204 := un4x0 c81 b5 g10 a8
    have b8 : ¬ v103 := un4x0 c200 a13 b0 b6
    have b9 : v54 := up4x2 c217 a4 g4 b8
    have b10 : v136 := up4x2 c645 a5 b2 b7
    have b11 : v61 := up4x2 c18 b9 a11 a12
    have b12 : ¬ v128 := fun z => c877 a7 b6 b11 a0 a6 z b8 b1 a5 a2 a11 a10
    have b13 : ¬ v203 := un4x1 c343 b10 b12 a9
    have b14 : ¬ v143 := un4x0 c405 a2 b12 a9
    have b15 : ¬ v205 := un3x1 c705 b13 g21
    have b16 : v88 := up4x1 c126 a5 b14 b6
    have b17 : ¬ v141 := un3x2 c23 b1 b16
    have b18 : ¬ v138 := un4x0 c309 a7 b17 a8
    have b19 : v9 := up4x1 c599 a6 b2 b18
    have b20 : v26 := up4x3 c22 b19 b16 a4
    have b21 : ¬ v81 := un3x1 c496 b20 a2
    have b22 : ¬ v57 := un4x0 c377 a5 b21 b6
    have b23 : v120 := up4x3 c350 a4 g4 b22
    have b24 : v124 := up4x1 c137 b23 g13 a0
    have b25 : v202 := up3x2 c258 b8 b23
    have b26 : v255 := up4x2 c379 b25 b15 a0
    have b27 : v223 := up4x3 c78 a3 b24 b21
    exact c145 a1 b27 b26
  have c879 : (¬ v261) → (¬ v216) → v173 → v102 → v117 → (¬ v178) → v20 → v200 → v118 → (¬ v240) → v134 → v154 → v16 → v74 → v49 → v236 → v42 → v48 → (¬ v149) → (¬ v247) → v153 → v56 → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 => by
    have b0 : ¬ v96 := un3x1 c840 a7 a2
    have b1 : ¬ v69 := un3x2 c865 a7 a2
    have b2 : ¬ v127 := un3x2 c866 a7 a2
    have b3 : v53 := up4x2 c329 a16 g4 b0
    have b4 : ¬ v0 := fun z => c867 b1 z a4 a2 a3 a5 a10 a0 a1 a13 a14 a15 b2 a7 a16 a17 a18 a6 a19 a8 a20 b3 a21 a11 a9 a22
    have b5 : ¬ v1 := un3x1 c154 b4 g4
    have b6 : v24 := up4x2 c177 a12 b4 b1
    have b7 : v60 := up4x3 c242 a6 b4 g4
    have b8 : v55 := up4x3 c514 a12 b4 g4
    have b9 : ¬ v110 := un3x1 c737 b8 g24
    have b10 : v209 := fromNegation (fun z => c873 a0 a9 z a2 b4 a11 a5 b9 a7 b2 a8 a3 b5 a10 b8 b6)
    have b11 : ¬ v221 := fun z => c878 a0 a2 z b7 b4 a8 a6 b10 a1 a5 b5 a3 b2 a7 a9 b9 a10 a11 b8
    have b12 : v213 := up3x2 c858 a7 b11
    have b13 : ¬ v105 := fun z => c868 b12 a5 z b4 b6 b8 a2
    have b14 : v177 := up3x1 c13 a2 b12
    have b15 : ¬ v70 := un3x1 c366 b6 b14
    have b16 : ¬ v57 := un4x0 c403 a4 b15 a5
    have b17 : v11 := up4x1 c445 a6 b13 g25
    have b18 : v26 := up4x3 c330 b17 a3 b4
    have b19 : v120 := up4x3 c350 b4 g4 b16
    have b20 : v124 := up4x1 c137 b19 g13 a0
    have b21 : ¬ v79 := un3x1 c149 b18 b12
    exact c452 b7 b20 b21 a1
  have c880 : v54 → (¬ v0) → v20 → (¬ v127) → (¬ v87) → (¬ v173) → (¬ v261) → v118 → (¬ v249) → (¬ v178) → v52 → (¬ v216) → v102 → (¬ v240) → (¬ v110) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : v198 := fromNegation (fun z => c876 a13 z a1 a10 a14 a12 a3 a9 a4)
    have b1 : ¬ v238 := un3x2 c624 g2 b0
    have b2 : ¬ v135 := un4x0 c720 b0 a3 a5
    have b3 : v252 := up4x1 c437 b1 g13 a6
    have b4 : v116 := up3x0 c586 a7 b1
    have b5 : ¬ v204 := un4x0 c81 b3 g10 a11
    have b6 : v86 := up4x1 c230 b4 a3 a5
    have b7 : ¬ v128 := un3x2 c332 a10 b6
    have b8 : v136 := up4x2 c645 a7 a4 b5
    have b9 : ¬ v203 := un4x1 c343 b8 b7 a9
    have b10 : v104 := up4x1 c40 a7 b9 a8
    have b11 : v69 := up4x2 c188 a0 b10 a5
    have b12 : ¬ v24 := un3x0 c249 b11 g17
    have b13 : ¬ v9 := un4x0 c39 b6 a1 b12
    have b14 : v202 := up4x3 c528 b13 a4 b2
    have b15 : v138 := up4x3 c599 a2 b13 a4
    have b16 : v227 := up4x2 c58 b14 g22 a6
    have b17 : v209 := up4x1 c321 b14 g13 a6
    have b18 : ¬ v175 := un3x1 c425 b11 b16
    exact c308 b15 b17 a3 b18
  have c881 : (¬ v103) → (¬ v61) → (¬ v88) → (¬ v261) → v20 → v209 → v63 → (¬ v1) → v141 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v23 := un3x0 c391 a6 a8
    have b1 : ¬ v31 := un4x0 c300 b0 a1 g14
    have b2 : v202 := up4x3 c464 a7 b1 a0
    have b3 : v106 := up4x3 c636 a4 a7 b1
    have b4 : v146 := up4x3 c47 b3 a5 a2
    have b5 : v227 := up4x2 c58 b2 g22 a3
    exact c536 a6 b4 b5
  have c882 : (¬ v11) → v54 → (¬ v63) → v20 → v222 → (¬ v216) → (¬ v261) → (¬ v240) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v198 := up4x2 c709 a0 a8 a7
    have b1 : ¬ v238 := un3x2 c624 g2 b0
    have b2 : v252 := up4x1 c437 b1 g13 a6
    have b3 : ¬ v204 := un4x0 c81 b2 g10 a5
    have b4 : v104 := up4x2 c203 a3 a0 b3
    have b5 : ¬ v143 := un3x0 c375 a4 b2
    exact c26 a1 b4 a2 b5
  have c883 : v120 → (¬ v261) → v127 → (¬ v69) → v60 → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v202 := up3x2 c258 a5 a0
    have b1 : v124 := up4x1 c137 a0 g13 a1
    have b2 : v175 := up4x3 c264 a4 b1 a3
    have b3 : ¬ v227 := un3x2 c567 a2 b2
    exact c58 b0 g22 b3 a1
  have c884 : v60 → (¬ v103) → (¬ v0) → (¬ v261) → (¬ v174) → (¬ v69) → v118 → (¬ v173) → v127 → v54 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : ¬ v104 := un4x1 c188 a9 a5 a7
    have b1 : ¬ v120 := fun z => c883 z a3 a8 a5 a0 a1
    have b2 : v57 := up4x2 c350 a2 g4 b1
    have b3 : ¬ v116 := un4x1 c619 b2 a5 a7
    have b4 : v121 := up3x2 c108 b3 a6
    have b5 : ¬ v58 := un4x0 c708 b4 a5 a4
    have b6 : v123 := up4x3 c648 a2 g4 b5
    have b7 : v206 := up3x2 c123 b0 b6
    have b8 : v124 := up4x1 c411 b6 g13 a3
    have b9 : v227 := up4x2 c49 b7 g22 a3
    have b10 : v175 := up4x3 c264 a0 b8 a5
    exact c567 a8 b10 b9
  have c885 : (¬ v261) → (¬ v0) → (¬ v87) → v20 → v222 → (¬ v216) → (¬ v240) → (¬ v103) → v60 → v118 → (¬ v173) → v226 → (¬ v1) → (¬ v249) → (¬ v178) → v52 → v102 → (¬ v110) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have b0 : v54 := up4x2 c217 a1 g4 a7
    have b1 : v127 := fromNegation (fun z => c880 b0 a1 a3 z a2 a10 a0 a9 a13 a14 a15 a5 a16 a6 a17)
    have b2 : v141 := up3x1 c276 b1 g17
    have b3 : ¬ v174 := un3x1 c506 b1 a11
    have b4 : ¬ v61 := un3x0 c582 b1 g17
    have b5 : ¬ v88 := un2x0 c792 b1
    have b6 : v69 := fromNegation (fun z => c884 a8 a7 a1 a0 b3 z a9 a10 b1 b0)
    have b7 : ¬ v24 := un3x0 c249 b6 g17
    have b8 : ¬ v11 := un4x0 c279 a1 b7 g3
    have b9 : v63 := fromNegation (fun z => c882 b8 b0 z a3 a4 a5 a0 a6 a7)
    have b10 : ¬ v23 := un3x0 c391 b9 b2
    have b11 : ¬ v209 := fun z => c881 a7 b4 b5 a0 a3 z b9 a12 b2
    have b12 : ¬ v31 := un4x0 c300 b10 b4 g14
    have b13 : ¬ v202 := un4x0 c321 b11 g13 a0
    exact c464 a12 b12 a7 b13
  have c886 : v226 → (¬ v261) → (¬ v0) → (¬ v6) → (¬ v110) → v102 → (¬ v240) → v52 → (¬ v96) → (¬ v178) → v200 → v49 → (¬ v173) → v20 → v222 → (¬ v216) → v60 → v118 → (¬ v1) → (¬ v249) → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have b0 : ¬ v87 := un3x1 c198 a7 a20
    have b1 : v103 := fromNegation (fun z => c885 a1 a2 b0 a13 a14 a15 a6 z a16 a17 a12 a0 a18 a19 a9 a7 a5 a4)
    have b2 : ¬ v198 := un4x1 c326 b1 a8 a12
    have b3 : v204 := up3x2 c561 b2 a10
    have b4 : ¬ v54 := un3x0 c732 b1 g0
    have b5 : v127 := fromNegation (fun z => c876 a6 b2 a2 a7 a4 a5 z a9 b0)
    have b6 : v106 := up4x3 c234 a2 g4 b4
    have b7 : ¬ v174 := un3x1 c506 b5 a0
    have b8 : ¬ v206 := fun z => c748 z a1 b6 b5 a8
    have b9 : ¬ v104 := un4x0 c114 b3 a8 b7
    exact c344 a3 b4 b9 b8
  have c887 : (¬ v240) → v154 → (¬ v0) → (¬ v173) → v226 → (¬ v261) → v102 → (¬ v178) → v200 → v49 → v20 → v222 → (¬ v216) → v118 → (¬ v249) → v134 → v16 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : v55 := up4x3 c514 a16 a2 g4
    have b1 : ¬ v1 := un3x1 c154 a2 g4
    have b2 : v53 := up4x2 c211 a2 g4 g15
    have b3 : v60 := up4x3 c242 a10 a2 g4
    have b4 : ¬ v6 := un3x1 c383 b1 g4
    have b5 : ¬ v96 := un3x1 c415 b2 g17
    have b6 : ¬ v110 := un3x1 c737 b0 g24
    have b7 : ¬ v52 := fun z => c886 a4 a5 a2 b4 b6 a6 a0 z b5 a7 a8 a9 a3 a10 a11 a12 b3 a13 b1 a14 a15
    have b8 : v87 := up4x3 c458 a2 g4 b7
    have b9 : v90 := up4x3 c532 a2 g4 b7
    have b10 : v94 := up4x3 c570 a2 g4 b7
    have b11 : ¬ v152 := un4x1 c643 b9 b5 a3
    have b12 : ¬ v135 := un3x1 c29 b8 g0
    have b13 : v238 := up3x2 c206 b11 a1
    have b14 : ¬ v198 := un3x1 c624 g2 b13
    have b15 : v103 := up4x1 c11 b10 b14 a0
    have b16 : v13 := up4x0 c324 b12 b14 a0
    have b17 : ¬ v54 := un3x0 c732 b15 g0
    exact c162 b16 a2 g4 b17
  have c888 : v36 → (¬ v69) → v97 → v0 → v134 → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v24 := up4x2 c222 a0 a4 a1
    have b1 : ¬ v70 := un3x2 c646 a3 b0
    have b2 : ¬ v53 := un3x0 c116 b1 a2
    exact c400 a0 g4 b2 g15
  have c889 : v49 → (¬ v36) → v103 → v222 → (¬ v127) → (¬ v173) → (¬ v261) → (¬ v202) → (¬ v240) → (¬ v135) → v109 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : v2 := up4x0 c225 a1 a9 a7
    have b1 : v198 := up4x2 c236 a1 a9 a8
    have b2 : v96 := up4x2 c326 a2 b1 a5
    have b3 : ¬ v238 := un3x2 c624 g2 b1
    have b4 : v47 := up3x0 c269 a0 b3
    have b5 : ¬ v53 := un3x0 c415 b2 g17
    have b6 : v252 := up4x1 c437 b3 g13 a6
    have b7 : ¬ v111 := un3x0 c573 a3 b6
    have b8 : v55 := up4x2 c684 b4 g4 b7
    have b9 : v35 := up4x1 c63 b4 a4 a5
    have b10 : v6 := up4x2 c110 b0 b9 b5
    exact c455 b10 b8 a10
  have c890 : v36 → v226 → v90 → v154 → v97 → v0 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v69 := fromNegation (fun z => c888 a0 z a4 a5 a6)
    have b1 : ¬ v174 := un3x1 c272 b0 a1
    have b2 : v53 := up4x2 c400 a0 g4 g15
    have b3 : ¬ v96 := un3x1 c415 b2 g17
    exact c679 a2 a3 b3 b1
  have c891 : v87 → (¬ v173) → v103 → (¬ v127) → v222 → v20 → v49 → (¬ v261) → v109 → (¬ v240) → v154 → v226 → v97 → v0 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v135 := un3x1 c29 a0 g0
    have b1 : v90 := up3x0 c105 a2 b0
    have b2 : ¬ v36 := fun z => c890 z a11 b1 a10 a12 a13 a14
    have b3 : v198 := up4x2 c236 b2 b0 a9
    have b4 : v96 := up4x2 c326 a2 b3 a1
    have b5 : ¬ v53 := un3x0 c415 b4 g17
    have b6 : ¬ v238 := un3x2 c624 g2 b3
    have b7 : v202 := fromNegation (fun z => c889 a6 b2 a2 a4 a3 a1 a7 z a9 b0 a8)
    have b8 : v47 := up3x0 c269 a6 b6
    have b9 : v209 := up4x1 c321 b7 g13 a7
    have b10 : v252 := up4x1 c437 b6 g13 a7
    have b11 : ¬ v111 := un3x0 c573 a4 b10
    have b12 : ¬ v138 := un3x1 c575 a0 b9
    have b13 : v55 := up4x2 c684 b8 g4 b11
    have b14 : v35 := up4x1 c63 b8 a3 a1
    have b15 : ¬ v6 := un3x0 c455 b13 a8
    have b16 : v2 := up4x1 c550 a5 b2 b12
    exact c110 b16 b14 b15 b5
  have c892 : v226 → v200 → v103 → v42 → v0 → v97 → (¬ v178) → (¬ v25) → (¬ v240) → (¬ v173) → (¬ v52) → v222 → v20 → v49 → (¬ v261) → v109 → v154 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have b0 : v88 := up4x3 c693 a3 g4 a10
    have b1 : ¬ v127 := un2x1 c792 b0
    have b2 : ¬ v87 := fun z => c891 z a9 a2 b1 a11 a12 a13 a14 a15 a8 a16 a0 a5 a4 a17
    have b3 : ¬ v142 := un3x1 c87 b0 g1
    have b4 : v135 := up4x3 c226 g4 a10 b2
    have b5 : v136 := up4x3 c294 g4 a10 b2
    have b6 : v140 := up4x3 c296 g4 a10 b2
    have b7 : v217 := up4x2 c387 b6 b3 a8
    have b8 : ¬ v198 := un4x1 c720 b4 b1 a9
    have b9 : v75 := up4x1 c76 a7 b8 a8
    have b10 : v237 := up3x2 c334 b8 g0
    have b11 : v70 := up4x2 c481 b9 g0 a6
    have b12 : v204 := up3x2 c561 b8 a1
    have b13 : ¬ v172 := un3x0 c614 b7 b10
    have b14 : ¬ v24 := un3x1 c646 a4 b11
    have b15 : v174 := up4x3 c485 b5 b12 b1
    have b16 : ¬ v96 := un3x0 c616 b15 a0
    have b17 : ¬ v69 := un3x0 c272 b15 a0
    have b18 : v53 := up4x2 c329 a3 g4 b16
    have b19 : ¬ v43 := un4x0 c540 b14 b17 b13
    have b20 : ¬ v6 := un3x0 c662 b18 a5
    have b21 : v4 := up4x0 c361 b19 b8 a8
    exact c587 b21 b20 a10 b2
  have c893 : (¬ v261) → v198 → v103 → v20 → (¬ v127) → (¬ v173) → (¬ v216) → v222 → v49 → v52 → (¬ v240) → v109 → (¬ v6) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v96 := up4x2 c326 a2 a1 a5
    have b1 : ¬ v238 := un3x2 c624 g2 a1
    have b2 : ¬ v135 := un4x0 c720 a1 a4 a5
    have b3 : v47 := up3x0 c269 a8 b1
    have b4 : ¬ v53 := un3x0 c415 b0 g17
    have b5 : v35 := up4x1 c63 b3 a4 a5
    have b6 : ¬ v2 := un4x0 c110 b5 a12 b4
    have b7 : ¬ v36 := un4x0 c400 g4 b4 g15
    have b8 : v138 := up4x3 c550 a3 b6 b7
    have b9 : v202 := fromNegation (fun z => c889 a8 b7 a2 a7 a4 a5 a0 z a10 b2 a11)
    have b10 : v227 := up4x2 c58 b9 g22 a0
    have b11 : ¬ v175 := un3x1 c243 b0 b10
    have b12 : ¬ v209 := un4x1 c308 b8 a4 b11
    exact c321 b9 b12 g13 a0
  have c894 : v200 → (¬ v127) → v103 → v226 → v52 → (¬ v261) → (¬ v178) → (¬ v216) → (¬ v240) → (¬ v87) → v20 → (¬ v173) → v222 → v49 → v109 → (¬ v6) → v42 → (¬ v23) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have b0 : v61 := up4x2 c142 a16 a17 a1
    have b1 : ¬ v198 := fun z => c893 a5 z a2 a10 a1 a11 a7 a12 a13 a4 a8 a14 a15
    have b2 : v135 := up4x1 c397 a9 b1 a8
    have b3 : v204 := up3x2 c561 b1 a0
    have b4 : v128 := up4x2 c615 b2 g0 a6
    have b5 : ¬ v252 := un4x1 c81 b3 g10 a7
    have b6 : ¬ v86 := un3x1 c332 a4 b4
    have b7 : v121 := up4x0 c580 b5 g13 a5
    exact c843 a3 a0 a2 b7 a1 b6 b0
  have c895 : v204 → (¬ v54) → (¬ v96) → (¬ v6) → (¬ v174) → v106 → v127 → (¬ v261) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : ¬ v104 := un4x0 c114 a0 a2 a4
    have b1 : v206 := up4x3 c344 a3 a1 b0
    exact c748 b1 a7 a5 a6 a2
  have c896 : (¬ v261) → (¬ v198) → (¬ v54) → (¬ v88) → v106 → (¬ v6) → v226 → (¬ v23) → (¬ v240) → (¬ v172) → (¬ v174) → v127 → v200 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v237 := up3x2 c334 a1 g0
    have b1 : v204 := up3x2 c561 a1 a12
    have b2 : v96 := fromNegation (fun z => c895 b1 a2 z a5 a10 a4 a11 a0)
    have b3 : ¬ v53 := un3x0 c415 b2 g17
    have b4 : v170 := up4x3 c511 g4 b3 g15
    have b5 : ¬ v4 := un4x0 c270 a5 b3 g15
    have b6 : v43 := up4x1 c361 b5 a1 a8
    have b7 : v217 := up4x2 c396 b4 a9 a8
    have b8 : ¬ v142 := un3x0 c299 b7 b0
    have b9 : v63 := up4x2 c68 b6 a7 b8
    have b10 : ¬ v145 := un3x1 c372 b9 a6
    have b11 : ¬ v104 := un4x0 c669 b1 a3 b10
    have b12 : v206 := up4x3 c344 a5 a2 b11
    have b13 : v209 := up4x1 c7 b12 g13 a0
    have b14 : v146 := up4x3 c47 a4 b13 a3
    have b15 : v227 := up4x2 c49 b12 g22 a0
    exact c536 b9 b14 b15
  have c897 : (¬ v261) → v222 → v103 → v226 → (¬ v240) → v200 → (¬ v178) → (¬ v216) → v20 → (¬ v173) → v49 → v42 → v0 → v134 → (¬ v25) → v154 → (¬ v149) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : v97 := up4x2 c388 a2 g0 a6
    have b1 : v89 := up4x2 c505 a2 g0 a16
    have b2 : v109 := up4x2 c548 a2 g0 g8
    have b3 : ¬ v54 := un3x0 c732 a2 g0
    have b4 : v52 := fromNegation (fun z => c892 a3 a5 a2 a11 a12 b0 a6 a14 a4 a9 z a1 a8 a10 a0 b2 a15 a13)
    have b5 : ¬ v87 := un3x1 c198 b4 a13
    have b6 : v106 := up4x3 c539 a10 g4 b3
    have b7 : ¬ v6 := un3x0 c591 b4 b1
    have b8 : v64 := up3x1 c691 b4 b1
    have b9 : ¬ v23 := un3x1 c55 a12 b8
    have b10 : v127 := fromNegation (fun z => c894 a5 z a2 a3 b4 a0 a6 a7 a4 b5 a8 a9 a1 a10 b2 b7 a11 b9)
    have b11 : ¬ v174 := un3x1 c506 b10 a3
    have b12 : ¬ v172 := un3x1 c658 b10 g24
    have b13 : ¬ v88 := un2x0 c792 b10
    have b14 : v198 := fromNegation (fun z => c896 a0 z b3 b13 b6 b7 a3 b9 a4 b12 b11 b10 a5)
    have b15 : v143 := up4x3 c161 a2 b14 b13
    have b16 : ¬ v252 := un3x2 c375 b15 a1
    have b17 : v238 := up4x0 c437 b16 g13 a0
    exact c624 g2 b14 b17
  have c898 : v20 → (¬ v143) → v127 → v0 → v29 → v52 → v184 → (¬ v149) → v252 → v47 → (¬ v54) → (¬ v88) → (¬ v261) → (¬ v103) → v49 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : v106 := up4x3 c539 a14 g4 a10
    have b1 : v202 := up4x3 c677 g4 a10 a13
    have b2 : v209 := up4x1 c321 b1 g13 a12
    have b3 : v146 := up4x3 c47 b0 b2 a11
    have b4 : v227 := up4x2 c58 b1 g22 a12
    have b5 : ¬ v63 := un3x0 c536 b3 b4
    have b6 : ¬ v175 := un3x1 c567 a2 b4
    have b7 : v96 := up4x2 c44 b0 b2 b6
    have b8 : ¬ v53 := un3x0 c415 b7 g17
    have b9 : v99 := up4x3 c469 a9 g4 b8
    have b10 : ¬ v10 := un3x0 c629 b7 g17
    have b11 : v89 := up4x2 c175 b9 a6 a7
    have b12 : ¬ v185 := un3x1 c246 b9 a8
    have b13 : ¬ v1 := un3x0 c479 a4 b11
    have b14 : v64 := up3x1 c691 a5 b11
    have b15 : ¬ v23 := un3x1 c55 a3 b14
    have b16 : ¬ v3 := un3x1 c170 b13 b10
    have b17 : v41 := up4x2 c435 a0 b16 b12
    exact c538 b17 b15 b5 a1
  have c899 : (¬ v143) → v23 → (¬ v249) → v141 → v118 → v76 → (¬ v149) → v54 → v0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : ¬ v64 := un3x2 c55 a8 a1
    have b1 : ¬ v203 := un4x1 c207 a5 b0 a6
    have b2 : ¬ v63 := un3x1 c391 a1 a3
    have b3 : ¬ v104 := un4x1 c26 a7 b2 a0
    exact c40 a4 b3 b1 a2
  have c900 : (¬ v103) → (¬ v61) → (¬ v88) → v20 → (¬ v261) → (¬ v238) → v141 → v49 → (¬ v249) → v118 → (¬ v149) → v0 → (¬ v174) → v52 → v184 → v127 → (¬ v25) → v222 → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have b0 : v47 := up3x0 c269 a7 a5
    have b1 : v252 := up4x1 c437 a5 g13 a4
    have b2 : ¬ v204 := un4x0 c81 b1 g10 a18
    have b3 : v76 := up4x2 c339 a7 a16 b2
    have b4 : ¬ v143 := un3x0 c375 a17 b1
    have b5 : v29 := up4x1 c713 b0 a2 b4
    have b6 : v54 := fromNegation (fun z => c898 a3 b4 a15 a11 b5 a13 a14 a10 b1 b0 z a2 a4 a0 a7)
    have b7 : ¬ v23 := fun z => c899 b4 z a8 a6 a9 b3 a10 b6 a11
    have b8 : ¬ v31 := un4x0 c300 b7 a1 g14
    have b9 : v53 := up3x0 c490 b6 g15
    have b10 : v104 := up4x2 c186 a7 b8 b2
    have b11 : ¬ v96 := un3x1 c415 b9 g17
    have b12 : v63 := up4x2 c26 b6 b10 b4
    have b13 : v30 := up4x1 c69 a7 b11 a12
    have b14 : ¬ v7 := un3x0 c223 b12 a6
    have b15 : ¬ v1 := un4x0 c515 b13 b14 a1
    have b16 : ¬ v209 := fun z => c881 a0 a1 a2 a4 a3 z b12 b15 a6
    have b17 : ¬ v202 := un4x0 c321 b16 g13 a4
    exact c464 b15 b8 a0 b17
  have c901 : (¬ v149) → (¬ v240) → v0 → v127 → (¬ v103) → (¬ v25) → v20 → (¬ v261) → v49 → (¬ v249) → v118 → v184 → v222 → (¬ v216) → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v174 := un3x1 c506 a3 a14
    have b1 : ¬ v88 := un2x0 c792 a3
    have b2 : ¬ v86 := un3x0 c273 a3 g17
    have b3 : v141 := up3x1 c276 a3 g17
    have b4 : ¬ v61 := un3x0 c582 a3 g17
    have b5 : v52 := up4x1 c631 g4 b2 g14
    have b6 : v238 := fromNegation (fun z => c900 a4 b4 b1 a6 a7 z b3 a8 a9 a10 a0 a2 b0 b5 a11 a3 a5 a12 a13)
    have b7 : ¬ v198 := un3x1 c624 g2 b6
    have b8 : v31 := up4x0 c38 a4 b7 a1
    have b9 : v75 := up4x1 c76 a5 b7 a1
    have b10 : v64 := up4x2 c239 b9 g0 a0
    have b11 : v23 := up4x1 c300 b8 b4 g14
    exact c55 a2 b11 b10
  have c902 : (¬ v261) → (¬ v198) → (¬ v127) → v52 → (¬ v178) → v226 → (¬ v216) → (¬ v240) → (¬ v87) → v0 → v102 → (¬ v103) → (¬ v25) → v200 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have b0 : v135 := up4x1 c397 a8 a1 a7
    have b1 : v204 := up3x2 c561 a1 a13
    have b2 : v128 := up4x2 c615 b0 g0 a4
    have b3 : v69 := fromNegation (fun z => c845 a9 z a10 a4 a1 a7 a11 a12)
    have b4 : ¬ v252 := un4x1 c81 b1 g10 a6
    have b5 : ¬ v174 := un3x1 c272 b3 a5
    have b6 : ¬ v86 := un3x1 c332 a3 b2
    have b7 : v121 := up4x0 c580 b4 g13 a0
    exact c730 b7 b6 a2 b5
  have c903 : (¬ v202) → (¬ v103) → (¬ v31) → v86 → (¬ v135) → (¬ v87) → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v1 := up4x0 c464 a2 a1 a0
    have b1 : v29 := up4x0 c551 a5 a4 a0
    exact c195 b0 b1 a3
  have c904 : (¬ v135) → (¬ v87) → v49 → v86 → v20 → (¬ v127) → (¬ v261) → (¬ v103) → v54 → (¬ v81) → v104 → v0 → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have b0 : v69 := up4x2 c188 a8 a10 a12
    have b1 : v53 := up3x0 c490 a8 g15
    have b2 : v79 := up3x1 c553 b0 g17
    have b3 : ¬ v26 := un3x1 c317 a11 b2
    have b4 : ¬ v96 := un3x1 c415 b1 g17
    have b5 : ¬ v31 := un4x0 c16 a10 b3 a9
    have b6 : v202 := fromNegation (fun z => c903 z a7 b5 a3 a0 a1)
    have b7 : v227 := up4x2 c58 b6 g22 a6
    have b8 : v209 := up4x1 c321 b6 g13 a6
    have b9 : ¬ v175 := un3x1 c425 b0 b7
    have b10 : ¬ v106 := un4x0 c44 b8 b4 b9
    have b11 : ¬ v138 := un4x0 c308 b8 a5 b9
    have b12 : v29 := up4x1 c581 a2 a1 b11
    have b13 : v1 := up4x1 c636 a4 b5 b10
    exact c195 b13 b12 a3
  have c905 : v20 → v209 → v52 → (¬ v23) → v106 → (¬ v69) → v227 → v86 → v55 → (¬ v178) → v47 → (¬ v143) → v0 → (¬ v31) → v117 → (¬ v87) → v49 → (¬ v247) → (¬ v216) → (¬ v6) → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have b0 : v24 := up4x1 c716 a10 a5 a20
    have b1 : ¬ v88 := fun z => c854 z a5 a12 a2 a14 a9 a1 a15 a16 a17 a3 a18 a19
    have b2 : v146 := up4x3 c47 a4 a1 b1
    have b3 : ¬ v63 := un3x0 c536 b2 a6
    have b4 : ¬ v70 := un3x2 c646 a12 b0
    have b5 : v29 := up4x1 c713 a10 b1 a11
    have b6 : ¬ v112 := un4x1 c719 a8 b4 a9
    have b7 : ¬ v1 := un3x0 c195 b5 a7
    have b8 : v225 := up4x3 c447 a4 a1 b6
    have b9 : ¬ v4 := un3x1 c120 b7 a13
    have b10 : ¬ v144 := un3x0 c124 b8 g9
    have b11 : ¬ v45 := un4x0 c143 a3 b3 b10
    exact c183 a0 b9 b11 g25
  have c906 : v20 → (¬ v127) → (¬ v178) → v52 → v0 → v117 → v49 → (¬ v247) → (¬ v216) → (¬ v173) → v56 → (¬ v261) → (¬ v103) → v118 → (¬ v249) → v222 → v226 → (¬ v240) → v102 → (¬ v25) → v200 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have b0 : ¬ v87 := un3x1 c198 a3 a21
    have b1 : v198 := fromNegation (fun z => c902 a11 z a1 a3 a2 a16 a8 a17 b0 a4 a18 a12 a19 a20)
    have b2 : ¬ v238 := un3x2 c624 g2 b1
    have b3 : ¬ v135 := un4x0 c720 b1 a1 a9
    have b4 : v47 := up3x0 c269 a6 b2
    have b5 : v252 := up4x1 c437 b2 g13 a11
    have b6 : ¬ v111 := un3x0 c573 a15 b5
    have b7 : v116 := up3x0 c586 a13 b2
    have b8 : v55 := up4x2 c684 b4 g4 b6
    have b9 : v35 := up4x1 c63 b4 a1 a9
    have b10 : ¬ v204 := un4x0 c81 b5 g10 a8
    have b11 : v86 := up4x1 c230 b7 a1 a9
    have b12 : ¬ v81 := un3x0 c316 a15 b5
    have b13 : ¬ v128 := un3x2 c332 a3 b11
    have b14 : ¬ v143 := un3x0 c375 a15 b5
    have b15 : v136 := up4x2 c645 a13 b0 b10
    have b16 : ¬ v203 := un4x1 c343 b15 b13 a2
    have b17 : v104 := up4x1 c40 a13 b16 a14
    have b18 : ¬ v54 := fun z => c904 b3 b0 a6 b11 a0 a1 a11 a12 z b12 b17 a4 a9
    have b19 : v106 := up4x3 c539 a6 g4 b18
    have b20 : v202 := up4x3 c677 g4 b18 a12
    have b21 : v227 := up4x2 c58 b20 g22 a11
    have b22 : v209 := up4x1 c321 b20 g13 a11
    have b23 : v109 := up4x2 c45 b19 b22 a8
    have b24 : v61 := up4x2 c342 b8 b23 b13
    have b25 : ¬ v6 := un3x0 c455 b8 b23
    have b26 : ¬ v23 := un3x1 c610 a4 b24
    have b27 : v79 := up3x1 c637 a10 b23
    have b28 : ¬ v26 := un3x1 c317 a4 b27
    have b29 : ¬ v31 := un4x0 c16 b17 b28 b12
    have b30 : v69 := fromNegation (fun z => c905 a0 b22 a3 b26 b19 z b21 b11 b8 a2 b4 b14 a4 b29 a5 b0 a6 a7 a8 b25 a9)
    have b31 : ¬ v175 := un3x1 c425 b30 b21
    have b32 : v96 := up4x2 c44 b19 b22 b31
    have b33 : ¬ v138 := un4x0 c308 b22 a1 b31
    have b34 : ¬ v53 := un3x0 c415 b32 g17
    have b35 : ¬ v2 := un4x0 c110 b9 b25 b34
    have b36 : ¬ v36 := un4x0 c400 g4 b34 g15
    exact c550 a0 b35 b36 b33
  have c907 : v227 → (¬ v103) → (¬ v87) → v102 → (¬ v178) → (¬ v240) → (¬ v25) → v0 → (¬ v173) → (¬ v127) → v209 → (¬ v52) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have b0 : v138 := up4x3 c106 g4 a11 a2
    have b1 : v135 := up4x3 c226 g4 a11 a2
    have b2 : v175 := up4x3 c308 b0 a10 a9
    have b3 : ¬ v69 := un3x0 c425 b2 a0
    have b4 : ¬ v198 := un4x1 c720 b1 a9 a8
    exact c845 a7 b3 a3 a4 b4 a5 a1 a6
  have c908 : v209 → v106 → (¬ v198) → v227 → (¬ v240) → (¬ v135) → v0 → v102 → (¬ v178) → (¬ v103) → (¬ v25) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : v36 := up4x0 c236 a5 a2 a4
    have b1 : v69 := fromNegation (fun z => c845 a6 z a7 a8 a2 a4 a9 a10)
    have b2 : v53 := up4x2 c400 b0 g4 g15
    have b3 : ¬ v96 := un3x1 c415 b2 g17
    have b4 : ¬ v175 := un3x1 c425 b1 a3
    exact c44 a1 a0 b3 b4
  have c909 : (¬ v138) → v20 → (¬ v53) → v35 → (¬ v6) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : ¬ v2 := un4x0 c110 a3 a4 a2
    have b1 : v36 := up4x2 c550 a1 b0 a0
    exact c400 b1 g4 a2 g15
  have c910 : v154 → v0 → (¬ v54) → (¬ v178) → (¬ v173) → (¬ v249) → v20 → v49 → (¬ v25) → (¬ v127) → v222 → (¬ v216) → (¬ v261) → (¬ v240) → v102 → (¬ v103) → (¬ v52) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have b0 : v106 := up4x3 c539 a7 g4 a2
    have b1 : v202 := up4x3 c677 g4 a2 a15
    have b2 : v209 := up4x1 c321 b1 g13 a12
    have b3 : v109 := up4x2 c45 b0 b2 a11
    have b4 : v227 := up4x2 c58 b1 g22 a12
    have b5 : v87 := fromNegation (fun z => c907 b4 a15 z a14 a3 a13 a8 a1 a4 a9 b2 a16)
    have b6 : ¬ v135 := un3x1 c29 b5 g0
    have b7 : ¬ v138 := un3x1 c575 b5 b2
    have b8 : v198 := fromNegation (fun z => c908 b2 b0 z b4 a13 b6 a1 a14 a3 a15 a8)
    have b9 : ¬ v238 := un3x2 c624 g2 b8
    have b10 : v47 := up3x0 c269 a7 b9
    have b11 : v252 := up4x1 c437 b9 g13 a12
    have b12 : ¬ v111 := un3x0 c573 a10 b11
    have b13 : v55 := up4x2 c684 b10 g4 b12
    have b14 : v35 := up4x1 c63 b10 a9 a4
    have b15 : ¬ v204 := un4x0 c81 b11 g10 a11
    have b16 : v76 := up4x2 c339 a7 a8 b15
    have b17 : ¬ v6 := un3x0 c455 b13 b3
    have b18 : v53 := fromNegation (fun z => c909 b7 a6 z b14 b17)
    have b19 : ¬ v96 := un3x1 c415 b18 g17
    have b20 : ¬ v136 := un4x1 c461 b5 b19 a4
    have b21 : v175 := up4x3 c44 b0 b2 b19
    have b22 : v203 := up4x2 c155 a0 b20 a5
    have b23 : ¬ v69 := un3x0 c425 b21 b4
    have b24 : v70 := up4x2 c521 b16 b22 a3
    have b25 : ¬ v24 := un3x1 c646 a1 b24
    exact c716 b10 b25 b23 a4
  have c911 : v93 → v0 → v198 → (¬ v173) → (¬ v96) → (¬ v261) → (¬ v178) → v154 → (¬ v249) → (¬ v52) → (¬ v6) → v49 → (¬ v25) → (¬ v216) → (¬ v127) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have b0 : ¬ v238 := un3x2 c624 g2 a2
    have b1 : ¬ v135 := un4x0 c720 a2 a14 a3
    have b2 : v152 := up3x0 c206 a7 b0
    have b3 : v87 := up4x2 c226 g4 a9 b1
    have b4 : v47 := up3x0 c269 a11 b0
    have b5 : v252 := up4x1 c437 b0 g13 a5
    have b6 : ¬ v136 := un4x1 c461 b3 a4 a3
    have b7 : ¬ v90 := un4x0 c643 b2 a4 a3
    have b8 : ¬ v204 := un4x0 c81 b5 g10 a13
    have b9 : v203 := up4x2 c155 a7 b6 a8
    have b10 : v76 := up4x2 c339 a11 a12 b8
    have b11 : v156 := up4x3 c398 a10 a9 b7
    have b12 : v202 := up3x2 c438 b1 b11
    have b13 : v70 := up4x2 c521 b10 b9 a6
    have b14 : ¬ v24 := un3x1 c646 a1 b13
    have b15 : v163 := up4x1 c687 b11 g13 a5
    have b16 : v69 := up4x2 c716 b4 b14 a3
    have b17 : v227 := up4x2 c58 b12 g22 a5
    have b18 : v175 := up4x3 c67 a0 b15 a4
    exact c425 b16 b18 b17
  have c912 : (¬ v261) → False := fun a0 => by
    have b0 : v226 := up4x1 c724 g26 g13 a0
    have b1 : v235 := up4x1 c527 g27 g13 a0
    have b2 : ¬ v215 := un3x1 c265 g17 b1
    have b3 : v200 := up4x1 c837 a0 b0 b2
    have b4 : ¬ v244 := un3x2 c707 g2 b3
    have b5 : v232 := up4x3 c740 b3 g10 g8
    have b6 : v154 := up4x0 c15 b4 g13 a0
    have b7 : v153 := up3x0 c103 b6 g18
    have b8 : v20 := up4x0 c164 b4 g13 a0
    have b9 : v49 := up4x0 c349 b4 g13 a0
    have b10 : v118 := up4x0 c374 b4 g13 a0
    have b11 : v233 := up3x1 c498 b5 g23
    have b12 : ¬ v114 := un3x0 c509 b5 g23
    have b13 : v16 := up4x1 c545 b8 g10 b2
    have b14 : ¬ v247 := un3x1 c564 b4 g13
    have b15 : v85 := up4x0 c574 b4 g13 a0
    have b16 : v74 := up4x1 c593 b15 g10 b2
    have b17 : ¬ v240 := un4x0 c602 b4 g13 a0
    have b18 : v48 := up3x0 c656 b9 g18
    have b19 : ¬ v149 := un3x0 c696 b11 g9
    have b20 : ¬ v178 := un3x0 c710 b11 g9
    have b21 : v134 := up4x1 c722 b6 g10 b2
    have b22 : v42 := up4x1 c85 b9 g10 b2
    have b23 : v56 := up4x2 c132 b18 g4 b12
    have b24 : v117 := up3x0 c261 b10 g18
    have b25 : v236 := up3x1 c306 b11 g9
    have b26 : ¬ v216 := un3x1 c33 g17 b25
    have b27 : v102 := up4x1 c139 b24 g10 g8
    have b28 : ¬ v173 := fun z => c879 a0 b26 z b27 b24 b20 b8 b3 b10 b17 b21 b6 b13 b16 b9 b25 b22 b18 b19 b14 b7 b23 b0
    have b29 : v222 := up4x3 c238 g2 b3 b28
    have b30 : v221 := up4x3 c365 g2 g0 b28
    have b31 : ¬ v250 := un3x1 c502 b30 g9
    have b32 : ¬ v249 := un3x0 c150 b31 g23
    have b33 : v184 := up4x2 c478 g2 b3 b32
    have b34 : v0 := fromNegation (fun z => c887 b17 b6 z b28 b0 a0 b27 b20 b3 b9 b8 b29 b26 b10 b32 b21 b13)
    have b35 : ¬ v25 := un3x1 c579 b34 b16
    have b36 : ¬ v103 := fun z => c897 a0 b29 z b0 b17 b3 b20 b26 b8 b28 b9 b22 b34 b21 b35 b6 b19
    have b37 : ¬ v127 := fun z => c901 b19 b17 b34 z b36 b35 b8 a0 b9 b32 b10 b33 b29 b26 b0
    have b38 : ¬ v52 := fun z => c906 b8 b37 b20 z b34 b24 b9 b14 b26 b28 b23 a0 b36 b10 b32 b29 b0 b17 b27 b35 b3 b21
    have b39 : v54 := fromNegation (fun z => c910 b6 b34 z b20 b28 b32 b8 b9 b35 b37 b29 b26 a0 b17 b27 b36 b38)
    have b40 : v93 := up4x3 c159 b9 g4 b38
    have b41 : ¬ v6 := un3x0 c399 b39 b27
    have b42 : v53 := up3x0 c490 b39 g15
    have b43 : ¬ v96 := un3x1 c415 b42 g17
    have b44 : ¬ v198 := fun z => c911 b40 b34 z b28 b43 a0 b20 b6 b32 b38 b41 b9 b35 b26 b37
    have b45 : v204 := up3x2 c561 b44 b3
    have b46 : v69 := fromNegation (fun z => c845 b34 z b27 b20 b44 b17 b36 b35)
    have b47 : ¬ v174 := un3x1 c272 b46 b0
    have b48 : ¬ v136 := un4x0 c485 b45 b37 b47
    have b49 : ¬ v90 := un4x0 c679 b6 b43 b47
    have b50 : v87 := up4x2 c294 g4 b38 b48
    have b51 : v156 := up4x3 c398 b41 b38 b49
    have b52 : v163 := up4x1 c687 b51 g13 a0
    have b53 : ¬ v135 := un3x1 c29 b50 g0
    have b54 : v175 := up4x3 c67 b40 b52 b43
    have b55 : ¬ v227 := un3x2 c425 b46 b54
    have b56 : v202 := up3x2 c438 b53 b51
    exact c58 b56 g22 b55 a0
  have g28 : v261 := up1x0 c912
  have g29 : ¬ v250 := un3x0 c57 g9 g28
  have g30 : ¬ v249 := un3x0 c150 g29 g23
  have g31 : ¬ v162 := un3x0 c323 g9 g28
  have g32 : ¬ v188 := un3x0 c434 g9 g28
  have g33 : ¬ v187 := un3x0 c494 g32 g23
  have g34 : ¬ v225 := un3x0 c535 g9 g28
  have g35 : ¬ v233 := un3x0 c632 g9 g28
  have g36 : ¬ v161 := un3x0 c50 g31 g23
  have g37 : ¬ v224 := un3x0 c275 g34 g23
  have g38 : ¬ v244 := un4x1 c295 g1 g8 g35
  have g39 : ¬ v209 := un4x0 c362 g10 g8 g35
  have g40 : v42 := up4x0 c457 g10 g8 g35
  have g41 : v16 := up4x0 c483 g10 g8 g35
  have g42 : ¬ v232 := un3x0 c498 g35 g23
  have g43 : ¬ v247 := un3x1 c564 g38 g13
  have g44 : ¬ v215 := un3x1 c715 g8 g37
  have g45 : ¬ v200 := un4x0 c740 g10 g8 g42
  have g46 : v103 := up4x0 c54 g45 g38 g13
  have g47 : ¬ v204 := un4x0 c80 g10 g8 g42
  have g48 : v17 := up4x0 c163 g45 g38 g13
  have g49 : ¬ v245 := un3x1 c235 g38 g13
  have g50 : v235 := up4x2 c340 g10 g44 g13
  have g51 : v135 := up4x0 c409 g45 g38 g13
  have g52 : v75 := up4x0 c530 g45 g38 g13
  have g53 : v43 := up4x0 c546 g45 g38 g13
  have g54 : v109 := up4x2 c548 g46 g0 g8
  have g55 : ¬ v4 := un3x0 c625 g53 g0
  have g56 : v46 := up4x1 c694 g55 g39 g13
  have g57 : ¬ v54 := un3x0 c732 g46 g0
  have g58 : ¬ v87 := un3x0 c29 g51 g0
  have g59 : v141 := up4x2 c117 g51 g0 g8
  have g60 : ¬ v62 := un3x0 c153 g51 g0
  have g61 : ¬ v25 := un3x0 c221 g52 g0
  have g62 : v44 := up3x0 c283 g56 g47
  have g63 : v104 := up4x2 c336 g4 g57 g47
  have g64 : v79 := up4x2 c484 g52 g0 g8
  have g65 : v59 := up4x3 c516 g53 g0 g4
  have g66 : v78 := up4x1 c60 g61 g39 g13
  have g67 : v106 := up3x2 c88 g57 g66
  have g68 : v105 := up3x0 c93 g67 g25
  have c913 : v138 → v69 → (¬ v127) → (¬ v238) → (¬ v198) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v237 := up3x2 c334 a4 g0
    have b1 : v252 := up4x2 c571 a4 a3 g13
    have b2 : ¬ v222 := un4x0 c341 b1 g8 g35
    have b3 : v173 := up4x2 c728 a0 a2 b2
    have b4 : v221 := up3x1 c46 g24 b0
    exact c507 a1 b3 b4
  have c914 : v90 → v154 → v0 → v198 → (¬ v113) → v252 → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v230 := up4x3 c525 a0 a1 a4
    have b1 : ¬ v82 := un3x0 c542 b0 a5
    have b2 : v114 := up4x2 c668 a0 a1 g42
    have b3 : v27 := up4x2 c71 g53 a3 b1
    have b4 : ¬ v83 := un3x2 c572 a2 b3
    exact c4 g65 b4 b2
  have c915 : (¬ v29) → (¬ v178) → (¬ v23) → v0 → v90 → (¬ v192) → (¬ v127) → v138 → v229 → (¬ v142) → v136 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have b0 : ¬ v172 := un4x0 c185 g1 a1 g42
    have b1 : v97 := up4x2 c388 g46 g0 a1
    have b2 : v128 := up4x2 c615 g51 g0 a1
    have b3 : v217 := up4x3 c712 a10 a6 b0
    have b4 : v35 := up4x1 c82 g53 a6 b0
    have b5 : ¬ v238 := un4x1 c179 b3 g8 g42
    have b6 : ¬ v2 := un3x0 c446 b4 b2
    have b7 : v70 := up4x2 c481 g52 g0 a1
    have b8 : ¬ v24 := un3x1 c646 a3 b7
    have b9 : v37 := up4x2 c345 g48 b6 a9
    have b10 : v69 := up4x2 c540 g53 b8 b0
    have b11 : v198 := fromNegation (fun z => c913 a7 b10 a6 b5 z)
    have b12 : v56 := up4x3 c237 b9 g59 g4
    have b13 : v173 := up4x3 c720 g51 b11 a6
    have b14 : ¬ v222 := un4x1 c24 b13 a1 g42
    have b15 : ¬ v113 := un3x1 c97 b12 a8
    have b16 : v252 := up4x2 c262 a5 b14 g13
    have b17 : ¬ v154 := fun z => c914 a4 z a3 b11 b15 b16
    have b18 : ¬ v139 := un4x0 c371 b17 g38 g13
    have b19 : v211 := up4x3 c608 a2 g60 b18
    have b20 : v1 := up4x0 c613 a0 g58 b18
    have b21 : ¬ v30 := un3x1 c529 b20 b1
    have b22 : v259 := up4x3 c534 b19 g45 g38
    have b23 : ¬ v230 := un3x0 c702 b16 b22
    have b24 : v96 := up4x2 c401 g53 b21 b0
    have b25 : ¬ v53 := un3x0 c415 b24 g17
    have b26 : v169 := up4x3 c562 g4 b25 g15
    have b27 : v98 := up4x3 c595 g53 g4 b25
    have b28 : v183 := up4x1 c319 b26 g38 g13
    exact c549 b27 b28 b15 b23
  have c916 : (¬ v139) → (¬ v23) → v198 → (¬ v192) → (¬ v251) → v30 → (¬ v29) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have b0 : v211 := up4x3 c608 a1 g60 a0
    have b1 : v1 := up4x0 c613 a6 g58 a0
    have b2 : ¬ v100 := un3x2 c676 b1 a5
    have b3 : v221 := up4x2 c174 b0 a3 a4
    have b4 : ¬ v32 := un3x1 c418 b1 g54
    have b5 : v111 := up4x3 c590 g53 a2 b4
    have b6 : ¬ v110 := un4x0 c605 g1 b2 g33
    have b7 : ¬ v55 := un3x0 c470 b5 b3
    exact c520 g53 g4 b7 b6
  have c917 : v90 → v0 → v198 → (¬ v142) → (¬ v29) → (¬ v192) → (¬ v23) → v184 → v229 → (¬ v128) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have b0 : v177 := up4x3 c298 g51 a2 a9
    have b1 : ¬ v251 := un3x2 c497 b0 a8
    have b2 : ¬ v97 := un3x0 c660 b0 a8
    have b3 : ¬ v96 := un3x0 c5 b2 g17
    have b4 : ¬ v70 := un3x0 c204 b0 a8
    have b5 : v53 := up4x2 c329 g40 g4 b3
    have b6 : ¬ v99 := un3x1 c95 b5 a7
    have b7 : v30 := up4x2 c738 g53 a2 b6
    have b8 : v139 := fromNegation (fun z => c916 z a6 a2 a5 b1 b7 a4)
    have b9 : v154 := up4x1 c371 b8 g38 g13
    have b10 : v100 := up4x2 c557 a0 b9 g33
    have b11 : ¬ v1 := un3x0 c676 b7 b10
    have b12 : v73 := up3x1 c192 g65 b10
    have b13 : ¬ v24 := un3x1 c547 a1 b12
    have b14 : ¬ v2 := un3x1 c644 b11 a4
    have b15 : ¬ v37 := un4x0 c56 g59 b13 b4
    exact c345 g48 b14 b15 a3
  have c918 : v90 → v154 → v0 → (¬ v97) → (¬ v176) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v179 := up4x3 c729 a0 a1 a3
    have b1 : v100 := up4x2 c557 a0 a1 g33
    have b2 : ¬ v70 := un3x0 c70 b0 g50
    have b3 : v24 := up4x1 c290 g53 b2 a4
    have b4 : ¬ v73 := un3x2 c547 a2 b3
    exact c192 g65 b4 b1
  have c919 : (¬ v139) → (¬ v29) → (¬ v198) → (¬ v26) → v0 → (¬ v176) → v221 → v178 → (¬ v23) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v211 := up4x3 c608 a8 g60 a0
    have b1 : v1 := up4x0 c613 a1 g58 a0
    have b2 : v234 := up4x3 c231 b0 g10 g8
    have b3 : ¬ v32 := un3x1 c418 b1 g54
    have b4 : ¬ v70 := un3x0 c449 a7 b2
    have b5 : v24 := up4x1 c290 g53 b4 a5
    have b6 : ¬ v73 := un3x2 c547 a4 b5
    have b7 : ¬ v80 := un4x0 c689 g1 b6 g33
    have b8 : v217 := up4x3 c31 g62 a3 b7
    have b9 : ¬ v238 := un4x1 c179 b8 g8 g42
    have b10 : ¬ v100 := un3x2 c192 g65 b6
    have b11 : v252 := up4x2 c571 a2 b9 g13
    have b12 : ¬ v110 := un4x0 c605 g1 b10 g33
    have b13 : ¬ v222 := un4x0 c341 b11 g8 g35
    have b14 : v111 := up4x2 c390 g56 b3 b13
    have b15 : ¬ v55 := un3x0 c470 b14 a6
    exact c520 g53 g4 b15 b12
  have c920 : (¬ v52) → (¬ v127) → v0 → (¬ v26) → False := fun a0 a1 a2 a3 => by
    have b0 : ¬ v29 := un3x1 c651 g4 a0
    have b1 : ¬ v23 := un3x1 c205 g4 b0
    have b2 : v86 := up4x2 c631 g4 a0 g14
    have b3 : ¬ v129 := un3x1 c180 b2 g11
    have b4 : v88 := up4x3 c693 g40 g4 a0
    have b5 : ¬ v142 := un3x1 c87 b4 g1
    have b6 : v61 := up4x2 c142 g40 b1 a1
    have b7 : v63 := up4x2 c68 g53 b1 b5
    have b8 : v138 := up4x3 c106 g4 a0 g58
    have b9 : ¬ v213 := un3x2 c169 b7 g59
    have b10 : v136 := up4x3 c294 g4 a0 g58
    have b11 : v90 := up4x3 c451 g53 g4 a0
    have b12 : v229 := up4x3 c692 g0 g10 b9
    have b13 : ¬ v192 := un3x1 c138 g10 b9
    have b14 : v178 := fromNegation (fun z => c915 b0 z b1 a2 b11 b13 a1 b8 b12 b5 b10)
    have b15 : v184 := up3x1 c134 b14 b12
    have b16 : ¬ v128 := un3x1 c493 b6 b14
    have b17 : ¬ v198 := fun z => c917 b11 a2 z b5 b0 b13 b1 b15 b12 b16
    have b18 : v237 := up3x2 c334 b17 g0
    have b19 : ¬ v176 := un3x0 c603 g12 b18
    have b20 : v221 := up3x1 c46 g24 b18
    have b21 : v139 := fromNegation (fun z => c919 z b0 b17 a3 a2 b19 b20 b14 b1)
    have b22 : v154 := up4x1 c371 b21 g38 g13
    have b23 : v97 := fromNegation (fun z => c918 b11 b22 a2 z b19)
    have b24 : ¬ v53 := un3x0 c524 b23 b14
    have b25 : v98 := up4x3 c595 g53 g4 b24
    have b26 : ¬ v181 := un3x1 c209 b25 b18
    have b27 : v96 := up4x3 c329 g40 g4 b24
    have b28 : v238 := up4x3 c115 b8 b3 b26
    have b29 : ¬ v217 := un4x0 c179 b28 g8 g42
    have b30 : ¬ v172 := un3x1 c328 b27 g1
    exact c712 b10 a1 b30 b29
  have c921 : (¬ v23) → (¬ v198) → (¬ v88) → (¬ v142) → v221 → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v63 := up4x2 c68 g53 a0 a3
    have b1 : ¬ v143 := un3x1 c348 b0 a4
    have b2 : v217 := up4x3 c413 g63 a2 a3
    have b3 : ¬ v238 := un4x1 c179 b2 g8 g42
    have b4 : v222 := up4x3 c287 g67 a2 b1
    have b5 : ¬ v252 := un4x1 c341 b4 g8 g35
    exact c571 a1 b3 b5 g13
  have c922 : (¬ v26) → v237 → (¬ v128) → (¬ v176) → v142 → v0 → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : ¬ v217 := un3x1 c299 a4 a1
    have b1 : v179 := up4x3 c140 a4 g1 a2
    have b2 : ¬ v70 := un3x0 c70 b1 g50
    have b3 : v24 := up4x1 c290 g53 b2 a3
    have b4 : ¬ v73 := un3x2 c547 a5 b3
    have b5 : ¬ v80 := un4x0 c689 g1 b4 g33
    exact c31 g62 a0 b5 b0
  have c923 : v0 → (¬ v128) → (¬ v88) → v221 → (¬ v198) → (¬ v176) → (¬ v26) → v237 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : ¬ v142 := fun z => c922 a6 a7 a1 a5 z a0
    have b1 : ¬ v110 := un3x1 c90 a2 b0
    have b2 : v23 := fromNegation (fun z => c921 z a4 a2 b0 a3)
    have b3 : ¬ v61 := un3x2 c610 a0 b2
    have b4 : ¬ v55 := un4x0 c342 g54 b3 a1
    exact c520 g53 g4 b4 b1
  have c924 : v0 → (¬ v127) → (¬ v198) → (¬ v26) → v52 → (¬ v88) → False := fun a0 a1 a2 a3 a4 a5 => by
    have b0 : v237 := up3x2 c334 a2 g0
    have b1 : ¬ v176 := un3x0 c603 g12 b0
    have b2 : v221 := up3x1 c46 g24 b0
    have b3 : v128 := fromNegation (fun z => c923 a0 z a5 b2 a2 b1 a3 b0)
    have b4 : ¬ v86 := un3x1 c332 a4 b3
    have b5 : v172 := up4x3 c429 g46 b4 a1
    have b6 : ¬ v217 := un3x1 c614 b5 b0
    have b7 : v80 := up4x2 c31 g62 a3 b6
    have b8 : v178 := up4x2 c185 b5 g1 g42
    have b9 : ¬ v61 := un3x0 c493 b3 b8
    have b10 : v66 := up4x2 c519 b7 g1 g36
    have b11 : v23 := up4x1 c142 g40 b9 a1
    exact c467 a0 b11 b10
  have c925 : v0 → v23 → v198 → v52 → (¬ v127) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : ¬ v66 := un3x2 c467 a0 a1
    have b1 : ¬ v61 := un3x2 c610 a0 a1
    have b2 : ¬ v92 := un3x2 c681 g65 b0
    have b3 : ¬ v110 := un4x0 c131 g1 b2 g36
    have b4 : v55 := up4x2 c520 g53 g4 b3
    have b5 : ¬ v213 := un3x2 c167 b4 g54
    have b6 : v128 := up4x3 c342 b4 g54 b1
    have b7 : v229 := up4x3 c692 g0 g10 b5
    have b8 : ¬ v177 := un3x1 c697 b6 b7
    have b9 : v97 := up4x2 c257 g46 a2 b8
    have b10 : ¬ v86 := un3x1 c332 a3 b6
    have b11 : v172 := up4x3 c429 g46 b10 a4
    have b12 : v178 := up4x2 c185 b11 g1 g42
    have b13 : ¬ v96 := un3x0 c328 b11 g1
    have b14 : v53 := up4x2 c329 g40 g4 b13
    exact c524 b14 b9 b12
  have c926 : v61 → (¬ v127) → v198 → (¬ v86) → False := fun a0 a1 a2 a3 => by
    have b0 : v130 := up4x3 c247 g46 a2 a3
    have b1 : ¬ v184 := un3x2 c351 a0 b0
    have b2 : v172 := up4x3 c429 g46 a3 a1
    exact c135 b2 g1 b1 g30
  have c927 : v142 → v86 → v198 → v52 → False := fun a0 a1 a2 a3 => by
    have b0 : v157 := up4x2 c199 a0 g1 g30
    have b1 : ¬ v91 := un3x1 c641 a3 b0
    have b2 : v131 := up4x2 c465 a0 g1 g33
    have b3 : v29 := up4x2 c291 g53 a2 b1
    exact c424 b3 a1 b2
  have c928 : v0 → (¬ v127) → (¬ v26) → False := fun a0 a1 a2 => by
    have b0 : v52 := up4x0 c920 a1 a0 a2
    have b1 : ¬ v88 := un3x1 c23 b0 g59
    have b2 : v198 := fromNegation (fun z => c924 a0 a1 z a2 b0 b1)
    have b3 : ¬ v23 := fun z => c925 a0 z b2 b0 a1
    have b4 : v61 := up4x2 c142 g40 b3 a1
    have b5 : v143 := up4x3 c161 g46 b2 b1
    have b6 : v86 := up4x3 c926 b4 a1 b2
    have b7 : ¬ v142 := un4x0 c927 b6 b2 b0
    have b8 : v63 := up4x2 c68 g53 b3 b7
    have b9 : ¬ v110 := un3x1 c90 b1 b7
    have b10 : v29 := up4x1 c113 g53 b1 b7
    have b11 : ¬ v213 := un3x2 c169 b8 g59
    have b12 : ¬ v1 := un3x0 c195 b10 b6
    have b13 : ¬ v128 := un3x2 c332 b0 b6
    have b14 : ¬ v221 := un3x2 c348 b8 b5
    have b15 : v32 := up4x2 c499 g48 b12 b9
    have b16 : v229 := up4x3 c692 g0 g10 b11
    have b17 : ¬ v192 := un3x1 c138 g10 b11
    have b18 : v177 := up4x3 c298 g51 b2 b13
    have b19 : ¬ v251 := un3x2 c497 b18 b16
    have b20 : ¬ v211 := un4x0 c174 b17 b14 b19
    have b21 : ¬ v70 := un3x0 c204 b18 b16
    have b22 : ¬ v227 := un4x0 c382 g28 b14 b19
    have b23 : v24 := up4x2 c404 b15 g54 b21
    have b24 : ¬ v73 := un3x2 c547 a0 b23
    have b25 : v107 := up4x2 c606 g4 g57 b20
    have b26 : ¬ v146 := un4x1 c182 b8 b24 g32
    exact c410 b25 b1 b26 b22
  have c929 : (¬ v128) → (¬ v61) → v229 → v198 → (¬ v172) → False := fun a0 a1 a2 a3 a4 => by
    have b0 : v177 := up4x3 c298 g51 a3 a0
    have b1 : ¬ v55 := un4x0 c342 g54 a1 a0
    have b2 : v110 := up4x3 c520 g53 g4 b1
    have b3 : ¬ v97 := un3x0 c660 b0 a2
    have b4 : v96 := up3x0 c683 b2 a4
    exact c5 b4 b3 g17
  have c930 : (¬ v29) → v198 → v52 → (¬ v88) → False := fun a0 a1 a2 a3 => by
    have b0 : v142 := up4x3 c113 g53 a0 a3
    have b1 : v157 := up4x2 c199 b0 g1 g30
    have b2 : v91 := up4x3 c291 g53 a1 a0
    exact c641 a2 b2 b1
  have c931 : (¬ v53) → v198 → v229 → (¬ v172) → (¬ v23) → v52 → v29 → v129 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : v96 := up4x2 c597 g4 a0 a3
    have b1 : v169 := up4x3 c562 g4 a0 g15
    have b2 : ¬ v10 := un3x0 c629 b0 g17
    have b3 : v183 := up4x1 c319 b1 g38 g13
    have b4 : v149 := up4x2 c504 a7 b3 g42
    have b5 : ¬ v89 := un3x1 c89 a5 b4
    have b6 : v148 := up4x3 c305 g46 a1 b5
    have b7 : v98 := up4x3 c595 g53 g4 a0
    have b8 : ¬ v64 := un3x0 c607 b6 a2
    have b9 : v92 := up4x2 c667 b7 b3 g36
    have b10 : ¬ v40 := un4x0 c20 g17 a4 b8
    have b11 : v3 := up4x1 c268 g48 b10 a3
    have b12 : ¬ v1 := un3x0 c650 a6 b9
    exact c170 b12 b11 b2
  have c932 : (¬ v23) → v97 → v229 → v52 → v198 → (¬ v172) → v29 → (¬ v61) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have b0 : v129 := up4x3 c647 g53 a0 a7
    have b1 : v53 := fromNegation (fun z => c931 z a4 a2 a5 a0 a3 a6 b0)
    have b2 : ¬ v96 := un3x1 c415 b1 g17
    have b3 : ¬ v98 := un3x1 c459 b1 g11
    have b4 : ¬ v110 := un3x1 c683 b2 a5
    have b5 : v183 := up4x1 c352 b3 g38 g13
    have b6 : v30 := up4x1 c401 g53 b2 a5
    have b7 : v149 := up4x2 c504 b0 b5 g42
    have b8 : ¬ v1 := un3x0 c529 b6 a1
    have b9 : ¬ v89 := un3x1 c89 a3 b7
    have b10 : v148 := up4x3 c305 g46 a4 b9
    have b11 : v32 := up4x2 c499 g48 b8 b4
    have b12 : ¬ v64 := un3x0 c607 b10 a2
    exact c695 b11 g54 a0 b12
  have c933 : (¬ v66) → v0 → (¬ v96) → (¬ v172) → (¬ v192) → (¬ v251) → v127 → v97 → v198 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v53 := up4x1 c597 g4 a2 a3
    have b1 : v70 := up3x1 c116 b0 a7
    have b2 : ¬ v24 := un3x1 c646 a1 b1
    have b3 : v173 := up4x3 c326 g46 a8 a2
    have b4 : ¬ v221 := un3x2 c297 a6 b3
    have b5 : ¬ v227 := un4x0 c382 g28 b4 a5
    have b6 : v69 := up4x2 c540 g53 b2 a3
    have b7 : ¬ v175 := un4x1 c34 b6 a0 g31
    have b8 : ¬ v211 := un4x0 c174 a4 b4 a5
    have b9 : ¬ v107 := un4x0 c563 a2 b7 b5
    exact c606 g4 g57 b9 b8
  have c934 : v0 → (¬ v172) → (¬ v192) → v198 → v127 → v229 → v52 → (¬ v61) → (¬ v88) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have b0 : v128 := fromNegation (fun z => c929 z a7 a5 a3 a1)
    have b1 : v29 := up4x0 c930 a3 a6 a8
    have b2 : ¬ v177 := un3x1 c697 b0 a5
    have b3 : v97 := up4x2 c257 g46 a3 b2
    have b4 : v23 := fromNegation (fun z => c932 z b3 a5 a6 a3 a1 b1 a7)
    have b5 : ¬ v64 := un3x2 c55 a0 b4
    have b6 : ¬ v66 := un3x2 c467 a0 b4
    have b7 : ¬ v92 := un3x2 c681 g65 b6
    have b8 : ¬ v89 := un3x2 c691 a6 b5
    have b9 : v148 := up4x3 c305 g46 a3 b8
    have b10 : ¬ v251 := un3x2 c600 b9 a5
    have b11 : v96 := fromNegation (fun z => c933 b6 a0 z a1 a2 b10 a4 b3 a3)
    have b12 : ¬ v53 := un3x0 c415 b11 g17
    have b13 : v169 := up4x3 c562 g4 b12 g15
    have b14 : v98 := up4x3 c595 g53 g4 b12
    have b15 : ¬ v183 := un4x1 c667 b14 b7 g36
    exact c319 b13 b15 g38 g13
  have c935 : (¬ v66) → (¬ v173) → (¬ v198) → (¬ v26) → False := fun a0 a1 a2 a3 => by
    have b0 : ¬ v80 := un4x0 c519 g1 a0 g36
    have b1 : ¬ v92 := un3x2 c681 g65 a0
    have b2 : v217 := up4x3 c31 g62 a3 b0
    have b3 : ¬ v238 := un4x1 c179 b2 g8 g42
    have b4 : v252 := up4x2 c571 a2 b3 g13
    have b5 : ¬ v222 := un4x0 c341 b4 g8 g35
    have b6 : v96 := up4x1 c151 g67 a1 b5
    have b7 : ¬ v53 := un3x0 c415 b6 g17
    have b8 : v169 := up4x3 c562 g4 b7 g15
    have b9 : v98 := up4x3 c595 g53 g4 b7
    have b10 : ¬ v183 := un4x1 c667 b9 b1 g36
    exact c319 b8 b10 g38 g13
  have c936 : v0 → False := fun a0 => by
    have b0 : ¬ v26 := un3x1 c317 a0 g64
    have b1 : v127 := up3x1 c928 a0 b0
    have b2 : ¬ v86 := un3x0 c273 b1 g17
    have b3 : ¬ v61 := un3x0 c582 b1 g17
    have b4 : v52 := up4x1 c631 g4 b2 g14
    have b5 : ¬ v172 := un3x1 c658 b1 g24
    have b6 : ¬ v213 := un3x2 c734 b1 g17
    have b7 : ¬ v88 := un2x0 c792 b1
    have b8 : ¬ v192 := un3x1 c138 g10 b6
    have b9 : v229 := up4x3 c692 g0 g10 b6
    have b10 : ¬ v198 := fun z => c934 a0 b5 b8 z b1 b9 b4 b3 b7
    have b11 : v237 := up3x2 c334 b10 g0
    have b12 : ¬ v147 := un3x0 c541 g12 b11
    have b13 : v221 := up3x1 c46 g24 b11
    have b14 : ¬ v173 := un3x1 c297 b1 b13
    have b15 : v66 := up4x0 c935 b14 b10 b0
    have b16 : ¬ v23 := un3x1 c467 a0 b15
    have b17 : v129 := up4x3 c647 g53 b16 b3
    have b18 : v142 := fromNegation (fun z => c921 b16 b10 b7 z b13)
    have b19 : v64 := up4x2 c213 g53 b16 b12
    have b20 : ¬ v217 := un3x1 c299 b18 b11
    have b21 : v238 := up3x2 c320 b20 g1
    have b22 : v96 := up4x1 c327 g63 b5 b20
    have b23 : ¬ v53 := un3x0 c415 b22 g17
    have b24 : v169 := up4x3 c562 g4 b23 g15
    have b25 : ¬ v252 := un3x2 c700 g12 b21
    have b26 : ¬ v150 := un3x1 c178 b19 g50
    have b27 : v183 := up4x1 c319 b24 g38 g13
    have b28 : v99 := up4x3 c333 g62 g4 b23
    have b29 : v185 := up4x1 c432 b24 b25 g13
    have b30 : v149 := up4x2 c504 b17 b27 g42
    have b31 : v89 := up4x2 c28 b28 b29 b26
    exact c89 b4 b31 b30
  have g69 : ¬ v0 := un1x0 c936
  have g70 : v107 := up4x3 c127 g69 g4 g57
  have g71 : ¬ v1 := un3x1 c154 g69 g4
  have g72 : ¬ v13 := un4x0 c162 g69 g4 g57
  have g73 : v53 := up4x2 c211 g69 g4 g15
  have g74 : ¬ v6 := un3x1 c383 g71 g4
  have g75 : v57 := up4x3 c392 g48 g69 g4
  have g76 : ¬ v96 := un3x1 c415 g73 g17
  have g77 : v74 := up4x1 c442 g75 g10 g7
  have g78 : v52 := up4x2 c458 g69 g4 g58
  have g79 : ¬ v98 := un3x1 c459 g73 g11
  have g80 : v55 := up4x3 c514 g41 g69 g4
  have g81 : v118 := up4x1 c526 g70 g38 g13
  have g82 : v108 := up4x3 c537 g69 g4 g57
  have g83 : v136 := up4x2 c645 g81 g58 g47
  have g84 : ¬ v110 := un3x1 c737 g80 g24
  have g85 : ¬ v88 := un3x1 c23 g78 g59
  have g86 : v56 := up3x1 c32 g80 g64
  have g87 : ¬ v213 := un3x2 c167 g80 g54
  have g88 : v117 := up3x0 c261 g81 g18
  have g89 : ¬ v115 := un3x1 c282 g86 g50
  have g90 : ¬ v8 := un3x1 c307 g74 g57
  have g91 : v183 := up4x1 c352 g79 g38 g13
  have g92 : v83 := up4x2 c420 g75 g81 g42
  have g93 : v32 := up4x2 c499 g48 g71 g84
  have g94 : v229 := up4x3 c692 g0 g10 g87
  have g95 : v29 := up3x0 c73 g93 g85
  have g96 : ¬ v113 := un3x1 c97 g86 g94
  have g97 : ¬ v192 := un3x1 c138 g10 g87
  have g98 : v102 := up4x1 c139 g88 g10 g8
  have c937 : v237 → False := fun a0 => by
    have b0 : ¬ v176 := un3x0 c603 g12 a0
    have b1 : v221 := up3x1 c46 g24 a0
    have b2 : ¬ v116 := un3x1 c53 g75 a0
    have b3 : v238 := up3x2 c586 b2 g81
    have b4 : ¬ v252 := un3x2 c700 g12 b3
    have b5 : v121 := up3x2 c108 b2 g81
    have b6 : ¬ v217 := un4x0 c179 b3 g8 g42
    have b7 : v18 := up4x0 c252 g47 b4 g13
    have b8 : v172 := up4x2 c327 g63 g76 b6
    have b9 : v142 := up4x2 c413 g63 g85 b6
    have b10 : v131 := up4x2 c465 b9 g1 g33
    have b11 : ¬ v127 := un3x0 c658 b8 g24
    have b12 : v178 := up4x2 c185 b8 g1 g42
    have b13 : v58 := up4x3 c250 b7 g69 g4
    have b14 : ¬ v86 := un3x1 c424 g95 b10
    have b15 : v128 := up4x2 c160 g46 b14 b0
    have b16 : v173 := up4x3 c357 g63 b14 b11
    have b17 : ¬ v69 := un3x0 c507 b16 b1
    have b18 : ¬ v179 := un3x1 c634 b15 g50
    have b19 : v70 := up4x2 c144 b13 b5 b18
    have b20 : v24 := up4x2 c177 g41 g69 b17
    exact c723 b20 b19 b12
  have g99 : ¬ v237 := un1x0 c937
  have g100 : v198 := up3x0 c334 g0 g99
  have g101 : v166 := up3x1 c369 g2 g100
  have g102 : ¬ v239 := un3x2 c444 g2 g100
  have g103 : ¬ v238 := un3x2 c624 g2 g100
  have g104 : v143 := up4x3 c161 g46 g100 g85
  have g105 : v217 := up3x0 c320 g1 g103
  have g106 : v173 := up4x3 c326 g46 g100 g76
  have g107 : v116 := up3x0 c586 g81 g103
  have g108 : v181 := up4x2 c621 g67 g79 g103
  have c938 : v172 → (¬ v127) → False := fun a0 a1 => by
    have b0 : v184 := up4x2 c135 a0 g1 g30
    have b1 : v178 := up4x2 c185 a0 g1 g42
    have b2 : ¬ v97 := un3x1 c524 g73 b1
    have b3 : v177 := up4x3 c257 g46 g100 b2
    have b4 : ¬ v128 := un3x0 c697 b3 g94
    have b5 : ¬ v70 := un3x0 c204 b3 g94
    have b6 : v61 := up4x2 c342 g80 g54 b4
    have b7 : v24 := up4x2 c404 g93 g54 b5
    have b8 : v86 := up4x3 c926 b6 a1 g100
    have b9 : ¬ v142 := un4x0 c927 b8 g100 g78
    have b10 : ¬ v101 := un3x1 c109 b2 g89
    have b11 : v189 := up4x2 c259 g70 b10 g13
    have b12 : ¬ v72 := un3x1 c367 b7 b0
    have b13 : ¬ v131 := un3x2 c424 g95 b8
    have b14 : v9 := up4x1 c635 g48 g85 b9
    have b15 : ¬ v222 := un4x1 c0 g104 b13 g33
    have b16 : v185 := up4x3 c119 g75 g81 b12
    have b17 : v252 := up4x2 c262 g97 b15 g13
    have b18 : v186 := up3x1 c408 b16 b11
    have b19 : ¬ v255 := un3x1 c453 b18 g28
    have b20 : ¬ v230 := un3x1 c176 b3 b17
    have b21 : v82 := up4x2 c277 g75 g81 b20
    have b22 : ¬ v27 := un3x0 c74 b21 g94
    have b23 : v253 := up4x3 c152 g10 g87 b20
    have b24 : ¬ v260 := un3x2 c471 b16 b23
    have b25 : ¬ v89 := un4x1 c37 b14 g69 b22
    have b26 : ¬ v248 := un3x1 c218 g49 b24
    have b27 : v148 := up4x3 c305 g46 g100 b25
    have b28 : ¬ v231 := un4x1 c12 b27 b13 g32
    have b29 : v220 := up4x2 c125 g82 g84 b26
    exact c253 b29 g87 b28 b19
  have c939 : v86 → False := fun a0 => by
    have b0 : ¬ v127 := un3x1 c273 a0 g17
    have b1 : ¬ v172 := un2x0 c938 b0
    have b2 : ¬ v142 := un4x0 c927 a0 g100 g78
    have b3 : ¬ v128 := un3x2 c332 g78 a0
    have b4 : ¬ v131 := un3x2 c424 g95 a0
    have b5 : v178 := up4x3 c615 g51 g0 b3
    have b6 : v9 := up4x1 c635 g48 g85 b2
    have b7 : ¬ v222 := un4x1 c0 g104 b4 g33
    have b8 : v24 := up4x3 c39 b6 a0 g69
    have b9 : v184 := up3x1 c134 b5 g94
    have b10 : v252 := up4x2 c262 g97 b7 g13
    have b11 : v177 := up4x3 c298 g51 g100 b3
    have b12 : ¬ v72 := un3x1 c367 b8 b9
    have b13 : ¬ v97 := un3x1 c380 g73 b11
    have b14 : ¬ v101 := un3x1 c109 b13 g89
    have b15 : v185 := up4x3 c119 g75 g81 b12
    have b16 : ¬ v230 := un3x1 c176 b11 b10
    have b17 : v189 := up4x2 c259 g70 b14 g13
    have b18 : v82 := up4x2 c277 g75 g81 b16
    have b19 : v186 := up3x1 c408 b15 b17
    have b20 : ¬ v255 := un3x1 c453 b19 g28
    have b21 : ¬ v27 := un3x0 c74 b18 g94
    have b22 : v253 := up4x3 c152 g10 g87 b16
    have b23 : ¬ v260 := un3x2 c471 b15 b22
    have b24 : ¬ v89 := un4x1 c37 b6 g69 b21
    have b25 : ¬ v248 := un3x1 c218 g49 b23
    have b26 : v148 := up4x3 c305 g46 g100 b24
    have b27 : ¬ v231 := un4x1 c12 b26 b4 g32
    have b28 : v220 := up4x2 c125 g82 g84 b25
    exact c253 b28 g87 b27 b20
  have g109 : ¬ v86 := un1x0 c939
  have g110 : v130 := up4x3 c247 g46 g100 g109
  have c940 : (¬ v127) → False := fun a0 => by
    have b0 : ¬ v172 := un2x0 c938 a0
    have b1 : ¬ v103 := un4x0 c429 g109 a0 b0
    exact b1 g46
  have g111 : v127 := up1x0 c940
  have g112 : ¬ v35 := un3x0 c100 g111 g17
  have g113 : ¬ v221 := un3x2 c297 g111 g106
  have g114 : ¬ v61 := un3x0 c582 g111 g17
  have g115 : ¬ v172 := un3x1 c658 g111 g24
  have g116 : v128 := fromNegation (fun z => c929 z g114 g94 g100 g115)
  have g117 : v10 := up4x1 c255 g48 g76 g115
  have g118 : v30 := up4x1 c401 g53 g76 g115
  have g119 : ¬ v179 := un3x1 c634 g116 g50
  have g120 : ¬ v177 := un3x1 c697 g116 g94
  have g121 : v97 := up4x2 c257 g46 g100 g120
  have g122 : v27 := up4x3 c384 g117 g121 g69
  have g123 : ¬ v178 := un3x2 c524 g73 g121
  have g124 : v23 := fromNegation (fun z => c932 z g121 g94 g78 g100 g115 g95 g114)
  have g125 : ¬ v222 := un4x1 c24 g106 g123 g42
  have g126 : ¬ v234 := un3x2 c61 g122 g92
  have g127 : ¬ v82 := un3x1 c74 g122 g94
  have g128 : v70 := up3x1 c116 g73 g121
  have g129 : ¬ v211 := un4x0 c231 g10 g8 g126
  have g130 : v252 := up4x2 c262 g97 g125 g13
  have g131 : v230 := up4x3 c277 g75 g81 g127
  have g132 : ¬ v227 := un4x0 c337 g28 g8 g126
  have g133 : v81 := up4x2 c377 g75 g81 g125
  have g134 : ¬ v63 := un3x1 c391 g124 g59
  have g135 : v146 := up4x2 c410 g70 g85 g132
  have g136 : v175 := up4x2 c563 g70 g76 g132
  have g137 : ¬ v148 := un3x0 c565 g131 g130
  have g138 : ¬ v259 := un3x2 c702 g131 g130
  have g139 : v89 := up4x2 c305 g46 g100 g137
  have g140 : v149 := up4x2 c325 g111 g136 g35
  have g141 : v64 := up3x1 c691 g78 g139
  exact c89 g78 g139 g140

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1
