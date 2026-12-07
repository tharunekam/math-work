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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 10000000 in
theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro h hp f0 f1 f2 f3 _unused0 f4 f5 _unused1 f6 f7 f8 f9
  apply Classical.byContradiction
  intro hn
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
  let v257 := h 11 12 14 = true
  let v258 := h 11 13 14 = true
  let v259 := h 12 13 14 = true
  let v260 := h 12 13 15 = true
  let v261 := h 12 14 15 = true
  let v262 := h 13 14 15 = true
  have c0 : v191 → False := fun a => Bool.noConfusion (f0.symm.trans a)
  have c1 : v212 → False := fun a => Bool.noConfusion (f1.symm.trans a)
  have c2 : (¬ v228) → False := fun a => a f3
  have c3 : v259 → False := f4
  have c4 : (¬ v199) → False := fun a => a f5
  have c5 : v22 → False := f6
  have c6 : v214 → False := f7
  have c7 : (¬ v165) → False := fun a => a f8.1
  have c8 : (¬ v258) → False := fun a => a f8.2
  have c9 : (¬ v219) → False := fun a => a f9
  have c10 : (¬ v1) → v6 → (¬ v22) → False := packet0A (hp 0 1 2 3 (by decide) (by decide) (by decide))
  have c11 : (¬ v0) → v1 → (¬ v22) → False := packet2A (hp 0 1 2 3 (by decide) (by decide) (by decide))
  have c12 : (¬ v1) → v2 → (¬ v29) → False := packet2A (hp 0 1 3 4 (by decide) (by decide) (by decide))
  have c13 : (¬ v1) → v3 → (¬ v10) → False := packet3A (hp 0 1 3 5 (by decide) (by decide) (by decide))
  have c14 : (¬ v1) → v4 → (¬ v31) → False := packet2A (hp 0 1 3 6 (by decide) (by decide) (by decide))
  have c15 : (¬ v4) → v5 → (¬ v46) → False := packet2A (hp 0 1 6 12 (by decide) (by decide) (by decide))
  have c16 : (¬ v6) → v8 → (¬ v54) → False := packet2A (hp 0 2 3 6 (by decide) (by decide) (by decide))
  have c17 : (¬ v11) → v12 → (¬ v106) → False := packet2A (hp 0 3 6 12 (by decide) (by decide) (by decide))
  have c18 : (¬ v13) → v14 → (¬ v135) → False := packet2A (hp 0 4 6 9 (by decide) (by decide) (by decide))
  have c19 : (¬ v14) → v15 → (¬ v154) → False := packet2A (hp 0 4 9 12 (by decide) (by decide) (by decide))
  have c20 : (¬ v17) → v19 → (¬ v200) → False := packet2A (hp 0 6 9 12 (by decide) (by decide) (by decide))
  have c21 : (¬ v22) → v29 → (¬ v52) → False := packet1A (hp 1 2 3 4 (by decide) (by decide) (by decide))
  have c22 : (¬ v22) → v23 → (¬ v29) → False := packet3A (hp 1 2 3 4 (by decide) (by decide) (by decide))
  have c23 : (¬ v22) → v31 → (¬ v54) → False := packet1A (hp 1 2 3 6 (by decide) (by decide) (by decide))
  have c24 : (¬ v29) → v32 → (¬ v88) → False := packet2A (hp 1 3 4 7 (by decide) (by decide) (by decide))
  have c25 : (¬ v31) → v43 → (¬ v103) → False := packet1A (hp 1 3 6 9 (by decide) (by decide) (by decide))
  have c26 : (¬ v31) → v33 → (¬ v43) → False := packet3A (hp 1 3 6 9 (by decide) (by decide) (by decide))
  have c27 : (¬ v33) → v34 → (¬ v49) → False := packet3A (hp 1 3 9 12 (by decide) (by decide) (by decide))
  have c28 : (¬ v36) → v38 → (¬ v43) → False := packet3A (hp 1 4 6 9 (by decide) (by decide) (by decide))
  have c29 : (¬ v43) → v49 → (¬ v200) → False := packet1A (hp 1 6 9 12 (by decide) (by decide) (by decide))
  have c30 : (¬ v43) → v46 → (¬ v200) → False := packet2A (hp 1 6 9 12 (by decide) (by decide) (by decide))
  have c31 : (¬ v44) → v46 → (¬ v204) → False := packet2A (hp 1 6 10 12 (by decide) (by decide) (by decide))
  have c32 : (¬ v47) → v49 → (¬ v238) → False := packet2A (hp 1 9 10 12 (by decide) (by decide) (by decide))
  have c33 : (¬ v48) → v49 → (¬ v241) → False := packet2A (hp 1 9 11 12 (by decide) (by decide) (by decide))
  have c34 : (¬ v52) → v54 → (¬ v62) → False := packet3A (hp 2 3 4 6 (by decide) (by decide) (by decide))
  have c35 : v52 → (¬ v64) → v89 → False := packet1B (hp 2 3 4 8 (by decide) (by decide) (by decide))
  have c36 : v59 → (¬ v66) → v92 → False := packet0B (hp 2 3 4 11 (by decide) (by decide) (by decide))
  have c37 : (¬ v53) → v54 → (¬ v95) → False := packet2A (hp 2 3 5 6 (by decide) (by decide) (by decide))
  have c38 : v53 → (¬ v70) → v97 → False := packet1B (hp 2 3 5 8 (by decide) (by decide) (by decide))
  have c39 : v59 → (¬ v73) → v100 → False := packet0B (hp 2 3 5 11 (by decide) (by decide) (by decide))
  have c40 : v54 → (¬ v74) → v102 → False := packet1B (hp 2 3 6 7 (by decide) (by decide) (by decide))
  have c41 : v54 → (¬ v55) → v74 → False := packet3B (hp 2 3 6 7 (by decide) (by decide) (by decide))
  have c42 : (¬ v54) → v78 → (¬ v106) → False := packet1A (hp 2 3 6 12 (by decide) (by decide) (by decide))
  have c43 : v56 → (¬ v79) → v109 → False := packet0B (hp 2 3 7 8 (by decide) (by decide) (by decide))
  have c44 : v55 → (¬ v56) → v79 → False := packet3B (hp 2 3 7 8 (by decide) (by decide) (by decide))
  have c45 : v59 → (¬ v83) → v114 → False := packet0B (hp 2 3 8 11 (by decide) (by decide) (by decide))
  have c46 : v61 → (¬ v70) → v128 → False := packet1B (hp 2 4 5 8 (by decide) (by decide) (by decide))
  have c47 : v62 → (¬ v63) → v134 → False := packet2B (hp 2 4 6 7 (by decide) (by decide) (by decide))
  have c48 : v69 → (¬ v79) → v171 → False := packet1B (hp 2 5 7 8 (by decide) (by decide) (by decide))
  have c49 : (¬ v75) → v85 → (¬ v200) → False := packet1A (hp 2 6 9 12 (by decide) (by decide) (by decide))
  have c50 : (¬ v90) → v103 → (¬ v135) → False := packet0A (hp 3 4 6 9 (by decide) (by decide) (by decide))
  have c51 : (¬ v87) → v103 → (¬ v135) → False := packet1A (hp 3 4 6 9 (by decide) (by decide) (by decide))
  have c52 : (¬ v87) → v106 → (¬ v138) → False := packet1A (hp 3 4 6 12 (by decide) (by decide) (by decide))
  have c53 : (¬ v88) → v110 → (¬ v142) → False := packet1A (hp 3 4 7 9 (by decide) (by decide) (by decide))
  have c54 : (¬ v90) → v93 → (¬ v118) → False := packet3A (hp 3 4 9 12 (by decide) (by decide) (by decide))
  have c55 : v96 → (¬ v97) → v171 → False := packet2B (hp 3 5 7 8 (by decide) (by decide) (by decide))
  have c56 : (¬ v96) → v110 → (¬ v172) → False := packet1A (hp 3 5 7 9 (by decide) (by decide) (by decide))
  have c57 : (¬ v97) → v101 → (¬ v115) → False := packet3A (hp 3 5 8 12 (by decide) (by decide) (by decide))
  have c58 : (¬ v103) → v118 → (¬ v200) → False := packet1A (hp 3 6 9 12 (by decide) (by decide) (by decide))
  have c59 : (¬ v103) → v106 → (¬ v200) → False := packet2A (hp 3 6 9 12 (by decide) (by decide) (by decide))
  have c60 : (¬ v103) → v120 → (¬ v202) → False := packet1A (hp 3 6 9 15 (by decide) (by decide) (by decide))
  have c61 : (¬ v104) → v123 → (¬ v206) → False := packet1A (hp 3 6 10 15 (by decide) (by decide) (by decide))
  have c62 : (¬ v105) → v106 → (¬ v207) → False := packet2A (hp 3 6 11 12 (by decide) (by decide) (by decide))
  have c63 : (¬ v118) → v121 → (¬ v238) → False := packet0A (hp 3 9 10 12 (by decide) (by decide) (by decide))
  have c64 : (¬ v116) → v118 → (¬ v238) → False := packet2A (hp 3 9 10 12 (by decide) (by decide) (by decide))
  have c65 : (¬ v116) → v118 → (¬ v121) → False := packet3A (hp 3 9 10 12 (by decide) (by decide) (by decide))
  have c66 : (¬ v117) → v118 → (¬ v241) → False := packet2A (hp 3 9 11 12 (by decide) (by decide) (by decide))
  have c67 : (¬ v117) → v119 → (¬ v242) → False := packet2A (hp 3 9 11 13 (by decide) (by decide) (by decide))
  have c68 : v128 → (¬ v141) → v171 → False := packet0B (hp 4 5 7 8 (by decide) (by decide) (by decide))
  have c69 : v127 → (¬ v141) → v171 → False := packet1B (hp 4 5 7 8 (by decide) (by decide) (by decide))
  have c70 : v127 → (¬ v128) → v171 → False := packet2B (hp 4 5 7 8 (by decide) (by decide) (by decide))
  have c71 : (¬ v135) → v154 → (¬ v200) → False := packet1A (hp 4 6 9 12 (by decide) (by decide) (by decide))
  have c72 : (¬ v135) → v138 → (¬ v200) → False := packet2A (hp 4 6 9 12 (by decide) (by decide) (by decide))
  have c73 : (¬ v135) → v156 → (¬ v202) → False := packet1A (hp 4 6 9 15 (by decide) (by decide) (by decide))
  have c74 : (¬ v136) → v160 → (¬ v206) → False := packet1A (hp 4 6 10 15 (by decide) (by decide) (by decide))
  have c75 : (¬ v138) → v164 → (¬ v210) → False := packet1A (hp 4 6 12 15 (by decide) (by decide) (by decide))
  have c76 : v143 → (¬ v148) → v213 → False := packet0B (hp 4 7 8 10 (by decide) (by decide) (by decide))
  have c77 : (¬ v154) → v158 → (¬ v238) → False := packet0A (hp 4 9 10 12 (by decide) (by decide) (by decide))
  have c78 : (¬ v152) → v154 → (¬ v238) → False := packet2A (hp 4 9 10 12 (by decide) (by decide) (by decide))
  have c79 : (¬ v153) → v154 → (¬ v241) → False := packet2A (hp 4 9 11 12 (by decide) (by decide) (by decide))
  have c80 : v161 → (¬ v162) → v256 → False := packet2B (hp 4 11 12 13 (by decide) (by decide) (by decide))
  have c81 : v165 → (¬ v166) → v198 → False := packet2B (hp 5 6 9 10 (by decide) (by decide) (by decide))
  have c82 : v165 → (¬ v182) → v199 → False := packet1B (hp 5 6 9 11 (by decide) (by decide) (by decide))
  have c83 : v165 → (¬ v167) → v199 → False := packet2B (hp 5 6 9 11 (by decide) (by decide) (by decide))
  have c84 : v173 → (¬ v177) → v213 → False := packet0B (hp 5 7 8 10 (by decide) (by decide) (by decide))
  have c85 : v174 → (¬ v189) → v226 → False := packet1B (hp 5 7 12 13 (by decide) (by decide) (by decide))
  have c86 : v178 → (¬ v184) → v229 → False := packet0B (hp 5 8 10 11 (by decide) (by decide) (by decide))
  have c87 : v177 → (¬ v178) → v229 → False := packet2B (hp 5 8 10 11 (by decide) (by decide) (by decide))
  have c88 : v185 → (¬ v186) → v189 → False := packet3B (hp 5 10 12 13 (by decide) (by decide) (by decide))
  have c89 : v187 → (¬ v188) → v256 → False := packet2B (hp 5 11 12 13 (by decide) (by decide) (by decide))
  have c90 : (¬ v191) → v192 → (¬ v213) → False := packet2A (hp 6 7 8 10 (by decide) (by decide) (by decide))
  have c91 : (¬ v191) → v196 → (¬ v214) → False := packet1A (hp 6 7 8 11 (by decide) (by decide) (by decide))
  have c92 : (¬ v191) → v193 → (¬ v214) → False := packet2A (hp 6 7 8 11 (by decide) (by decide) (by decide))
  have c93 : (¬ v193) → v194 → (¬ v207) → False := packet3A (hp 6 7 11 12 (by decide) (by decide) (by decide))
  have c94 : (¬ v193) → v195 → (¬ v208) → False := packet3A (hp 6 7 11 13 (by decide) (by decide) (by decide))
  have c95 : (¬ v196) → v197 → (¬ v207) → False := packet3A (hp 6 8 11 12 (by decide) (by decide) (by decide))
  have c96 : (¬ v198) → v199 → (¬ v237) → False := packet2A (hp 6 9 10 11 (by decide) (by decide) (by decide))
  have c97 : (¬ v198) → v200 → (¬ v204) → False := packet3A (hp 6 9 10 12 (by decide) (by decide) (by decide))
  have c98 : (¬ v198) → v206 → (¬ v240) → False := packet1A (hp 6 9 10 15 (by decide) (by decide) (by decide))
  have c99 : (¬ v203) → v205 → (¬ v208) → False := packet3A (hp 6 10 11 13 (by decide) (by decide) (by decide))
  have c100 : (¬ v214) → v215 → (¬ v224) → False := packet3A (hp 7 8 11 12 (by decide) (by decide) (by decide))
  have c101 : v218 → (¬ v221) → v237 → False := packet0B (hp 7 9 10 11 (by decide) (by decide) (by decide))
  have c102 : (¬ v217) → v219 → (¬ v238) → False := packet2A (hp 7 9 10 12 (by decide) (by decide) (by decide))
  have c103 : (¬ v218) → v219 → (¬ v241) → False := packet2A (hp 7 9 11 12 (by decide) (by decide) (by decide))
  have c104 : v224 → (¬ v225) → v256 → False := packet2B (hp 7 11 12 13 (by decide) (by decide) (by decide))
  have c105 : v232 → (¬ v233) → v256 → False := packet2B (hp 8 11 12 13 (by decide) (by decide) (by decide))
  have c106 : v233 → (¬ v236) → v258 → False := packet1B (hp 8 11 13 14 (by decide) (by decide) (by decide))
  have c107 : (¬ v244) → v247 → (¬ v259) → False := packet1A (hp 9 12 13 14 (by decide) (by decide) (by decide))
  have c108 : (¬ v244) → v245 → (¬ v259) → False := packet2A (hp 9 12 13 14 (by decide) (by decide) (by decide))
  have c109 : (¬ v245) → v248 → (¬ v261) → False := packet1A (hp 9 12 14 15 (by decide) (by decide) (by decide))
  have c110 : v249 → (¬ v250) → v256 → False := packet2B (hp 10 11 12 13 (by decide) (by decide) (by decide))
  have c111 : (¬ v257) → v258 → (¬ v259) → False := packet0A (hp 11 12 13 14 (by decide) (by decide) (by decide))
  have c112 : (¬ v256) → v258 → (¬ v259) → False := packet1A (hp 11 12 13 14 (by decide) (by decide) (by decide))
  have c113 : v0 → v23 → v61 → False := fun a b c => hn (.inl ⟨0, 1, 2, 4, 5, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c114 : v0 → v23 → v64 → False := fun a b c => hn (.inl ⟨0, 1, 2, 4, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c115 : v0 → v23 → v66 → False := fun a b c => hn (.inl ⟨0, 1, 2, 4, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c116 : v0 → v24 → v70 → False := fun a b c => hn (.inl ⟨0, 1, 2, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c117 : v0 → v24 → v73 → False := fun a b c => hn (.inl ⟨0, 1, 2, 5, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c118 : v0 → v25 → v74 → False := fun a b c => hn (.inl ⟨0, 1, 2, 6, 7, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c119 : v0 → v26 → v79 → False := fun a b c => hn (.inl ⟨0, 1, 2, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c120 : v0 → v27 → v83 → False := fun a b c => hn (.inl ⟨0, 1, 2, 8, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c121 : v1 → v29 → v86 → False := fun a b c => hn (.inl ⟨0, 1, 3, 4, 5, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c122 : v1 → v29 → v89 → False := fun a b c => hn (.inl ⟨0, 1, 3, 4, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c123 : v1 → v29 → v92 → False := fun a b c => hn (.inl ⟨0, 1, 3, 4, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c124 : v1 → v30 → v97 → False := fun a b c => hn (.inl ⟨0, 1, 3, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c125 : v1 → v30 → v100 → False := fun a b c => hn (.inl ⟨0, 1, 3, 5, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c126 : v1 → v31 → v102 → False := fun a b c => hn (.inl ⟨0, 1, 3, 6, 7, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c127 : v1 → v32 → v109 → False := fun a b c => hn (.inl ⟨0, 1, 3, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c128 : v2 → v35 → v128 → False := fun a b c => hn (.inl ⟨0, 1, 4, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c129 : v2 → v36 → v134 → False := fun a b c => hn (.inl ⟨0, 1, 4, 6, 7, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c130 : v2 → v37 → v141 → False := fun a b c => hn (.inl ⟨0, 1, 4, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c131 : v4 → v43 → v199 → False := fun a b c => hn (.inl ⟨0, 1, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c132 : v6 → v52 → v89 → False := fun a b c => hn (.inl ⟨0, 2, 3, 4, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c133 : v6 → v53 → v97 → False := fun a b c => hn (.inl ⟨0, 2, 3, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c134 : v6 → v54 → v102 → False := fun a b c => hn (.inl ⟨0, 2, 3, 6, 7, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c135 : v6 → v55 → v109 → False := fun a b c => hn (.inl ⟨0, 2, 3, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c136 : v7 → v61 → v128 → False := fun a b c => hn (.inl ⟨0, 2, 4, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c137 : v7 → v63 → v141 → False := fun a b c => hn (.inl ⟨0, 2, 4, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c138 : v10 → v96 → v171 → False := fun a b c => hn (.inl ⟨0, 3, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c139 : v23 → v61 → v128 → False := fun a b c => hn (.inl ⟨1, 2, 4, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c140 : v23 → v62 → v134 → False := fun a b c => hn (.inl ⟨1, 2, 4, 6, 7, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c141 : v23 → v63 → v141 → False := fun a b c => hn (.inl ⟨1, 2, 4, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c142 : v24 → v69 → v171 → False := fun a b c => hn (.inl ⟨1, 2, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c143 : v24 → v70 → v177 → False := fun a b c => hn (.inl ⟨1, 2, 5, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c144 : v24 → v70 → v178 → False := fun a b c => hn (.inl ⟨1, 2, 5, 8, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c145 : v24 → v72 → v184 → False := fun a b c => hn (.inl ⟨1, 2, 5, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c146 : v25 → v75 → v199 → False := fun a b c => hn (.inl ⟨1, 2, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c147 : v26 → v79 → v213 → False := fun a b c => hn (.inl ⟨1, 2, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c148 : v26 → v81 → v221 → False := fun a b c => hn (.inl ⟨1, 2, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c149 : v27 → v82 → v229 → False := fun a b c => hn (.inl ⟨1, 2, 8, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c150 : v27 → v83 → v234 → False := fun a b c => hn (.inl ⟨1, 2, 8, 11, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c151 : v29 → v86 → v131 → False := fun a b c => hn (.inl ⟨1, 3, 4, 5, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c152 : v30 → v96 → v171 → False := fun a b c => hn (.inl ⟨1, 3, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c153 : v35 → v127 → v171 → False := fun a b c => hn (.inl ⟨1, 4, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c154 : v52 → v86 → v128 → False := fun a b c => hn (.inl ⟨2, 3, 4, 5, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c155 : v52 → v87 → v134 → False := fun a b c => hn (.inl ⟨2, 3, 4, 6, 7, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c156 : v52 → v88 → v141 → False := fun a b c => hn (.inl ⟨2, 3, 4, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c157 : v52 → v89 → v148 → False := fun a b c => hn (.inl ⟨2, 3, 4, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c158 : v52 → v89 → v149 → False := fun a b c => hn (.inl ⟨2, 3, 4, 8, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c159 : v52 → v91 → v157 → False := fun a b c => hn (.inl ⟨2, 3, 4, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c160 : v53 → v96 → v171 → False := fun a b c => hn (.inl ⟨2, 3, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c161 : v53 → v97 → v177 → False := fun a b c => hn (.inl ⟨2, 3, 5, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c162 : v53 → v97 → v178 → False := fun a b c => hn (.inl ⟨2, 3, 5, 8, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c163 : v53 → v98 → v182 → False := fun a b c => hn (.inl ⟨2, 3, 5, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c164 : v53 → v99 → v184 → False := fun a b c => hn (.inl ⟨2, 3, 5, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c165 : v54 → v103 → v199 → False := fun a b c => hn (.inl ⟨2, 3, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c166 : v54 → v106 → v209 → False := fun a b c => hn (.inl ⟨2, 3, 6, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c167 : v55 → v109 → v213 → False := fun a b c => hn (.inl ⟨2, 3, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c168 : v55 → v110 → v218 → False := fun a b c => hn (.inl ⟨2, 3, 7, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c169 : v55 → v111 → v221 → False := fun a b c => hn (.inl ⟨2, 3, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c170 : v56 → v113 → v229 → False := fun a b c => hn (.inl ⟨2, 3, 8, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c171 : v56 → v115 → v235 → False := fun a b c => hn (.inl ⟨2, 3, 8, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c172 : v57 → v116 → v237 → False := fun a b c => hn (.inl ⟨2, 3, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c173 : v61 → v127 → v171 → False := fun a b c => hn (.inl ⟨2, 4, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c174 : v61 → v128 → v177 → False := fun a b c => hn (.inl ⟨2, 4, 5, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c175 : v61 → v128 → v178 → False := fun a b c => hn (.inl ⟨2, 4, 5, 8, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c176 : v61 → v130 → v184 → False := fun a b c => hn (.inl ⟨2, 4, 5, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c177 : v61 → v132 → v189 → False := fun a b c => hn (.inl ⟨2, 4, 5, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c178 : v61 → v133 → v190 → False := fun a b c => hn (.inl ⟨2, 4, 5, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c179 : v62 → v135 → v199 → False := fun a b c => hn (.inl ⟨2, 4, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c180 : v63 → v141 → v213 → False := fun a b c => hn (.inl ⟨2, 4, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c181 : v63 → v143 → v221 → False := fun a b c => hn (.inl ⟨2, 4, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c182 : v63 → v145 → v226 → False := fun a b c => hn (.inl ⟨2, 4, 7, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c183 : v63 → v146 → v227 → False := fun a b c => hn (.inl ⟨2, 4, 7, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c184 : v64 → v148 → v229 → False := fun a b c => hn (.inl ⟨2, 4, 8, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c185 : v64 → v150 → v235 → False := fun a b c => hn (.inl ⟨2, 4, 8, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c186 : v64 → v151 → v236 → False := fun a b c => hn (.inl ⟨2, 4, 8, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c187 : v68 → v165 → v199 → False := fun a b c => hn (.inl ⟨2, 5, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c188 : v69 → v171 → v213 → False := fun a b c => hn (.inl ⟨2, 5, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c189 : v69 → v173 → v221 → False := fun a b c => hn (.inl ⟨2, 5, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c190 : v69 → v174 → v226 → False := fun a b c => hn (.inl ⟨2, 5, 7, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c191 : v69 → v175 → v227 → False := fun a b c => hn (.inl ⟨2, 5, 7, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c192 : v70 → v177 → v229 → False := fun a b c => hn (.inl ⟨2, 5, 8, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c193 : v70 → v178 → v234 → False := fun a b c => hn (.inl ⟨2, 5, 8, 11, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c194 : v70 → v179 → v235 → False := fun a b c => hn (.inl ⟨2, 5, 8, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c195 : v70 → v180 → v236 → False := fun a b c => hn (.inl ⟨2, 5, 8, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c196 : v80 → v219 → v244 → False := fun a b c => hn (.inl ⟨2, 7, 9, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c197 : v81 → v222 → v252 → False := fun a b c => hn (.inl ⟨2, 7, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c198 : v81 → v223 → v255 → False := fun a b c => hn (.inl ⟨2, 7, 10, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c199 : v82 → v230 → v252 → False := fun a b c => hn (.inl ⟨2, 8, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c200 : v86 → v127 → v171 → False := fun a b c => hn (.inl ⟨3, 4, 5, 7, 8, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c201 : v86 → v129 → v182 → False := fun a b c => hn (.inl ⟨3, 4, 5, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c202 : v87 → v135 → v199 → False := fun a b c => hn (.inl ⟨3, 4, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c203 : v87 → v138 → v209 → False := fun a b c => hn (.inl ⟨3, 4, 6, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c204 : v88 → v141 → v213 → False := fun a b c => hn (.inl ⟨3, 4, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c205 : v88 → v142 → v219 → False := fun a b c => hn (.inl ⟨3, 4, 7, 9, 12, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c206 : v88 → v143 → v221 → False := fun a b c => hn (.inl ⟨3, 4, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c207 : v90 → v152 → v237 → False := fun a b c => hn (.inl ⟨3, 4, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c208 : v95 → v165 → v199 → False := fun a b c => hn (.inl ⟨3, 5, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c209 : v96 → v171 → v213 → False := fun a b c => hn (.inl ⟨3, 5, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c210 : v96 → v172 → v219 → False := fun a b c => hn (.inl ⟨3, 5, 7, 9, 12, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c211 : v96 → v173 → v221 → False := fun a b c => hn (.inl ⟨3, 5, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c212 : v96 → v174 → v226 → False := fun a b c => hn (.inl ⟨3, 5, 7, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c213 : v96 → v175 → v227 → False := fun a b c => hn (.inl ⟨3, 5, 7, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c214 : v97 → v177 → v229 → False := fun a b c => hn (.inl ⟨3, 5, 8, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c215 : v98 → v181 → v237 → False := fun a b c => hn (.inl ⟨3, 5, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c216 : v99 → v185 → v252 → False := fun a b c => hn (.inl ⟨3, 5, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c217 : v110 → v219 → v244 → False := fun a b c => hn (.inl ⟨3, 7, 9, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c218 : v111 → v222 → v252 → False := fun a b c => hn (.inl ⟨3, 7, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c219 : v111 → v223 → v255 → False := fun a b c => hn (.inl ⟨3, 7, 10, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c220 : v114 → v232 → v256 → False := fun a b c => hn (.inl ⟨3, 8, 11, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c221 : v126 → v165 → v199 → False := fun a b c => hn (.inl ⟨4, 5, 6, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c222 : v127 → v171 → v213 → False := fun a b c => hn (.inl ⟨4, 5, 7, 8, 10, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c223 : v127 → v172 → v218 → False := fun a b c => hn (.inl ⟨4, 5, 7, 9, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c224 : v127 → v173 → v221 → False := fun a b c => hn (.inl ⟨4, 5, 7, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c225 : v127 → v174 → v226 → False := fun a b c => hn (.inl ⟨4, 5, 7, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c226 : v127 → v175 → v227 → False := fun a b c => hn (.inl ⟨4, 5, 7, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c227 : v128 → v177 → v229 → False := fun a b c => hn (.inl ⟨4, 5, 8, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c228 : v128 → v179 → v235 → False := fun a b c => hn (.inl ⟨4, 5, 8, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c229 : v128 → v180 → v236 → False := fun a b c => hn (.inl ⟨4, 5, 8, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c230 : v129 → v181 → v237 → False := fun a b c => hn (.inl ⟨4, 5, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c231 : v142 → v217 → v237 → False := fun a b c => hn (.inl ⟨4, 7, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c232 : v142 → v219 → v244 → False := fun a b c => hn (.inl ⟨4, 7, 9, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c233 : v143 → v222 → v252 → False := fun a b c => hn (.inl ⟨4, 7, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c234 : v143 → v223 → v255 → False := fun a b c => hn (.inl ⟨4, 7, 10, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c235 : v144 → v225 → v258 → False := fun a b c => hn (.inl ⟨4, 7, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c236 : v147 → v228 → v237 → False := fun a b c => hn (.inl ⟨4, 8, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c237 : v148 → v229 → v251 → False := fun a b c => hn (.inl ⟨4, 8, 10, 11, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c238 : v148 → v230 → v252 → False := fun a b c => hn (.inl ⟨4, 8, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c239 : v149 → v232 → v256 → False := fun a b c => hn (.inl ⟨4, 8, 11, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c240 : v149 → v233 → v258 → False := fun a b c => hn (.inl ⟨4, 8, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c241 : v162 → v258 → v262 → False := fun a b c => hn (.inl ⟨4, 11, 13, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c242 : v165 → v198 → v237 → False := fun a b c => hn (.inl ⟨5, 6, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c243 : v165 → v198 → v238 → False := fun a b c => hn (.inl ⟨5, 6, 9, 10, 12, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c244 : v165 → v198 → v239 → False := fun a b c => hn (.inl ⟨5, 6, 9, 10, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c245 : v165 → v199 → v241 → False := fun a b c => hn (.inl ⟨5, 6, 9, 11, 12, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c246 : v165 → v199 → v243 → False := fun a b c => hn (.inl ⟨5, 6, 9, 11, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c247 : v165 → v200 → v244 → False := fun a b c => hn (.inl ⟨5, 6, 9, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c248 : v165 → v201 → v247 → False := fun a b c => hn (.inl ⟨5, 6, 9, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c249 : v166 → v205 → v255 → False := fun a b c => hn (.inl ⟨5, 6, 10, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c250 : v167 → v207 → v256 → False := fun a b c => hn (.inl ⟨5, 6, 11, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c251 : v167 → v208 → v258 → False := fun a b c => hn (.inl ⟨5, 6, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c252 : v171 → v215 → v235 → False := fun a b c => hn (.inl ⟨5, 7, 8, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c253 : v171 → v216 → v236 → False := fun a b c => hn (.inl ⟨5, 7, 8, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c254 : v172 → v217 → v237 → False := fun a b c => hn (.inl ⟨5, 7, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c255 : v172 → v219 → v244 → False := fun a b c => hn (.inl ⟨5, 7, 9, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c256 : v173 → v222 → v252 → False := fun a b c => hn (.inl ⟨5, 7, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c257 : v173 → v223 → v255 → False := fun a b c => hn (.inl ⟨5, 7, 10, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c258 : v176 → v228 → v237 → False := fun a b c => hn (.inl ⟨5, 8, 9, 10, 11, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c259 : v177 → v229 → v251 → False := fun a b c => hn (.inl ⟨5, 8, 10, 11, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c260 : v177 → v230 → v252 → False := fun a b c => hn (.inl ⟨5, 8, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c261 : v178 → v232 → v256 → False := fun a b c => hn (.inl ⟨5, 8, 11, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c262 : v178 → v233 → v258 → False := fun a b c => hn (.inl ⟨5, 8, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c263 : v185 → v253 → v261 → False := fun a b c => hn (.inl ⟨5, 10, 12, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c264 : v186 → v255 → v262 → False := fun a b c => hn (.inl ⟨5, 10, 13, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c265 : v188 → v258 → v262 → False := fun a b c => hn (.inl ⟨5, 11, 13, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c266 : v199 → v242 → v258 → False := fun a b c => hn (.inl ⟨6, 9, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c267 : v221 → v249 → v257 → False := fun a b c => hn (.inl ⟨7, 10, 11, 12, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c268 : v221 → v250 → v258 → False := fun a b c => hn (.inl ⟨7, 10, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c269 : v225 → v258 → v262 → False := fun a b c => hn (.inl ⟨7, 11, 13, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c270 : v228 → v238 → v252 → False := fun a b c => hn (.inl ⟨8, 9, 10, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c271 : v228 → v239 → v255 → False := fun a b c => hn (.inl ⟨8, 9, 10, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c272 : v229 → v249 → v256 → False := fun a b c => hn (.inl ⟨8, 10, 11, 12, 13, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c273 : v229 → v250 → v258 → False := fun a b c => hn (.inl ⟨8, 10, 11, 13, 14, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c274 : v230 → v252 → v260 → False := fun a b c => hn (.inl ⟨8, 10, 12, 13, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c275 : v233 → v258 → v262 → False := fun a b c => hn (.inl ⟨8, 11, 13, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c276 : v250 → v258 → v262 → False := fun a b c => hn (.inl ⟨10, 11, 13, 14, 15, by decide, by decide, by decide, by decide, a, b, c⟩)
  have c277 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v87) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 6, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c278 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v90) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c279 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v91) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 10, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c280 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c281 : (¬ v0) → (¬ v22) → (¬ v52) → (¬ v94) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 4, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c282 : (¬ v0) → (¬ v22) → (¬ v53) → (¬ v95) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 5, 6, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c283 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v103) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c284 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v104) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 10, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c285 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c286 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v107) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c287 : (¬ v0) → (¬ v22) → (¬ v54) → (¬ v108) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 6, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c288 : (¬ v0) → (¬ v22) → (¬ v55) → (¬ v110) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 7, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c289 : (¬ v0) → (¬ v22) → (¬ v57) → (¬ v118) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c290 : (¬ v0) → (¬ v22) → (¬ v57) → (¬ v120) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c291 : (¬ v0) → (¬ v22) → (¬ v58) → (¬ v121) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c292 : (¬ v0) → (¬ v22) → (¬ v58) → (¬ v123) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c293 : (¬ v0) → (¬ v22) → (¬ v60) → (¬ v125) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 3, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c294 : (¬ v0) → (¬ v23) → (¬ v61) → (¬ v126) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 4, 5, 6, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c295 : (¬ v0) → (¬ v23) → (¬ v65) → (¬ v154) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 2, 4, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c296 : (¬ v1) → (¬ v29) → (¬ v87) → (¬ v139) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 4, 6, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c297 : (¬ v1) → (¬ v29) → (¬ v91) → (¬ v160) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 4, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c298 : (¬ v1) → (¬ v31) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c299 : (¬ v1) → (¬ v31) → (¬ v103) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 6, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c300 : (¬ v1) → (¬ v31) → (¬ v106) → (¬ v210) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 3, 6, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c301 : (¬ v2) → (¬ v36) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 4, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c302 : (¬ v2) → (¬ v36) → (¬ v135) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 4, 6, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c303 : (¬ v2) → (¬ v38) → (¬ v152) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 4, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c304 : (¬ v4) → (¬ v43) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c305 : (¬ v4) → (¬ v43) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c306 : (¬ v4) → (¬ v43) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c307 : (¬ v4) → (¬ v46) → (¬ v209) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 6, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c308 : (¬ v5) → (¬ v51) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨0, 1, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c309 : (¬ v6) → (¬ v52) → (¬ v90) → (¬ v156) → False := fun a b c d => hn (.inr (.inl ⟨0, 2, 3, 4, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c310 : (¬ v6) → (¬ v54) → (¬ v104) → (¬ v206) → False := fun a b c d => hn (.inr (.inl ⟨0, 2, 3, 6, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c311 : (¬ v6) → (¬ v57) → (¬ v119) → (¬ v247) → False := fun a b c d => hn (.inr (.inl ⟨0, 2, 3, 9, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c312 : (¬ v9) → (¬ v87) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 4, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c313 : (¬ v9) → (¬ v87) → (¬ v135) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 4, 6, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c314 : (¬ v11) → (¬ v103) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c315 : (¬ v11) → (¬ v103) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c316 : (¬ v11) → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c317 : (¬ v12) → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨0, 3, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c318 : (¬ v13) → (¬ v134) → (¬ v191) → (¬ v212) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 7, 8, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c319 : (¬ v13) → (¬ v135) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c320 : (¬ v13) → (¬ v135) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c321 : (¬ v13) → (¬ v135) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c322 : (¬ v15) → (¬ v163) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨0, 4, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c323 : (¬ v16) → (¬ v191) → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 7, 8, 11, 13, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c324 : (¬ v17) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 9, 10, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c325 : (¬ v17) → (¬ v200) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c326 : (¬ v18) → (¬ v204) → (¬ v252) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c327 : (¬ v19) → (¬ v209) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨0, 6, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c328 : (¬ v20) → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨0, 9, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c329 : (¬ v21) → (¬ v252) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨0, 10, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c330 : (¬ v22) → (¬ v52) → (¬ v86) → (¬ v126) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 5, 6, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c331 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v135) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c332 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v136) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 10, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c333 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v138) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c334 : (¬ v22) → (¬ v52) → (¬ v87) → (¬ v140) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 6, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c335 : (¬ v22) → (¬ v52) → (¬ v88) → (¬ v142) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 7, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c336 : (¬ v22) → (¬ v52) → (¬ v90) → (¬ v154) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c337 : (¬ v22) → (¬ v52) → (¬ v91) → (¬ v158) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c338 : (¬ v22) → (¬ v52) → (¬ v93) → (¬ v164) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 4, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c339 : (¬ v22) → (¬ v53) → (¬ v95) → (¬ v168) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 6, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c340 : (¬ v22) → (¬ v53) → (¬ v95) → (¬ v169) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 6, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c341 : (¬ v22) → (¬ v53) → (¬ v95) → (¬ v170) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 6, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c342 : (¬ v22) → (¬ v53) → (¬ v96) → (¬ v172) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 5, 7, 9, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c343 : (¬ v22) → (¬ v54) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c344 : (¬ v22) → (¬ v54) → (¬ v103) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c345 : (¬ v22) → (¬ v54) → (¬ v104) → (¬ v204) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c346 : (¬ v22) → (¬ v54) → (¬ v107) → (¬ v211) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 6, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c347 : (¬ v22) → (¬ v57) → (¬ v117) → (¬ v243) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 3, 9, 11, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c348 : (¬ v23) → (¬ v61) → (¬ v126) → (¬ v168) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 4, 5, 6, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c349 : (¬ v23) → (¬ v62) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 4, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c350 : (¬ v23) → (¬ v62) → (¬ v139) → (¬ v211) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 4, 6, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c351 : (¬ v25) → (¬ v75) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c352 : (¬ v25) → (¬ v75) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c353 : (¬ v25) → (¬ v75) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c354 : (¬ v25) → (¬ v78) → (¬ v209) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨1, 2, 6, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c355 : (¬ v29) → (¬ v87) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 4, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c356 : (¬ v29) → (¬ v87) → (¬ v135) → (¬ v202) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 4, 6, 9, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c357 : (¬ v30) → (¬ v96) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 5, 7, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c358 : (¬ v31) → (¬ v103) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c359 : (¬ v31) → (¬ v103) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c360 : (¬ v31) → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c361 : (¬ v34) → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨1, 3, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c362 : (¬ v36) → (¬ v135) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c363 : (¬ v36) → (¬ v135) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c364 : (¬ v36) → (¬ v135) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c365 : (¬ v38) → (¬ v152) → (¬ v237) → (¬ v249) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 9, 10, 11, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c366 : (¬ v39) → (¬ v163) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨1, 4, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c367 : (¬ v42) → (¬ v191) → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 7, 8, 11, 13, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c368 : (¬ v43) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 9, 10, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c369 : (¬ v43) → (¬ v200) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c370 : (¬ v46) → (¬ v209) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨1, 6, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c371 : (¬ v49) → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨1, 9, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c372 : (¬ v50) → (¬ v252) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨1, 10, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c373 : (¬ v60) → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨2, 3, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c374 : (¬ v75) → (¬ v200) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨2, 6, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c375 : (¬ v85) → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨2, 9, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c376 : (¬ v86) → (¬ v127) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 5, 7, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c377 : (¬ v87) → (¬ v135) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c378 : (¬ v87) → (¬ v135) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 6, 9, 10, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c379 : (¬ v87) → (¬ v135) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 6, 9, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c380 : (¬ v93) → (¬ v163) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨3, 4, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c381 : (¬ v98) → (¬ v183) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨3, 5, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c382 : (¬ v103) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨3, 6, 9, 10, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c383 : (¬ v103) → (¬ v200) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨3, 6, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c384 : (¬ v106) → (¬ v209) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨3, 6, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c385 : (¬ v118) → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨3, 9, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c386 : (¬ v121) → (¬ v252) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨3, 10, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c387 : (¬ v135) → (¬ v198) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inl ⟨4, 6, 9, 10, 12, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c388 : (¬ v135) → (¬ v200) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨4, 6, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c389 : (¬ v138) → (¬ v209) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨4, 6, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c390 : (¬ v154) → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨4, 9, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c391 : (¬ v158) → (¬ v252) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨4, 10, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c392 : (¬ v191) → (¬ v213) → (¬ v230) → (¬ v253) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 8, 10, 12, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c393 : (¬ v191) → (¬ v215) → (¬ v235) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 8, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c394 : (¬ v192) → (¬ v222) → (¬ v252) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c395 : (¬ v194) → (¬ v226) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨6, 7, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c396 : (¬ v197) → (¬ v235) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨6, 8, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c397 : (¬ v198) → (¬ v238) → (¬ v252) → (¬ v259) → False := fun a b c d => hn (.inr (.inl ⟨6, 9, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c398 : (¬ v200) → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨6, 9, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c399 : (¬ v204) → (¬ v252) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨6, 10, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c400 : (¬ v238) → (¬ v252) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inl ⟨9, 10, 12, 13, 14, 15, by decide, by decide, by decide, by decide, by decide, boolFalse a, boolFalse b, boolFalse c, boolFalse d⟩))
  have c401 : v1 → v30 → (¬ v7) → (¬ v61) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 5, 1, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c402 : v2 → v35 → (¬ v6) → (¬ v53) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 5, 1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c403 : v9 → v86 → (¬ v0) → (¬ v24) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 5, 3, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c404 : v2 → v36 → (¬ v6) → (¬ v54) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 6, 1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c405 : v7 → v62 → (¬ v10) → (¬ v95) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 6, 2, 4, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c406 : v4 → (¬ v6) → (¬ v52) → (¬ v87) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c407 : v4 → (¬ v6) → (¬ v53) → (¬ v95) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 1, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c408 : v4 → (¬ v7) → (¬ v61) → (¬ v126) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 1, 2, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c409 : v11 → (¬ v0) → (¬ v23) → (¬ v62) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 3, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c410 : v11 → (¬ v0) → (¬ v24) → (¬ v68) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 3, 1, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c411 : v11 → (¬ v2) → (¬ v35) → (¬ v126) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 3, 1, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c412 : v13 → (¬ v0) → (¬ v22) → (¬ v54) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 4, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c413 : v13 → (¬ v0) → (¬ v24) → (¬ v68) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 6, 4, 1, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c414 : v1 → v32 → (¬ v7) → (¬ v63) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 1, 3, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c415 : v2 → v37 → (¬ v6) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 1, 4, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c416 : v9 → v88 → (¬ v0) → (¬ v26) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 3, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c417 : v11 → v102 → (¬ v0) → (¬ v26) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 3, 6, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c418 : v11 → v102 → (¬ v7) → (¬ v63) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 3, 6, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c419 : v13 → v134 → (¬ v0) → (¬ v26) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 4, 6, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c420 : v13 → v134 → (¬ v6) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 7, 4, 6, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c421 : v16 → (¬ v0) → (¬ v22) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 7, 6, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c422 : v16 → (¬ v0) → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 7, 6, 1, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c423 : v9 → v89 → (¬ v0) → (¬ v27) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 8, 3, 4, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c424 : v10 → v97 → (¬ v0) → (¬ v27) → False := fun a b c d => hn (.inr (.inr (.inl ⟨0, 8, 3, 5, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c425 : v14 → (¬ v0) → (¬ v26) → (¬ v80) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 4, 1, 2, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c426 : v17 → (¬ v0) → (¬ v22) → (¬ v57) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c427 : v17 → (¬ v0) → (¬ v24) → (¬ v71) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c428 : v17 → (¬ v1) → (¬ v32) → (¬ v110) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 3, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c429 : v17 → (¬ v2) → (¬ v37) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c430 : v17 → (¬ v3) → (¬ v40) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 1, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c431 : v17 → (¬ v9) → (¬ v88) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 3, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c432 : v17 → (¬ v10) → (¬ v96) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 9, 6, 3, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c433 : v18 → (¬ v0) → (¬ v22) → (¬ v58) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 10, 6, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c434 : v5 → (¬ v6) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c435 : v5 → (¬ v6) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c436 : v5 → (¬ v6) → (¬ v57) → (¬ v118) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 3, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c437 : v5 → (¬ v7) → (¬ v65) → (¬ v154) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 2, 4, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c438 : v5 → (¬ v11) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 3, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c439 : v5 → (¬ v13) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 1, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c440 : v12 → (¬ v0) → (¬ v23) → (¬ v67) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c441 : v12 → (¬ v0) → (¬ v25) → (¬ v78) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 2, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c442 : v12 → (¬ v0) → (¬ v28) → (¬ v85) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 2, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c443 : v12 → (¬ v2) → (¬ v38) → (¬ v154) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 1, 4, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c444 : v12 → (¬ v13) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 3, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c445 : v15 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 4, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c446 : v15 → (¬ v1) → (¬ v33) → (¬ v118) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 4, 1, 3, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c447 : v15 → (¬ v6) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 4, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c448 : v19 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 6, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c449 : v19 → (¬ v1) → (¬ v30) → (¬ v101) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 6, 1, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c450 : v19 → (¬ v6) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 6, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c451 : v20 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c452 : v20 → (¬ v1) → (¬ v31) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c453 : v20 → (¬ v2) → (¬ v36) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 4, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c454 : v20 → (¬ v3) → (¬ v41) → (¬ v185) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 5, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c455 : v20 → (¬ v4) → (¬ v45) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 1, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c456 : v20 → (¬ v8) → (¬ v77) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 2, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c457 : v20 → (¬ v9) → (¬ v87) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 3, 4, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c458 : v20 → (¬ v11) → (¬ v104) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 3, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c459 : v20 → (¬ v11) → (¬ v105) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 3, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c460 : v20 → (¬ v16) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 9, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c461 : v21 → (¬ v0) → (¬ v22) → (¬ v60) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c462 : v21 → (¬ v1) → (¬ v29) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 1, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c463 : v21 → (¬ v4) → (¬ v43) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 1, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c464 : v21 → (¬ v6) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c465 : v21 → (¬ v11) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 3, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c466 : v21 → (¬ v13) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨0, 12, 10, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c467 : v31 → (¬ v23) → (¬ v61) → (¬ v126) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 6, 3, 2, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c468 : v36 → (¬ v22) → (¬ v53) → (¬ v95) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 6, 4, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c469 : v29 → v88 → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 3, 4, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c470 : v31 → v102 → (¬ v23) → (¬ v63) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 3, 6, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c471 : v31 → v102 → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 3, 6, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c472 : v36 → v134 → (¬ v22) → (¬ v55) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 4, 6, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c473 : v36 → v134 → (¬ v24) → (¬ v69) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 7, 4, 6, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c474 : v42 → (¬ v22) → (¬ v52) → (¬ v88) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 7, 6, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c475 : v42 → (¬ v22) → (¬ v53) → (¬ v96) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 7, 6, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c476 : v42 → (¬ v23) → (¬ v61) → (¬ v127) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 7, 6, 2, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c477 : v32 → v109 → (¬ v23) → (¬ v64) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 3, 7, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c478 : v32 → v109 → (¬ v24) → (¬ v70) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 3, 7, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c479 : v37 → v141 → (¬ v22) → (¬ v56) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 4, 7, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c480 : v37 → v141 → (¬ v24) → (¬ v70) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 4, 7, 2, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c481 : v40 → v171 → (¬ v23) → (¬ v64) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 8, 5, 7, 2, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c482 : v33 → (¬ v24) → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 3, 2, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c483 : v38 → (¬ v24) → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 4, 2, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c484 : v43 → (¬ v22) → (¬ v52) → (¬ v90) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c485 : v43 → (¬ v22) → (¬ v53) → (¬ v98) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c486 : v43 → (¬ v22) → (¬ v55) → (¬ v110) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 3, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c487 : v43 → (¬ v23) → (¬ v61) → (¬ v129) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c488 : v43 → (¬ v23) → (¬ v63) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c489 : v43 → (¬ v23) → (¬ v64) → (¬ v147) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c490 : v43 → (¬ v24) → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c491 : v43 → (¬ v24) → (¬ v70) → (¬ v176) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 2, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c492 : v43 → (¬ v29) → (¬ v88) → (¬ v142) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 3, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c493 : v43 → (¬ v30) → (¬ v96) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 3, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c494 : v43 → (¬ v35) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 9, 6, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c495 : v28 → v84 → (¬ v37) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 2, 9, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c496 : v31 → v104 → (¬ v26) → (¬ v81) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 3, 6, 2, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c497 : v33 → v116 → (¬ v26) → (¬ v81) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 3, 9, 2, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c498 : v38 → v152 → (¬ v26) → (¬ v81) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 4, 9, 2, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c499 : v43 → v198 → (¬ v27) → (¬ v82) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 2, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c500 : v43 → v198 → (¬ v29) → (¬ v91) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c501 : v43 → v198 → (¬ v30) → (¬ v99) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c502 : v43 → v198 → (¬ v32) → (¬ v111) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 10, 6, 9, 3, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c503 : v41 → (¬ v23) → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 5, 2, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c504 : v44 → (¬ v22) → (¬ v53) → (¬ v99) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 6, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c505 : v44 → (¬ v26) → (¬ v80) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 6, 2, 7, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c506 : v47 → (¬ v22) → (¬ v53) → (¬ v99) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 2, 3, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c507 : v47 → (¬ v22) → (¬ v55) → (¬ v111) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 2, 3, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c508 : v47 → (¬ v24) → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 2, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c509 : v47 → (¬ v29) → (¬ v88) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 3, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c510 : v47 → (¬ v35) → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 10, 9, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c511 : v43 → v199 → (¬ v22) → (¬ v59) → False := fun a b c d => hn (.inr (.inr (.inl ⟨1, 11, 6, 9, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c512 : v45 → (¬ v23) → (¬ v63) → (¬ v144) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 6, 2, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c513 : v48 → (¬ v22) → (¬ v56) → (¬ v114) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 9, 2, 3, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c514 : v48 → (¬ v23) → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 9, 2, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c515 : v48 → (¬ v29) → (¬ v89) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 11, 9, 3, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c516 : v34 → (¬ v23) → (¬ v62) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 3, 2, 4, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c517 : v34 → (¬ v25) → (¬ v75) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 3, 2, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c518 : v34 → (¬ v36) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 3, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c519 : v39 → (¬ v25) → (¬ v75) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 4, 2, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c520 : v39 → (¬ v31) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 4, 3, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c521 : v46 → (¬ v32) → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 6, 3, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c522 : v49 → (¬ v22) → (¬ v52) → (¬ v93) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 3, 4, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c523 : v49 → (¬ v22) → (¬ v54) → (¬ v106) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 3, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c524 : v49 → (¬ v23) → (¬ v62) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 4, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c525 : v49 → (¬ v25) → (¬ v76) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c526 : v49 → (¬ v26) → (¬ v81) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 2, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c527 : v49 → (¬ v29) → (¬ v87) → (¬ v138) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 4, 6, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c528 : v49 → (¬ v30) → (¬ v96) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c529 : v49 → (¬ v31) → (¬ v104) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c530 : v49 → (¬ v32) → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 3, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c531 : v49 → (¬ v36) → (¬ v137) → (¬ v207) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 4, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c532 : v49 → (¬ v37) → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 4, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c533 : v49 → (¬ v42) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 9, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c534 : v50 → (¬ v25) → (¬ v75) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 10, 2, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c535 : v50 → (¬ v31) → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 10, 3, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c536 : v50 → (¬ v36) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 12, 10, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c537 : v51 → (¬ v25) → (¬ v75) → (¬ v201) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 2, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c538 : v51 → (¬ v25) → (¬ v76) → (¬ v205) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 2, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c539 : v51 → (¬ v30) → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c540 : v51 → (¬ v31) → (¬ v103) → (¬ v201) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c541 : v51 → (¬ v31) → (¬ v104) → (¬ v205) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c542 : v51 → (¬ v32) → (¬ v111) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 3, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c543 : v51 → (¬ v37) → (¬ v143) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 4, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c544 : v51 → (¬ v47) → (¬ v237) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨1, 13, 12, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c545 : v54 → v102 → (¬ v61) → (¬ v127) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 7, 3, 6, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c546 : v55 → v109 → (¬ v61) → (¬ v128) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 8, 3, 7, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c547 : v52 → v90 → (¬ v69) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 9, 3, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c548 : v57 → (¬ v61) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 9, 3, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c549 : v57 → (¬ v74) → (¬ v191) → (¬ v212) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 9, 3, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c550 : v75 → (¬ v61) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 9, 6, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c551 : v54 → v104 → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 6, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c552 : v54 → v104 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 6, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c553 : v54 → v104 → (¬ v70) → (¬ v177) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 6, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c554 : v57 → v116 → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 9, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c555 : v57 → v116 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 3, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c556 : v65 → v152 → (¬ v55) → (¬ v111) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 4, 9, 3, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c557 : v65 → v152 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 4, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c558 : v71 → v181 → (¬ v63) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 5, 9, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c559 : v75 → v198 → (¬ v69) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 10, 6, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c560 : v54 → v105 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 3, 6, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c561 : v55 → v112 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 3, 7, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c562 : v57 → v117 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 3, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c563 : v62 → v137 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 4, 6, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c564 : v75 → v199 → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 9, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c565 : v75 → v199 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c566 : v75 → v199 → (¬ v79) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 9, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c567 : v76 → v203 → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 10, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c568 : v76 → v203 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 6, 10, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c569 : v81 → v221 → (¬ v64) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 7, 10, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c570 : v81 → v221 → (¬ v70) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 11, 7, 10, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c571 : v77 → (¬ v61) → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 11, 6, 4, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c572 : v57 → v118 → (¬ v72) → (¬ v185) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 5, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c573 : v57 → v118 → (¬ v81) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c574 : v57 → v118 → (¬ v82) → (¬ v230) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 8, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c575 : v57 → v118 → (¬ v83) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 9, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c576 : v58 → v121 → (¬ v69) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 10, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c577 : v58 → v121 → (¬ v70) → (¬ v179) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 3, 10, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c578 : v80 → v219 → (¬ v66) → (¬ v161) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 7, 9, 4, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c579 : v80 → v219 → (¬ v73) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 12, 7, 9, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c580 : v60 → (¬ v62) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c581 : v60 → (¬ v69) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 5, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c582 : v60 → (¬ v75) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 6, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c583 : v60 → (¬ v84) → (¬ v237) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 3, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c584 : v78 → (¬ v62) → (¬ v136) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 6, 4, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c585 : v85 → (¬ v74) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨2, 12, 9, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c586 : v57 → v119 → (¬ v81) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c587 : v58 → v122 → (¬ v69) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 10, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c588 : v60 → v124 → (¬ v69) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 12, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c589 : v60 → v124 → (¬ v79) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 12, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c590 : v60 → v124 → (¬ v81) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 3, 12, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c591 : v63 → v146 → (¬ v73) → (¬ v188) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 4, 7, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c592 : v67 → v163 → (¬ v79) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 4, 12, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c593 : v67 → v163 → (¬ v81) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 4, 12, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c594 : v69 → v175 → (¬ v66) → (¬ v162) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 5, 7, 4, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c595 : v78 → v209 → (¬ v69) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨2, 13, 6, 12, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c596 : v90 → (¬ v102) → (¬ v191) → (¬ v212) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 9, 4, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c597 : v103 → (¬ v86) → (¬ v127) → (¬ v172) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 9, 6, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c598 : v103 → (¬ v86) → (¬ v128) → (¬ v176) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 9, 6, 4, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c599 : v87 → v136 → (¬ v96) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 4, 6, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c600 : v90 → v152 → (¬ v96) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 4, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c601 : v103 → v198 → (¬ v86) → (¬ v130) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c602 : v103 → v198 → (¬ v88) → (¬ v143) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c603 : v103 → v198 → (¬ v89) → (¬ v148) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c604 : v103 → v198 → (¬ v96) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c605 : v103 → v198 → (¬ v97) → (¬ v177) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 10, 6, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c606 : v104 → (¬ v86) → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 6, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c607 : v104 → (¬ v88) → (¬ v142) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 6, 4, 7, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c608 : v104 → (¬ v96) → (¬ v172) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 6, 5, 7, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c609 : v116 → (¬ v86) → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 10, 9, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c610 : v90 → v153 → (¬ v97) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 4, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c611 : v99 → v184 → (¬ v89) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 5, 10, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c612 : v103 → v199 → (¬ v89) → (¬ v149) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 6, 9, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c613 : v103 → v199 → (¬ v97) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 6, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c614 : v103 → v199 → (¬ v109) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 11, 6, 9, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c615 : v117 → (¬ v86) → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 11, 9, 4, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c616 : v117 → (¬ v102) → (¬ v191) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 11, 9, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c617 : v90 → v154 → (¬ v96) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c618 : v90 → v154 → (¬ v97) → (¬ v179) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c619 : v90 → v154 → (¬ v100) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c620 : v90 → v154 → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c621 : v90 → v154 → (¬ v113) → (¬ v230) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 8, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c622 : v90 → v154 → (¬ v114) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 9, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c623 : v91 → v158 → (¬ v103) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 4, 10, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c624 : v98 → v183 → (¬ v92) → (¬ v161) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 5, 9, 4, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c625 : v98 → v183 → (¬ v113) → (¬ v230) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 5, 9, 8, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c626 : v99 → v185 → (¬ v89) → (¬ v150) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 5, 10, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c627 : v103 → v200 → (¬ v86) → (¬ v132) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 9, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c628 : v103 → v200 → (¬ v111) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c629 : v104 → v204 → (¬ v88) → (¬ v145) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 10, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c630 : v104 → v204 → (¬ v96) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 6, 10, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c631 : v110 → v219 → (¬ v92) → (¬ v161) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 7, 9, 4, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c632 : v110 → v219 → (¬ v100) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 12, 7, 9, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c633 : v93 → (¬ v96) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 4, 5, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c634 : v93 → (¬ v103) → (¬ v198) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 4, 6, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c635 : v93 → (¬ v116) → (¬ v237) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 4, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c636 : v106 → (¬ v88) → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 6, 4, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c637 : v106 → (¬ v96) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 6, 5, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c638 : v106 → (¬ v98) → (¬ v181) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 6, 5, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c639 : v118 → (¬ v87) → (¬ v136) → (¬ v204) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 9, 4, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c640 : v118 → (¬ v88) → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 9, 4, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c641 : v118 → (¬ v104) → (¬ v203) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 9, 6, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c642 : v121 → (¬ v86) → (¬ v127) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 10, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c643 : v121 → (¬ v87) → (¬ v135) → (¬ v200) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 12, 10, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c644 : v90 → v155 → (¬ v109) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 9, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c645 : v91 → v159 → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 10, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c646 : v93 → v163 → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 12, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c647 : v93 → v163 → (¬ v109) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 12, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c648 : v93 → v163 → (¬ v111) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 4, 12, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c649 : v101 → v189 → (¬ v88) → (¬ v146) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 5, 12, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c650 : v104 → v205 → (¬ v88) → (¬ v146) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 10, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c651 : v106 → v209 → (¬ v86) → (¬ v133) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 4, 5, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c652 : v106 → v209 → (¬ v88) → (¬ v146) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 4, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c653 : v106 → v209 → (¬ v89) → (¬ v151) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 4, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c654 : v106 → v209 → (¬ v96) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c655 : v106 → v209 → (¬ v97) → (¬ v180) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c656 : v106 → v209 → (¬ v109) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c657 : v106 → v209 → (¬ v111) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c658 : v106 → v209 → (¬ v112) → (¬ v225) → False := fun a b c d => hn (.inr (.inr (.inl ⟨3, 13, 6, 12, 7, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c659 : v119 → (¬ v87) → (¬ v137) → (¬ v208) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 9, 4, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c660 : v124 → (¬ v86) → (¬ v127) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c661 : v124 → (¬ v87) → (¬ v135) → (¬ v201) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 6, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c662 : v124 → (¬ v87) → (¬ v136) → (¬ v205) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 6, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c663 : v124 → (¬ v87) → (¬ v137) → (¬ v208) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 6, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c664 : v124 → (¬ v88) → (¬ v141) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c665 : v124 → (¬ v88) → (¬ v143) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 4, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c666 : v124 → (¬ v96) → (¬ v173) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 5, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c667 : v124 → (¬ v102) → (¬ v191) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c668 : v124 → (¬ v103) → (¬ v198) → (¬ v239) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 6, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c669 : v124 → (¬ v104) → (¬ v203) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 6, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c670 : v124 → (¬ v116) → (¬ v237) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 13, 12, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c671 : v107 → (¬ v88) → (¬ v146) → (¬ v227) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 4, 7, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c672 : v107 → (¬ v96) → (¬ v175) → (¬ v227) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 5, 7, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c673 : v107 → (¬ v101) → (¬ v189) → (¬ v259) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 5, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c674 : v107 → (¬ v118) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 14, 6, 9, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c675 : v94 → (¬ v103) → (¬ v198) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 4, 6, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c676 : v94 → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 4, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c677 : v94 → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 4, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c678 : v108 → (¬ v110) → (¬ v217) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 7, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c679 : v108 → (¬ v110) → (¬ v220) → (¬ v248) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 7, 9, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c680 : v108 → (¬ v116) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c681 : v108 → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 6, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c682 : v120 → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c683 : v123 → (¬ v124) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c684 : v125 → (¬ v103) → (¬ v200) → (¬ v246) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 12, 6, 9, 12, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c685 : v125 → (¬ v119) → (¬ v247) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 12, 9, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c686 : v125 → (¬ v122) → (¬ v255) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨3, 15, 12, 10, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c687 : v135 → v198 → (¬ v127) → (¬ v173) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 10, 6, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c688 : v135 → v198 → (¬ v128) → (¬ v177) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 10, 6, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c689 : v136 → (¬ v127) → (¬ v172) → (¬ v217) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 10, 6, 5, 7, 9, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c690 : v152 → (¬ v134) → (¬ v191) → (¬ v213) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 10, 9, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c691 : v135 → v199 → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 6, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c692 : v135 → v199 → (¬ v141) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 6, 9, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c693 : v136 → v203 → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 6, 10, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c694 : v143 → v221 → (¬ v128) → (¬ v178) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 11, 7, 10, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c695 : v129 → v183 → (¬ v149) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 5, 9, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c696 : v135 → v200 → (¬ v127) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 6, 9, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c697 : v135 → v200 → (¬ v143) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 6, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c698 : v136 → v204 → (¬ v127) → (¬ v174) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 6, 10, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c699 : v142 → v219 → (¬ v128) → (¬ v179) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 9, 5, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c700 : v142 → v219 → (¬ v131) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 9, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c701 : v142 → v219 → (¬ v157) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c702 : v143 → v222 → (¬ v131) → (¬ v187) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 12, 7, 10, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c703 : v138 → (¬ v127) → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 6, 5, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c704 : v138 → (¬ v129) → (¬ v181) → (¬ v238) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 6, 5, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c705 : v154 → (¬ v134) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 9, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c706 : v154 → (¬ v136) → (¬ v203) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 9, 6, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c707 : v158 → (¬ v134) → (¬ v191) → (¬ v215) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 12, 10, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c708 : v127 → v175 → (¬ v149) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 5, 7, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c709 : v138 → v209 → (¬ v127) → (¬ v175) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 6, 12, 5, 7, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c710 : v138 → v209 → (¬ v141) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 6, 12, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c711 : v138 → v209 → (¬ v143) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 6, 12, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c712 : v148 → v231 → (¬ v131) → (¬ v188) → False := fun a b c d => hn (.inr (.inr (.inl ⟨4, 13, 8, 10, 5, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c713 : v163 → (¬ v127) → (¬ v173) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 5, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c714 : v163 → (¬ v134) → (¬ v191) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 6, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c715 : v163 → (¬ v135) → (¬ v198) → (¬ v239) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 6, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c716 : v163 → (¬ v152) → (¬ v237) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 13, 12, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c717 : v139 → (¬ v154) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 14, 6, 9, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c718 : v140 → (¬ v142) → (¬ v217) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 6, 7, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c719 : v140 → (¬ v152) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c720 : v140 → (¬ v163) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 6, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c721 : v156 → (¬ v163) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c722 : v160 → (¬ v163) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c723 : v164 → (¬ v155) → (¬ v247) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 12, 9, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c724 : v164 → (¬ v159) → (¬ v255) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨4, 15, 12, 10, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c725 : v165 → v199 → (¬ v171) → (¬ v214) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 11, 6, 9, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c726 : v165 → v199 → (¬ v173) → (¬ v221) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 11, 6, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c727 : v165 → v199 → (¬ v177) → (¬ v229) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 11, 6, 9, 8, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c728 : v165 → v200 → (¬ v173) → (¬ v222) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 6, 9, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c729 : v165 → v200 → (¬ v184) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 6, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c730 : v172 → v219 → (¬ v178) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 7, 9, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c731 : v172 → v219 → (¬ v184) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 7, 9, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c732 : v173 → v222 → (¬ v178) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 12, 7, 10, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c733 : v168 → v209 → (¬ v173) → (¬ v223) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 13, 6, 12, 7, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c734 : v168 → v209 → (¬ v181) → (¬ v239) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 13, 6, 12, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c735 : v169 → (¬ v183) → (¬ v244) → (¬ v259) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 14, 6, 9, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c736 : v169 → (¬ v185) → (¬ v252) → (¬ v259) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 14, 6, 10, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c737 : v165 → v202 → (¬ v190) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inl ⟨5, 15, 6, 9, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c738 : v170 → (¬ v172) → (¬ v217) → (¬ v240) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 15, 6, 7, 9, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c739 : v170 → (¬ v181) → (¬ v238) → (¬ v254) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 15, 6, 9, 10, 12, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c740 : v170 → (¬ v189) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨5, 15, 6, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c741 : v199 → (¬ v191) → (¬ v213) → (¬ v229) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 11, 9, 7, 8, 10, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c742 : v200 → (¬ v191) → (¬ v214) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 12, 9, 7, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c743 : v200 → (¬ v192) → (¬ v221) → (¬ v249) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 12, 9, 7, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c744 : v204 → (¬ v191) → (¬ v214) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 12, 10, 7, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c745 : v204 → v252 → (¬ v191) → (¬ v216) → False := fun a b c d => hn (.inr (.inr (.inl ⟨6, 13, 10, 12, 7, 8, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c746 : v209 → (¬ v191) → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 13, 12, 7, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c747 : v202 → (¬ v195) → (¬ v227) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 9, 7, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c748 : v202 → (¬ v205) → (¬ v255) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 9, 10, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c749 : v202 → (¬ v209) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c750 : v206 → (¬ v195) → (¬ v227) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 10, 7, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c751 : v206 → (¬ v209) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c752 : v210 → (¬ v195) → (¬ v227) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 12, 7, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c753 : v210 → (¬ v205) → (¬ v255) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 12, 10, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c754 : v211 → (¬ v191) → (¬ v214) → (¬ v234) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 14, 7, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c755 : v211 → (¬ v192) → (¬ v221) → (¬ v251) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 14, 7, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c756 : v211 → (¬ v200) → (¬ v244) → (¬ v260) → False := fun a b c d => hn (.inr (.inr (.inr ⟨6, 15, 14, 9, 12, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c757 : v217 → v238 → (¬ v214) → (¬ v232) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 12, 9, 10, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c758 : v219 → v244 → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 13, 9, 12, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c759 : v219 → v244 → (¬ v221) → (¬ v250) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 13, 9, 12, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c760 : v222 → v252 → (¬ v214) → (¬ v233) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 13, 10, 12, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c761 : v220 → (¬ v213) → (¬ v231) → (¬ v255) → False := fun a b c d => hn (.inr (.inr (.inr ⟨7, 14, 9, 8, 10, 13, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c762 : v219 → v246 → (¬ v227) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 9, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c763 : v222 → v254 → (¬ v227) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c764 : v227 → v262 → (¬ v214) → (¬ v234) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 13, 14, 8, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c765 : v227 → v262 → (¬ v221) → (¬ v251) → False := fun a b c d => hn (.inr (.inr (.inl ⟨7, 15, 13, 14, 10, 11, by decide, by decide, by decide, by decide, by decide, by decide, a, b, boolFalse c, boolFalse d⟩)))
  have c766 : v240 → (¬ v244) → (¬ v259) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨9, 15, 10, 12, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c767 : v246 → (¬ v239) → (¬ v255) → (¬ v262) → False := fun a b c d => hn (.inr (.inr (.inr ⟨9, 15, 12, 10, 13, 14, by decide, by decide, by decide, by decide, by decide, by decide, a, boolFalse b, boolFalse c, boolFalse d⟩)))
  have c768 : v200 → v252 → v103 → v52 → v198 → v141 → v0 → v89 → v42 → v128 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v64 := fromNegation (fun z => c35 a3 z a7)
    have u6 : v256 := fromNegation (fun z => c112 z u4 u1)
    have u7 : ¬ v23 := fun z => c114 a6 z u5
    have u8 : ¬ v86 := fun z => c154 a3 z a9
    have u9 : ¬ v88 := fun z => c156 a3 z a5
    have u10 : ¬ v148 := fun z => c157 a3 a7 z
    have u11 : v130 := fromNegation (fun z => c601 a2 a4 u8 z)
    have u12 : v143 := fromNegation (fun z => c602 a2 a4 u9 z)
    have u13 : ¬ v213 := fun z => c76 u12 u10 z
    have u14 : ¬ v192 := fun z => c90 u0 z u13
    have u15 : ¬ v222 := fun z => c233 u12 z a1
    have u16 : v173 := fromNegation (fun z => c728 u3 a0 z u15)
    have u17 : v229 := fromNegation (fun z => c741 u2 u0 u13 z)
    have u18 : ¬ v249 := fun z => c272 u17 z u6
    have u19 : v184 := fromNegation (fun z => c729 u3 a0 z u18)
    have u20 : v221 := fromNegation (fun z => c743 a0 u14 z u18)
    have u21 : ¬ v61 := fun z => c176 z u11 u19
    have u22 : ¬ v127 := fun z => c224 z u16 u20
    exact c476 a8 u7 u21 u22
  have c769 : v200 → v252 → v103 → v198 → v42 → v135 → v0 → v89 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u8 : ¬ v126 := fun z => c221 z u5 u2
    have u9 : v128 := fromNegation (fun z => c691 a5 u2 z a8)
    have u10 : v141 := fromNegation (fun z => c692 a5 u2 z u4)
    have u11 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u12 : ¬ v52 := fun z => c768 a0 a1 a2 z a3 u10 a6 a7 a4 u9
    have u13 : v86 := fromNegation (fun z => c330 u3 u12 z u8)
    have u14 : v88 := fromNegation (fun z => c474 a4 u3 u12 z)
    have u15 : ¬ v127 := fun z => c200 u13 z u11
    have u16 : ¬ v213 := fun z => c204 u14 u10 z
    have u17 : v173 := fromNegation (fun z => c687 a5 a3 u15 z)
    have u18 : v229 := fromNegation (fun z => c741 u2 u0 u16 z)
    have u19 : ¬ v192 := fun z => c90 u0 z u16
    have u20 : ¬ v222 := fun z => c256 u17 z a1
    have u21 : ¬ v249 := fun z => c272 u18 z u7
    have u22 : v143 := fromNegation (fun z => c697 a5 a0 z u20)
    have u23 : v221 := fromNegation (fun z => c743 a0 u19 z u21)
    exact c206 u14 u22 u23
  have c770 : v20 → v49 → (¬ v262) → v0 → (¬ v135) → (¬ v222) → v90 → (¬ v96) → v87 → v200 → v134 → v97 → v173 → v226 → v88 → v154 → v111 → v42 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u7 : v53 := fromNegation (fun z => c475 a17 u3 z a7)
    have u8 : v174 := fromNegation (fun z => c617 a6 a15 a7 z)
    have u9 : v70 := fromNegation (fun z => c38 u7 z a11)
    have u10 : ¬ v24 := fun z => c116 a3 z u9
    have u11 : ¬ v6 := fun z => c133 z u7 a11
    have u12 : ¬ v177 := fun z => c161 u7 a11 z
    have u13 : ¬ v69 := fun z => c190 z u8 a13
    have u14 : ¬ v36 := fun z => c473 z a10 u10 u13
    have u15 : v229 := fromNegation (fun z => c727 u4 u2 u12 z)
    have u16 : ¬ v213 := fun z => c84 a12 u12 z
    have u17 : ¬ v192 := fun z => c90 u0 z u16
    have u18 : ¬ v249 := fun z => c272 u15 z u6
    have u19 : v221 := fromNegation (fun z => c743 a9 u17 z u18)
    have u20 : ¬ v55 := fun z => c169 z a16 u19
    have u21 : ¬ v143 := fun z => c206 a14 z u19
    have u22 : v37 := fromNegation (fun z => c532 a1 z u21 a5)
    have u23 : ¬ v2 := fun z => c415 z u22 u11 u20
    have u24 : v138 := fromNegation (fun z => c453 a0 u23 u14 z)
    have u25 : ¬ v209 := fun z => c203 a8 u24 z
    have u26 : v202 := fromNegation (fun z => c302 u23 u14 a4 z)
    exact c749 u26 u25 u1 a2
  have c771 : v20 → v200 → (¬ v262) → v0 → v173 → v49 → v90 → (¬ v135) → v134 → v97 → v226 → v87 → v154 → v88 → v42 → v252 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u7 : ¬ v222 := fun z => c256 a4 z a15
    have u8 : v111 := fromNegation (fun z => c620 a6 a12 z u7)
    have u9 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u10 : v96 := fromNegation (fun z => c770 a0 a5 a2 a3 a7 u7 a6 z a11 a1 a8 a9 a4 a10 a13 a12 u8 a14)
    have u11 : ¬ v213 := fun z => c209 u10 u9 z
    have u12 : ¬ v221 := fun z => c211 u10 a4 z
    have u13 : v229 := fromNegation (fun z => c741 u2 u0 u11 z)
    have u14 : ¬ v192 := fun z => c90 u0 z u11
    have u15 : ¬ v249 := fun z => c272 u13 z u6
    exact c743 a1 u14 u12 u15
  have c772 : v20 → v200 → v0 → (¬ v262) → v103 → v198 → v49 → v134 → v109 → v226 → v97 → v154 → v42 → v89 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v95 := fun z => c208 z u4 u1
    have u6 : ¬ v126 := fun z => c221 z u4 u1
    have u7 : ¬ v238 := fun z => c243 u4 a5 z
    have u8 : v252 := fromNegation (fun z => c400 u7 z u0 a3)
    have u9 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u10 : ¬ v135 := fun z => c769 a1 u8 a4 a5 a12 z a2 a13 a14
    have u11 : v47 := fromNegation (fun z => c32 z a6 u7)
    have u12 : v90 := fromNegation (fun z => c50 z a4 u10)
    have u13 : v87 := fromNegation (fun z => c51 z a4 u10)
    have u14 : v152 := fromNegation (fun z => c78 z a11 u7)
    have u15 : ¬ v52 := fun z => c155 z u13 a7
    have u16 : v86 := fromNegation (fun z => c330 u2 u15 z u6)
    have u17 : v88 := fromNegation (fun z => c474 a12 u2 u15 z)
    have u18 : ¬ v173 := fun z => c771 a0 a1 a3 a2 z a6 u12 u10 a7 a10 a9 u13 a11 u17 a12 u8
    have u19 : ¬ v127 := fun z => c200 u16 z u9
    have u20 : v35 := fromNegation (fun z => c510 u11 z u19 u18)
    have u21 : v96 := fromNegation (fun z => c600 u12 u14 z u18)
    have u22 : v222 := fromNegation (fun z => c728 u4 a1 u18 z)
    have u23 : ¬ v53 := fun z => c160 z u21 u9
    have u24 : ¬ v111 := fun z => c218 z u22 u8
    have u25 : ¬ v36 := fun z => c468 z u2 u23 u5
    have u26 : v55 := fromNegation (fun z => c507 u11 u2 z u24)
    have u27 : ¬ v6 := fun z => c135 z u26 a8
    have u28 : ¬ v2 := fun z => c402 z u20 u27 u23
    have u29 : v138 := fromNegation (fun z => c453 a0 u28 u25 z)
    have u30 : ¬ v209 := fun z => c203 u13 u29 z
    have u31 : v202 := fromNegation (fun z => c302 u28 u25 u10 z)
    exact c749 u31 u30 u0 a3
  have c773 : v204 → (¬ v54) → v36 → (¬ v24) → v226 → v97 → v134 → (¬ v206) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v95 := fun z => c208 z u3 u0
    have u5 : v53 := fromNegation (fun z => c468 a2 u1 z u4)
    have u6 : v69 := fromNegation (fun z => c473 a2 a6 a3 z)
    have u7 : v171 := fromNegation (fun z => c725 u3 u0 z u2)
    have u8 : ¬ v6 := fun z => c133 z u5 a5
    have u9 : ¬ v96 := fun z => c160 u5 z u7
    have u10 : ¬ v174 := fun z => c190 u6 z a4
    have u11 : v104 := fromNegation (fun z => c310 u8 a1 z a7)
    exact c630 u11 a0 u9 u10
  have c774 : (¬ v240) → v226 → v42 → (¬ v87) → (¬ v198) → (¬ v96) → v237 → (¬ v173) → (¬ v24) → v128 → v204 → (¬ v54) → (¬ v206) → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v22 := fun z => c5 z
    have u1 : v219 := fromNegation (fun z => c9 z)
    have u2 : v53 := fromNegation (fun z => c475 a2 u0 z a5)
    have u3 : ¬ v6 := fun z => c133 z u2 a13
    have u4 : v104 := fromNegation (fun z => c310 u3 a11 z a12)
    have u5 : v174 := fromNegation (fun z => c630 u4 a10 a5 z)
    have u6 : ¬ v69 := fun z => c190 z u5 a1
    have u7 : ¬ v127 := fun z => c225 z u5 a1
    have u8 : v86 := fromNegation (fun z => c606 u4 z u7 a7)
    have u9 : ¬ v52 := fun z => c154 z u8 a9
    have u10 : v140 := fromNegation (fun z => c334 u0 u9 a3 z)
    have u11 : ¬ v4 := fun z => c406 z u3 u9 a3
    have u12 : v88 := fromNegation (fun z => c474 a2 u0 u9 z)
    have u13 : ¬ v142 := fun z => c205 u12 z u1
    have u14 : v43 := fromNegation (fun z => c305 u11 z a4 a0)
    have u15 : v172 := fromNegation (fun z => c490 u14 a8 u6 z)
    have u16 : v217 := fromNegation (fun z => c718 u10 u13 z a0)
    exact c254 u15 u16 a6
  have c775 : (¬ v240) → v226 → (¬ v54) → v204 → (¬ v198) → (¬ v206) → v96 → (¬ v23) → v141 → v89 → v237 → v200 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v219 := fromNegation (fun z => c9 z)
    have u5 : ¬ v95 := fun z => c208 z u3 u0
    have u6 : ¬ v172 := fun z => c210 a6 z u4
    have u7 : ¬ v174 := fun z => c212 a6 z a1
    have u8 : ¬ v126 := fun z => c221 z u3 u0
    have u9 : v127 := fromNegation (fun z => c696 a12 a11 z u7)
    have u10 : v171 := fromNegation (fun z => c725 u3 u0 z u2)
    have u11 : ¬ v53 := fun z => c160 z a6 u10
    have u12 : ¬ v86 := fun z => c200 z u9 u10
    have u13 : v52 := fromNegation (fun z => c330 u1 z u12 u8)
    have u14 : v170 := fromNegation (fun z => c341 u1 u11 u5 z)
    have u15 : v217 := fromNegation (fun z => c738 u14 u6 z a0)
    have u16 : ¬ v6 := fun z => c132 z u13 a9
    have u17 : ¬ v88 := fun z => c156 u13 z a8
    have u18 : ¬ v142 := fun z => c231 z u15 a10
    have u19 : v104 := fromNegation (fun z => c310 u16 a2 z a5)
    have u20 : ¬ v4 := fun z => c407 z u16 u11 u5
    have u21 : v145 := fromNegation (fun z => c629 u19 a3 u17 z)
    have u22 : ¬ v63 := fun z => c182 z u21 a1
    have u23 : v43 := fromNegation (fun z => c305 u20 z a4 a0)
    exact c488 u23 a7 u22 u18
  have c776 : v200 → v42 → v0 → v103 → v226 → (¬ v178) → v134 → (¬ v240) → (¬ v149) → (¬ v25) → v20 → (¬ v262) → v49 → v154 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v219 := fromNegation (fun z => c9 z)
    have u5 : ¬ v54 := fun z => c165 z a3 u0
    have u6 : ¬ v241 := fun z => c245 u3 u0 z
    have u7 : v89 := fromNegation (fun z => c612 a3 u0 z a8)
    have u8 : v97 := fromNegation (fun z => c613 a3 u0 z a5)
    have u9 : v109 := fromNegation (fun z => c614 a3 u0 z u2)
    have u10 : ¬ v198 := fun z => c772 a10 a0 a2 a11 a3 z a12 a6 u9 a4 u8 a13 a1 u7 a5
    have u11 : v237 := fromNegation (fun z => c96 u10 u0 z)
    have u12 : v204 := fromNegation (fun z => c97 u10 a0 z)
    have u13 : ¬ v206 := fun z => c98 u10 z a7
    have u14 : v218 := fromNegation (fun z => c103 z u4 u6)
    have u15 : v75 := fromNegation (fun z => c352 a9 z u10 a7)
    have u16 : v64 := fromNegation (fun z => c564 u15 u0 z a8)
    have u17 : v70 := fromNegation (fun z => c565 u15 u0 z a5)
    have u18 : v221 := fromNegation (fun z => c101 u14 z u11)
    have u19 : ¬ v23 := fun z => c114 a2 z u16
    have u20 : ¬ v24 := fun z => c116 a2 z u17
    have u21 : ¬ v36 := fun z => c773 u12 u5 z u20 a4 u8 a6 u13
    have u22 : v135 := fromNegation (fun z => c363 u21 z u10 a7)
    have u23 : v128 := fromNegation (fun z => c691 u22 u0 z a5)
    have u24 : v141 := fromNegation (fun z => c692 u22 u0 z u2)
    have u25 : ¬ v96 := fun z => c775 a7 a4 u5 u12 u10 u13 z u19 u24 u7 u11 a0 u22
    have u26 : ¬ v87 := fun z => c202 z u22 u0
    have u27 : v53 := fromNegation (fun z => c475 a1 u1 z u25)
    have u28 : v173 := fromNegation (fun z => c774 a7 a4 a1 u26 u10 u25 u11 z u20 u23 u12 u5 u13 u8)
    have u29 : ¬ v6 := fun z => c133 z u27 u8
    have u30 : ¬ v69 := fun z => c189 z u28 u18
    have u31 : ¬ v127 := fun z => c224 z u28 u18
    have u32 : v104 := fromNegation (fun z => c310 u29 u5 z u13)
    have u33 : v61 := fromNegation (fun z => c476 a1 u19 z u31)
    have u34 : v174 := fromNegation (fun z => c630 u32 u12 u25 z)
    have u35 : v189 := fromNegation (fun z => c85 u34 z a4)
    have u36 : ¬ v132 := fun z => c177 u33 z u35
    have u37 : v86 := fromNegation (fun z => c627 a3 a0 z u36)
    have u38 : ¬ v52 := fun z => c154 z u37 u23
    have u39 : v140 := fromNegation (fun z => c334 u1 u38 u26 z)
    have u40 : ¬ v4 := fun z => c406 z u29 u38 u26
    have u41 : v88 := fromNegation (fun z => c474 a1 u1 u38 z)
    have u42 : ¬ v142 := fun z => c205 u41 z u4
    have u43 : v43 := fromNegation (fun z => c305 u40 z u10 a7)
    have u44 : v172 := fromNegation (fun z => c490 u43 u20 u30 z)
    have u45 : v217 := fromNegation (fun z => c718 u39 u42 z a7)
    exact c254 u44 u45 u11
  have c777 : v200 → v143 → v141 → v88 → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : v256 := fromNegation (fun z => c112 z u3 u1)
    have u5 : ¬ v213 := fun z => c204 a3 a2 z
    have u6 : ¬ v221 := fun z => c206 a3 a1 z
    have u7 : v229 := fromNegation (fun z => c741 u2 u0 u5 z)
    have u8 : ¬ v192 := fun z => c90 u0 z u5
    have u9 : ¬ v249 := fun z => c272 u7 z u4
    exact c743 a0 u8 u6 u9
  have c778 : v49 → (¬ v149) → v173 → v0 → (¬ v180) → (¬ v222) → (¬ v86) → v42 → v200 → v56 → (¬ v127) → (¬ v216) → (¬ v54) → v53 → (¬ v262) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u7 : v202 := fromNegation (fun z => c344 u3 a12 a15 z)
    have u8 : v106 := fromNegation (fun z => c523 a0 u3 a12 z)
    have u9 : v190 := fromNegation (fun z => c737 u4 u7 z a14)
    have u10 : v209 := fromNegation (fun z => c749 u7 z u1 a14)
    have u11 : v133 := fromNegation (fun z => c651 u8 u10 a6 z)
    have u12 : v97 := fromNegation (fun z => c655 u8 u10 z a4)
    have u13 : v109 := fromNegation (fun z => c656 u8 u10 z a11)
    have u14 : v79 := fromNegation (fun z => c43 a9 z u13)
    have u15 : ¬ v26 := fun z => c119 a3 z u14
    have u16 : ¬ v177 := fun z => c161 a13 u12 z
    have u17 : ¬ v61 := fun z => c178 z u11 u9
    have u18 : v23 := fromNegation (fun z => c476 a7 z u17 a10)
    have u19 : v81 := fromNegation (fun z => c526 a0 u15 z a5)
    have u20 : v229 := fromNegation (fun z => c727 u4 u2 u16 z)
    have u21 : ¬ v213 := fun z => c84 a2 u16 z
    have u22 : ¬ v192 := fun z => c90 u0 z u21
    have u23 : ¬ v64 := fun z => c114 a3 u18 z
    have u24 : ¬ v249 := fun z => c272 u20 z u6
    have u25 : ¬ v221 := fun z => c569 u19 z u23 a1
    exact c743 a8 u22 u25 u24
  have c779 : v49 → (¬ v103) → v143 → v20 → (¬ v222) → (¬ v262) → v135 → v200 → v102 → v0 → v173 → (¬ v127) → v74 → (¬ v149) → v42 → v56 → v53 → (¬ v216) → (¬ v180) → (¬ v86) → v226 → v128 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v256 := fromNegation (fun z => c112 z u4 u1)
    have u6 : v174 := fromNegation (fun z => c696 a6 a7 a11 z)
    have u7 : v54 := fromNegation (fun z => c778 a0 a13 a10 a9 a18 a4 a19 a14 a7 a15 a11 a17 z a16 a5 a1)
    have u8 : v55 := fromNegation (fun z => c41 u7 z a12)
    have u9 : ¬ v69 := fun z => c190 z u6 a20
    have u10 : v61 := fromNegation (fun z => c545 u7 a8 z a11)
    have u11 : v70 := fromNegation (fun z => c46 u10 z a21)
    have u12 : ¬ v24 := fun z => c116 a9 z u11
    have u13 : ¬ v7 := fun z => c136 z u10 a21
    have u14 : ¬ v177 := fun z => c174 u10 a21 z
    have u15 : ¬ v31 := fun z => c471 z a8 u12 u9
    have u16 : v229 := fromNegation (fun z => c727 u3 u2 u14 z)
    have u17 : ¬ v213 := fun z => c84 a10 u14 z
    have u18 : ¬ v192 := fun z => c90 u0 z u17
    have u19 : ¬ v249 := fun z => c272 u16 z u5
    have u20 : v221 := fromNegation (fun z => c743 a7 u18 z u19)
    have u21 : ¬ v111 := fun z => c169 u8 z u20
    have u22 : ¬ v63 := fun z => c181 z a2 u20
    have u23 : v32 := fromNegation (fun z => c530 a0 z u21 a4)
    have u24 : ¬ v1 := fun z => c414 z u23 u13 u22
    have u25 : v106 := fromNegation (fun z => c452 a3 u24 u15 z)
    have u26 : ¬ v209 := fun z => c166 u7 u25 z
    have u27 : v202 := fromNegation (fun z => c299 u24 u15 a1 z)
    exact c749 u27 u26 u1 a5
  have c780 : v20 → v49 → v0 → (¬ v103) → v135 → (¬ v262) → v102 → v173 → (¬ v180) → v74 → (¬ v149) → v42 → v56 → v200 → (¬ v216) → v53 → v226 → v128 → v141 → v252 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u8 : ¬ v222 := fun z => c256 a7 z a19
    have u9 : v143 := fromNegation (fun z => c697 a4 a13 z u8)
    have u10 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u11 : ¬ v88 := fun z => c777 a13 u9 a18 z
    have u12 : v52 := fromNegation (fun z => c474 a11 u3 z u11)
    have u13 : ¬ v86 := fun z => c154 u12 z a17
    have u14 : v127 := fromNegation (fun z => c779 a1 a3 u9 a0 u8 a5 a4 a13 a6 a2 a7 z a9 a10 a11 a12 a15 a14 a8 u13 a16 a17)
    have u15 : ¬ v213 := fun z => c222 u14 u10 z
    have u16 : ¬ v221 := fun z => c224 u14 a7 z
    have u17 : v229 := fromNegation (fun z => c741 u2 u0 u15 z)
    have u18 : ¬ v192 := fun z => c90 u0 z u15
    have u19 : ¬ v249 := fun z => c272 u17 z u7
    exact c743 a13 u18 u16 u19
  have c781 : v54 → v118 → (¬ v178) → v0 → (¬ v173) → (¬ v249) → (¬ v69) → v76 → v47 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : v24 := fromNegation (fun z => c508 a8 z a6 a4)
    have u1 : ¬ v104 := fun z => c552 a0 z a6 a4
    have u2 : v203 := fromNegation (fun z => c641 a1 u1 z a5)
    have u3 : ¬ v70 := fun z => c116 a3 u0 z
    exact c568 a7 u2 u3 a2
  have c782 : v20 → (¬ v262) → v30 → (¬ v103) → (¬ v143) → v54 → (¬ v31) → v141 → (¬ v61) → v49 → (¬ v204) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v104 := fromNegation (fun z => c529 a9 a6 z a10)
    have u2 : v63 := fromNegation (fun z => c551 a5 u1 z a4)
    have u3 : ¬ v7 := fun z => c137 z u2 a7
    have u4 : ¬ v1 := fun z => c401 z a2 u3 a8
    have u5 : v106 := fromNegation (fun z => c452 a0 u4 a6 z)
    have u6 : ¬ v209 := fun z => c166 a5 u5 z
    have u7 : v202 := fromNegation (fun z => c299 u4 a6 a3 z)
    exact c749 u7 u6 u0 a1
  have c783 : v76 → (¬ v149) → v118 → v0 → v30 → (¬ v81) → v141 → (¬ v249) → (¬ v262) → (¬ v103) → v20 → v54 → (¬ v61) → (¬ v143) → v49 → (¬ v204) → (¬ v178) → (¬ v173) → v47 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v126 := fun z => c221 z u2 u0
    have u4 : v171 := fromNegation (fun z => c725 u2 u0 z u1)
    have u5 : v69 := fromNegation (fun z => c781 a11 a2 a16 a3 a17 a7 z a0 a18)
    have u6 : v31 := fromNegation (fun z => c782 a10 a8 a4 a9 a13 a11 z a6 a12 a14 a15)
    have u7 : v79 := fromNegation (fun z => c48 u5 z u4)
    have u8 : ¬ v26 := fun z => c119 a3 z u7
    have u9 : v23 := fromNegation (fun z => c467 u6 z a12 u3)
    have u10 : ¬ v104 := fun z => c496 u6 z u8 a5
    have u11 : v203 := fromNegation (fun z => c641 a2 u10 z a7)
    have u12 : ¬ v64 := fun z => c114 a3 u9 z
    exact c567 a0 u11 u12 a1
  have c784 : v49 → v76 → v0 → (¬ v103) → (¬ v149) → v118 → (¬ v96) → v135 → v20 → (¬ v262) → (¬ v204) → (¬ v178) → v47 → v226 → v252 → v198 → v141 → v200 → v102 → v128 → v74 → v42 → v56 → (¬ v216) → (¬ v180) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u8 : ¬ v193 := fun z => c92 u0 z u4
    have u9 : v257 := fromNegation (fun z => c111 z u6 u1)
    have u10 : ¬ v208 := fun z => c251 u7 z u6
    have u11 : v53 := fromNegation (fun z => c475 a21 u3 z a6)
    have u12 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u13 : ¬ v173 := fun z => c780 a8 a0 a2 a3 a7 a9 a18 z a24 a20 a4 a21 a22 a17 a23 u11 a13 a19 a16 a14
    have u14 : ¬ v195 := fun z => c94 u8 z u10
    have u15 : v127 := fromNegation (fun z => c687 a7 a15 z u13)
    have u16 : v221 := fromNegation (fun z => c726 u5 u2 u13 z)
    have u17 : v222 := fromNegation (fun z => c728 u5 a17 u13 z)
    have u18 : ¬ v61 := fun z => c173 z u15 u12
    have u19 : ¬ v81 := fun z => c197 z u17 a14
    have u20 : ¬ v174 := fun z => c225 u15 z a13
    have u21 : ¬ v143 := fun z => c233 z u17 a14
    have u22 : ¬ v249 := fun z => c267 u16 z u9
    have u23 : v30 := fromNegation (fun z => c528 a0 z a6 u20)
    have u24 : ¬ v54 := fun z => c783 a1 a4 a5 a2 u23 u19 a16 u22 a9 a3 a8 z u18 u21 a0 a10 a11 u13 a12
    have u25 : v202 := fromNegation (fun z => c344 u3 u24 a3 z)
    have u26 : v106 := fromNegation (fun z => c523 a0 u3 u24 z)
    have u27 : v227 := fromNegation (fun z => c747 u25 u14 z a9)
    have u28 : v209 := fromNegation (fun z => c749 u25 z u1 a9)
    have u29 : ¬ v175 := fun z => c226 u15 z u27
    exact c654 u26 u28 a6 u29
  have c785 : v20 → v47 → v0 → v135 → v252 → v200 → (¬ v149) → (¬ v262) → v49 → (¬ v103) → v226 → v118 → v76 → (¬ v204) → (¬ v178) → v198 → v102 → v74 → v42 → v56 → (¬ v216) → v236 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u8 : ¬ v193 := fun z => c92 u0 z u4
    have u9 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u10 : ¬ v95 := fun z => c208 z u5 u2
    have u11 : ¬ v126 := fun z => c221 z u5 u2
    have u12 : ¬ v208 := fun z => c251 u7 z u6
    have u13 : v128 := fromNegation (fun z => c691 a3 u2 z a14)
    have u14 : v141 := fromNegation (fun z => c692 a3 u2 z u4)
    have u15 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u16 : ¬ v195 := fun z => c94 u8 z u12
    have u17 : ¬ v180 := fun z => c229 u13 z a21
    have u18 : v96 := fromNegation (fun z => c784 a8 a12 a2 a9 a6 a11 z a3 a0 a7 a13 a14 a1 a10 a4 a15 u14 a5 a16 u13 a17 a18 a19 a20 u17)
    have u19 : ¬ v10 := fun z => c138 z u18 u15
    have u20 : ¬ v53 := fun z => c160 z u18 u15
    have u21 : ¬ v213 := fun z => c209 u18 u15 z
    have u22 : ¬ v174 := fun z => c212 u18 z a10
    have u23 : v99 := fromNegation (fun z => c506 a1 u3 u20 z)
    have u24 : v127 := fromNegation (fun z => c696 a3 a5 z u22)
    have u25 : v229 := fromNegation (fun z => c741 u2 u0 u21 z)
    have u26 : ¬ v54 := fun z => c37 u20 z u10
    have u27 : ¬ v192 := fun z => c90 u0 z u21
    have u28 : ¬ v86 := fun z => c200 z u24 u15
    have u29 : ¬ v185 := fun z => c216 u23 z a4
    have u30 : ¬ v249 := fun z => c272 u25 z u9
    have u31 : v52 := fromNegation (fun z => c330 u3 z u28 u11)
    have u32 : v202 := fromNegation (fun z => c344 u3 u26 a9 z)
    have u33 : v106 := fromNegation (fun z => c523 a8 u3 u26 z)
    have u34 : v184 := fromNegation (fun z => c729 u5 a5 z u30)
    have u35 : v221 := fromNegation (fun z => c743 a5 u27 z u30)
    have u36 : v227 := fromNegation (fun z => c747 u32 u16 z a7)
    have u37 : v209 := fromNegation (fun z => c749 u32 z u1 a7)
    have u38 : ¬ v88 := fun z => c156 u31 z u14
    have u39 : ¬ v173 := fun z => c211 u18 z u35
    have u40 : v89 := fromNegation (fun z => c611 u23 u34 z a6)
    have u41 : v146 := fromNegation (fun z => c652 u33 u37 u38 z)
    have u42 : v222 := fromNegation (fun z => c728 u5 a5 u39 z)
    have u43 : v64 := fromNegation (fun z => c35 u31 z u40)
    have u44 : ¬ v23 := fun z => c114 a2 z u43
    have u45 : ¬ v63 := fun z => c183 z u41 u36
    have u46 : ¬ v143 := fun z => c233 z u42 a4
    have u47 : ¬ v41 := fun z => c503 z u44 u45 u46
    have u48 : v29 := fromNegation (fun z => c509 a1 z u38 u46)
    have u49 : ¬ v1 := fun z => c122 z u48 u40
    have u50 : v3 := fromNegation (fun z => c454 a0 z u47 u29)
    exact c13 u49 u50 u19
  have c786 : v20 → v127 → (¬ v143) → v0 → v184 → (¬ v149) → v252 → v227 → v47 → v209 → v106 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v126 := fun z => c221 z u3 u0
    have u5 : ¬ v175 := fun z => c226 a1 z a7
    have u6 : v96 := fromNegation (fun z => c654 a10 a9 z u5)
    have u7 : v171 := fromNegation (fun z => c725 u3 u0 z u2)
    have u8 : v141 := fromNegation (fun z => c69 a1 z u7)
    have u9 : ¬ v10 := fun z => c138 z u6 u7
    have u10 : ¬ v53 := fun z => c160 z u6 u7
    have u11 : ¬ v86 := fun z => c200 z a1 u7
    have u12 : v52 := fromNegation (fun z => c330 u1 z u11 u4)
    have u13 : v99 := fromNegation (fun z => c506 a8 u1 u10 z)
    have u14 : v89 := fromNegation (fun z => c611 u13 a4 z a5)
    have u15 : v64 := fromNegation (fun z => c35 u12 z u14)
    have u16 : ¬ v23 := fun z => c114 a3 z u15
    have u17 : ¬ v88 := fun z => c156 u12 z u8
    have u18 : ¬ v185 := fun z => c216 u13 z a6
    have u19 : v29 := fromNegation (fun z => c509 a8 z u17 a2)
    have u20 : v146 := fromNegation (fun z => c652 a10 a9 u17 z)
    have u21 : ¬ v1 := fun z => c122 z u19 u14
    have u22 : ¬ v63 := fun z => c183 z u20 a7
    have u23 : ¬ v41 := fun z => c503 z u16 u22 a2
    have u24 : ¬ v3 := fun z => c13 u21 z u9
    exact c454 a0 u24 u23 u18
  have c787 : v20 → v227 → (¬ v53) → (¬ v127) → v35 → v209 → (¬ v6) → v42 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v95 := fun z => c208 z u2 u0
    have u4 : ¬ v2 := fun z => c402 z a4 a6 a2
    have u5 : ¬ v36 := fun z => c468 z u1 a2 u3
    have u6 : v96 := fromNegation (fun z => c475 a7 u1 a2 z)
    have u7 : ¬ v175 := fun z => c213 u6 z a1
    have u8 : v138 := fromNegation (fun z => c453 a0 u4 u5 z)
    exact c709 u8 a5 a3 u7
  have c788 : v20 → v47 → (¬ v54) → v0 → (¬ v216) → (¬ v173) → (¬ v135) → (¬ v143) → v55 → v236 → v154 → (¬ v249) → (¬ v178) → v76 → v42 → v116 → v184 → (¬ v149) → v252 → (¬ v262) → v49 → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : ¬ v31 := fun z => c23 u3 z a2
    have u8 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u9 : ¬ v193 := fun z => c92 u0 z u4
    have u10 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u11 : ¬ v207 := fun z => c250 u8 z u10
    have u12 : ¬ v208 := fun z => c251 u8 z u6
    have u13 : v202 := fromNegation (fun z => c344 u3 a2 a21 z)
    have u14 : v106 := fromNegation (fun z => c523 a20 u3 a2 z)
    have u15 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u16 : ¬ v204 := fun z => c745 z a18 u0 a4
    have u17 : v209 := fromNegation (fun z => c749 u13 z u1 a19)
    have u18 : ¬ v195 := fun z => c94 u9 z u12
    have u19 : v104 := fromNegation (fun z => c345 u3 a2 z u16)
    have u20 : v109 := fromNegation (fun z => c656 u14 u17 z a4)
    have u21 : v227 := fromNegation (fun z => c747 u13 u18 z a19)
    have u22 : ¬ v127 := fun z => c786 a0 z a7 a3 a16 a17 a18 u21 a1 u17 u14
    have u23 : ¬ v6 := fun z => c135 z a8 u20
    have u24 : v35 := fromNegation (fun z => c510 a1 z u22 a5)
    have u25 : v86 := fromNegation (fun z => c606 u19 z u22 a5)
    have u26 : v53 := fromNegation (fun z => c787 a0 u21 z u22 u24 u17 u23 a14)
    have u27 : ¬ v96 := fun z => c160 u26 z u15
    have u28 : v175 := fromNegation (fun z => c654 u14 u17 u27 z)
    have u29 : ¬ v69 := fun z => c191 z u28 u21
    have u30 : v24 := fromNegation (fun z => c508 a1 z u29 a5)
    have u31 : ¬ v70 := fun z => c116 a3 u30 z
    have u32 : ¬ v112 := fun z => c561 a8 z u31 a12
    have u33 : ¬ v203 := fun z => c568 a13 z u31 a12
    have u34 : v225 := fromNegation (fun z => c658 u14 u17 u32 z)
    have u35 : v136 := fromNegation (fun z => c706 a10 z u33 a11)
    have u36 : ¬ v97 := fun z => c38 u26 u31 z
    have u37 : ¬ v144 := fun z => c235 z u34 u6
    have u38 : ¬ v87 := fun z => c599 z u35 u27 a5
    have u39 : v180 := fromNegation (fun z => c655 u14 u17 u36 z)
    have u40 : v138 := fromNegation (fun z => c52 u38 u14 z)
    have u41 : ¬ v128 := fun z => c229 z u39 a9
    have u42 : v52 := fromNegation (fun z => c331 u3 z u38 a6)
    have u43 : v61 := fromNegation (fun z => c546 a8 u20 z u41)
    have u44 : v141 := fromNegation (fun z => c710 u40 u17 z a4)
    have u45 : ¬ v23 := fun z => c113 a3 z u43
    have u46 : ¬ v88 := fun z => c156 u42 z u44
    have u47 : v29 := fromNegation (fun z => c509 a1 z u46 a7)
    have u48 : v146 := fromNegation (fun z => c652 u14 u17 u46 z)
    have u49 : ¬ v1 := fun z => c121 z u47 u25
    have u50 : ¬ v63 := fun z => c183 z u48 u21
    have u51 : ¬ v45 := fun z => c512 z u45 u50 u37
    have u52 : ¬ v4 := fun z => c14 u49 z u7
    exact c455 a0 u52 u51 u11
  have c789 : (¬ v202) → (¬ v103) → v118 → (¬ v26) → (¬ v81) → (¬ v249) → v86 → (¬ v178) → (¬ v135) → (¬ v204) → v134 → (¬ v6) → (¬ v90) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v156 := fun z => c73 a8 z a0
    have u1 : v52 := fromNegation (fun z => c309 a11 z a12 u0)
    have u2 : ¬ v128 := fun z => c154 u1 a6 z
    have u3 : ¬ v87 := fun z => c155 u1 z a10
    have u4 : v29 := fromNegation (fun z => c356 z u3 a8 a0)
    have u5 : v136 := fromNegation (fun z => c639 a2 u3 z a9)
    have u6 : ¬ v203 := fun z => c693 u5 z u2 a7
    have u7 : ¬ v1 := fun z => c121 z u4 a6
    have u8 : v31 := fromNegation (fun z => c299 u7 z a1 a0)
    have u9 : ¬ v104 := fun z => c496 u8 z a3 a4
    exact c641 a2 u9 u6 a5
  have c790 : v20 → (¬ v81) → v118 → v52 → (¬ v249) → (¬ v26) → v86 → (¬ v106) → (¬ v178) → v49 → (¬ v138) → (¬ v204) → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v128 := fun z => c154 a3 a6 z
    have u1 : ¬ v87 := fun z => c155 a3 z a12
    have u2 : v29 := fromNegation (fun z => c527 a9 z u1 a10)
    have u3 : v136 := fromNegation (fun z => c639 a2 u1 z a11)
    have u4 : ¬ v203 := fun z => c693 u3 z u0 a8
    have u5 : ¬ v1 := fun z => c121 z u2 a6
    have u6 : v31 := fromNegation (fun z => c452 a0 u5 z a7)
    have u7 : ¬ v104 := fun z => c496 u6 z a5 a1
    exact c641 a2 u7 u4 a4
  have c791 : v49 → v20 → (¬ v262) → (¬ v26) → (¬ v204) → v69 → (¬ v6) → (¬ v96) → (¬ v90) → v118 → (¬ v249) → (¬ v178) → (¬ v81) → v134 → v54 → (¬ v127) → (¬ v103) → (¬ v135) → v116 → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u8 : ¬ v193 := fun z => c92 u0 z u4
    have u9 : ¬ v208 := fun z => c251 u7 z u6
    have u10 : v86 := fromNegation (fun z => c609 a18 z a15 a19)
    have u11 : v202 := fromNegation (fun z => c789 z a16 a9 a3 a12 a10 u10 a11 a17 a4 a13 a6 a8)
    have u12 : ¬ v195 := fun z => c94 u8 z u9
    have u13 : v227 := fromNegation (fun z => c747 u11 u12 z a2)
    have u14 : v209 := fromNegation (fun z => c749 u11 z u1 a2)
    have u15 : ¬ v106 := fun z => c166 a14 z u14
    have u16 : ¬ v175 := fun z => c191 a5 z u13
    have u17 : ¬ v138 := fun z => c709 z u14 a15 u16
    have u18 : ¬ v52 := fun z => c790 a1 a12 a9 z a10 a3 u10 u15 a11 a0 u17 a4 a13
    have u19 : v156 := fromNegation (fun z => c309 a6 u18 a8 z)
    have u20 : v93 := fromNegation (fun z => c522 a0 u3 u18 z)
    have u21 : ¬ v163 := fun z => c646 u20 z a7 u16
    exact c721 u19 u21 u1 a2
  have c792 : v76 → (¬ v149) → v118 → v0 → (¬ v204) → (¬ v262) → (¬ v103) → v20 → v49 → (¬ v173) → (¬ v178) → v47 → v134 → (¬ v135) → v116 → v152 → v226 → v102 → (¬ v216) → v236 → v154 → v42 → v252 → v200 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v257 := fromNegation (fun z => c111 z u5 u0)
    have u7 : ¬ v95 := fun z => c208 z u4 u1
    have u8 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u9 : v221 := fromNegation (fun z => c726 u4 u1 a9 z)
    have u10 : v222 := fromNegation (fun z => c728 u4 a23 a9 z)
    have u11 : ¬ v81 := fun z => c197 z u10 a22
    have u12 : ¬ v111 := fun z => c218 z u10 a22
    have u13 : ¬ v143 := fun z => c233 z u10 a22
    have u14 : ¬ v249 := fun z => c267 u9 z u6
    have u15 : v55 := fromNegation (fun z => c507 a11 u2 z u12)
    have u16 : v184 := fromNegation (fun z => c729 u4 a23 z u14)
    have u17 : v54 := fromNegation (fun z => c788 a7 a11 z a3 a18 a9 a13 u13 u15 a19 a20 u14 a10 a0 a21 a14 u16 a1 a22 a5 a8 a6)
    have u18 : v53 := fromNegation (fun z => c37 z u17 u7)
    have u19 : ¬ v6 := fun z => c134 z u17 a17
    have u20 : ¬ v96 := fun z => c160 u18 z u8
    have u21 : ¬ v90 := fun z => c600 z a15 u20 a9
    have u22 : v69 := fromNegation (fun z => c781 u17 a2 a10 a3 a9 u14 z a0 a11)
    have u23 : v79 := fromNegation (fun z => c48 u22 z u8)
    have u24 : ¬ v26 := fun z => c119 a3 z u23
    have u25 : ¬ v174 := fun z => c190 u22 z a16
    have u26 : v30 := fromNegation (fun z => c528 a8 z u20 u25)
    have u27 : v127 := fromNegation (fun z => c791 a8 a7 a5 u24 a4 u22 u19 u20 u21 a2 u14 a10 u11 a12 u17 z a6 a13 a14 a9)
    have u28 : v141 := fromNegation (fun z => c69 u27 z u8)
    have u29 : ¬ v61 := fun z => c173 z u27 u8
    exact c783 a0 a1 a2 a3 u26 u11 u28 u14 a5 a6 a7 u17 u29 u13 a8 a4 a10 a9 a11
  have c793 : v200 → (¬ v249) → v127 → v173 → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v221 := fun z => c224 a2 a3 z
    have u5 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u6 : v192 := fromNegation (fun z => c743 a0 z u4 a1)
    have u7 : v213 := fromNegation (fun z => c90 u0 u6 z)
    exact c222 a2 u5 u7
  have c794 : v20 → v49 → v0 → (¬ v103) → v52 → v128 → v54 → v102 → v55 → v173 → v200 → (¬ v249) → v118 → (¬ v222) → (¬ v262) → v61 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v23 := fun z => c113 a2 z a15
    have u6 : ¬ v7 := fun z => c136 z a15 a5
    have u7 : ¬ v177 := fun z => c174 a15 a5 z
    have u8 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u9 : v141 := fromNegation (fun z => c68 a5 z u8)
    have u10 : ¬ v213 := fun z => c84 a9 u7 z
    have u11 : ¬ v192 := fun z => c90 u0 z u10
    have u12 : ¬ v88 := fun z => c156 a4 z u9
    have u13 : v143 := fromNegation (fun z => c640 a12 u12 z a13)
    have u14 : v221 := fromNegation (fun z => c743 a10 u11 z a11)
    have u15 : ¬ v111 := fun z => c169 a8 z u14
    have u16 : ¬ v63 := fun z => c181 z u13 u14
    have u17 : ¬ v31 := fun z => c470 z a7 u5 u16
    have u18 : v32 := fromNegation (fun z => c530 a1 z u15 a13)
    have u19 : ¬ v1 := fun z => c414 z u18 u6 u16
    have u20 : v106 := fromNegation (fun z => c452 a0 u19 u17 z)
    have u21 : ¬ v209 := fun z => c166 a6 u20 z
    have u22 : v202 := fromNegation (fun z => c299 u19 u17 a3 z)
    exact c749 u22 u21 u1 a14
  have c795 : (¬ v103) → v102 → (¬ v209) → v0 → (¬ v69) → (¬ v178) → (¬ v1) → v54 → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : v167 := fromNegation (fun z => c83 u2 z u1)
    have u5 : v256 := fromNegation (fun z => c112 z u3 u0)
    have u6 : ¬ v207 := fun z => c250 u4 z u5
    have u7 : v106 := fromNegation (fun z => c384 z a2 u0 a8)
    have u8 : ¬ v202 := fun z => c749 z a2 u0 a8
    have u9 : v105 := fromNegation (fun z => c62 z u7 u6)
    have u10 : v31 := fromNegation (fun z => c299 a6 z a0 u8)
    have u11 : v24 := fromNegation (fun z => c471 u10 a1 z a4)
    have u12 : v70 := fromNegation (fun z => c560 a7 u9 z a5)
    exact c116 a3 u11 u12
  have c796 : v49 → v143 → (¬ v247) → (¬ v178) → v0 → v86 → (¬ v23) → v117 → (¬ v216) → v54 → v102 → v20 → (¬ v6) → (¬ v103) → (¬ v262) → (¬ v249) → v48 → (¬ v149) → v52 → v200 → (¬ v87) → (¬ v128) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v167 := fromNegation (fun z => c83 u3 z u1)
    have u6 : ¬ v208 := fun z => c251 u5 z u4
    have u7 : ¬ v221 := fun z => c694 a1 z a21 a3
    have u8 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u9 : v192 := fromNegation (fun z => c743 a19 z u7 a15)
    have u10 : v213 := fromNegation (fun z => c90 u0 u9 z)
    have u11 : ¬ v69 := fun z => c188 z u8 u10
    have u12 : v148 := fromNegation (fun z => c76 a1 z u10)
    have u13 : ¬ v89 := fun z => c157 a18 z u12
    have u14 : v29 := fromNegation (fun z => c515 a16 z u13 a17)
    have u15 : ¬ v1 := fun z => c121 z u14 a5
    have u16 : v209 := fromNegation (fun z => c795 a13 a10 z a4 u11 a3 u15 a9 a14)
    have u17 : ¬ v106 := fun z => c166 a9 z u16
    have u18 : v31 := fromNegation (fun z => c452 a11 u15 z u17)
    have u19 : v63 := fromNegation (fun z => c470 u18 a10 a6 z)
    have u20 : v24 := fromNegation (fun z => c471 u18 a10 z u11)
    have u21 : ¬ v70 := fun z => c116 a4 u20 z
    have u22 : ¬ v141 := fun z => c180 u19 z u10
    have u23 : ¬ v57 := fun z => c562 z a7 u21 a3
    have u24 : ¬ v138 := fun z => c710 z u16 u22 a8
    have u25 : v119 := fromNegation (fun z => c311 a12 u23 z a2)
    have u26 : v62 := fromNegation (fun z => c524 a0 a6 z u24)
    have u27 : ¬ v137 := fun z => c563 u26 z u21 a3
    exact c659 u25 a20 u27 u6
  have c797 : v62 → v117 → (¬ v247) → (¬ v70) → (¬ v6) → (¬ v178) → (¬ v87) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : v165 := fromNegation (fun z => c7 z)
    have u2 : v258 := fromNegation (fun z => c8 z)
    have u3 : v167 := fromNegation (fun z => c83 u1 z u0)
    have u4 : ¬ v208 := fun z => c251 u3 z u2
    have u5 : ¬ v57 := fun z => c562 z a1 a3 a5
    have u6 : ¬ v137 := fun z => c563 a0 z a3 a5
    have u7 : ¬ v119 := fun z => c659 z a6 u6 u4
    exact c311 a4 u5 u7 a2
  have c798 : v200 → v69 → (¬ v249) → v173 → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v221 := fun z => c189 a1 a3 z
    have u5 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u6 : v192 := fromNegation (fun z => c743 a0 z u4 a2)
    have u7 : v213 := fromNegation (fun z => c90 u0 u6 z)
    exact c188 a1 u5 u7
  have c799 : (¬ v138) → v117 → (¬ v69) → (¬ v87) → (¬ v247) → v0 → (¬ v6) → (¬ v178) → v88 → v49 → (¬ v23) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : v62 := fromNegation (fun z => c524 a9 a10 z a0)
    have u1 : v29 := fromNegation (fun z => c527 a9 z a3 a0)
    have u2 : v70 := fromNegation (fun z => c797 u0 a1 a4 z a6 a7 a3)
    have u3 : ¬ v24 := fun z => c116 a5 z u2
    exact c469 u1 a8 u3 a2
  have c800 : (¬ v103) → v0 → (¬ v247) → (¬ v69) → v52 → (¬ v178) → (¬ v135) → v102 → (¬ v262) → (¬ v216) → (¬ v6) → (¬ v249) → v117 → v49 → v54 → v118 → (¬ v222) → v20 → v48 → (¬ v149) → v200 → (¬ v23) → v55 → v173 → v61 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v87 := fun z => c155 a4 z a25
    have u2 : ¬ v128 := fun z => c794 a17 a13 a1 a0 a4 z a14 a7 a22 a23 a20 a11 a15 a16 a8 a24
    have u3 : v86 := fromNegation (fun z => c615 a12 z u2 a5)
    have u4 : ¬ v143 := fun z => c796 a13 z a2 a5 a1 u3 a21 a12 a9 a14 a7 a17 a10 a0 a8 a11 a18 a19 a4 a20 u1 u2
    have u5 : v88 := fromNegation (fun z => c640 a15 z u4 a16)
    have u6 : v138 := fromNegation (fun z => c799 z a12 a3 u1 a2 a1 a10 a5 u5 a13 a21)
    have u7 : ¬ v141 := fun z => c156 a4 u5 z
    have u8 : ¬ v209 := fun z => c710 u6 z u7 a9
    have u9 : ¬ v202 := fun z => c749 z u8 u0 a8
    have u10 : v1 := fromNegation (fun z => c795 a0 a7 u8 a1 a3 a5 z a14 a8)
    have u11 : ¬ v29 := fun z => c121 u10 z u3
    exact c356 u11 u1 a6 u9
  have c801 : v20 → v200 → v0 → (¬ v209) → v49 → v87 → (¬ v135) → v134 → v173 → v226 → (¬ v262) → v154 → v88 → v42 → v252 → v235 → (¬ v6) → (¬ v52) → v54 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v95 := fun z => c208 z u3 u1
    have u5 : ¬ v241 := fun z => c245 u3 u1 z
    have u6 : ¬ v222 := fun z => c256 a8 z a14
    have u7 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u8 : ¬ v202 := fun z => c749 z a3 u0 a10
    have u9 : v53 := fromNegation (fun z => c37 z a18 u4)
    have u10 : ¬ v156 := fun z => c73 a6 z u8
    have u11 : v153 := fromNegation (fun z => c79 z a11 u5)
    have u12 : ¬ v96 := fun z => c160 u9 z u7
    have u13 : v90 := fromNegation (fun z => c309 a16 a17 z u10)
    have u14 : v97 := fromNegation (fun z => c610 u13 u11 z a19)
    have u15 : v111 := fromNegation (fun z => c620 u13 a11 z u6)
    exact c770 a0 a4 a10 a2 a6 u6 u13 u12 a5 a1 a7 u14 a8 a9 a12 a11 u15 a13
  have c802 : v20 → v200 → v0 → v173 → v49 → v87 → (¬ v135) → v134 → v90 → v226 → (¬ v262) → v154 → v88 → v42 → v252 → v153 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have u0 : v97 := fromNegation (fun z => c610 a8 a15 z a16)
    exact c771 a0 a1 a10 a2 a3 a4 a8 a6 a7 u0 a9 a5 a11 a12 a13 a14
  have c803 : v20 → v49 → v0 → v102 → (¬ v222) → (¬ v69) → v54 → (¬ v178) → v200 → (¬ v249) → v56 → (¬ v216) → (¬ v262) → v173 → (¬ v135) → v134 → v226 → v154 → v42 → v252 → v153 → v235 → (¬ v103) → (¬ v247) → v117 → v118 → v48 → (¬ v149) → (¬ v127) → v74 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v55 := fromNegation (fun z => c41 a6 z a29)
    have u4 : ¬ v6 := fun z => c134 z a6 a3
    have u5 : v61 := fromNegation (fun z => c545 a6 a3 z a28)
    have u6 : ¬ v23 := fun z => c113 a2 z u5
    have u7 : ¬ v52 := fun z => c800 a22 a2 a23 a5 z a7 a14 a3 a12 a11 u4 a9 a24 a1 a6 a25 a4 a0 a26 a27 a8 u6 u3 a13 u5 a15
    have u8 : v87 := fromNegation (fun z => c331 u2 u7 z a14)
    have u9 : v88 := fromNegation (fun z => c474 a18 u2 u7 z)
    have u10 : v93 := fromNegation (fun z => c522 a1 u2 u7 z)
    have u11 : v209 := fromNegation (fun z => c801 a0 a8 a2 z a1 u8 a14 a15 a13 a16 a12 a17 u9 a18 a19 a21 u4 u7 a6 a7)
    have u12 : ¬ v90 := fun z => c802 a0 a8 a2 a13 a1 u8 a14 a15 z a16 a12 a17 u9 a18 a19 a20 a7
    have u13 : ¬ v106 := fun z => c166 a6 z u11
    have u14 : v156 := fromNegation (fun z => c309 u4 u7 u12 z)
    have u15 : v163 := fromNegation (fun z => c721 u14 z u1 a12)
    have u16 : v109 := fromNegation (fun z => c647 u10 u15 z a11)
    have u17 : v79 := fromNegation (fun z => c43 a10 z u16)
    have u18 : ¬ v26 := fun z => c119 a2 z u17
    have u19 : ¬ v213 := fun z => c167 u3 u16 z
    have u20 : v81 := fromNegation (fun z => c526 a1 u18 z a4)
    have u21 : ¬ v192 := fun z => c90 u0 z u19
    have u22 : v221 := fromNegation (fun z => c743 a8 u21 z a9)
    have u23 : ¬ v111 := fun z => c169 u3 z u22
    have u24 : v32 := fromNegation (fun z => c530 a1 z u23 a4)
    have u25 : v70 := fromNegation (fun z => c570 u20 u22 z a7)
    have u26 : ¬ v24 := fun z => c116 a2 z u25
    have u27 : ¬ v1 := fun z => c127 z u24 u16
    have u28 : v31 := fromNegation (fun z => c452 a0 u27 z u13)
    exact c471 u28 a3 u26 a5
  have c804 : v200 → v81 → v0 → (¬ v69) → (¬ v178) → (¬ v249) → v36 → v134 → v109 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v55 := fromNegation (fun z => c472 a6 a7 u1 z)
    have u3 : v24 := fromNegation (fun z => c473 a6 a7 z a3)
    have u4 : ¬ v70 := fun z => c116 a2 u3 z
    have u5 : ¬ v213 := fun z => c167 u2 a8 z
    have u6 : ¬ v221 := fun z => c570 a1 z u4 a4
    have u7 : v192 := fromNegation (fun z => c743 a0 z u6 a5)
    exact c90 u0 u7 u5
  have c805 : v213 → v97 → v42 → v173 → False := fun a0 a1 a2 a3 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v177 := fromNegation (fun z => c84 a3 z a0)
    have u5 : ¬ v53 := fun z => c161 z a1 u4
    have u6 : v96 := fromNegation (fun z => c475 a2 u1 u5 z)
    have u7 : v171 := fromNegation (fun z => c725 u3 u0 z u2)
    exact c209 u6 u7 a0
  have c806 : v200 → v42 → v106 → (¬ v52) → (¬ v249) → v209 → v49 → v173 → (¬ v222) → v109 → v236 → v137 → (¬ v178) → v134 → v20 → (¬ v36) → (¬ v135) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v29 := fun z => c21 u1 z a3
    have u3 : ¬ v23 := fun z => c22 u1 z u2
    have u4 : v87 := fromNegation (fun z => c331 u1 a3 z a16)
    have u5 : ¬ v138 := fun z => c203 u4 z a5
    have u6 : v2 := fromNegation (fun z => c453 a14 z a15 u5)
    have u7 : v62 := fromNegation (fun z => c524 a6 u3 z u5)
    have u8 : v70 := fromNegation (fun z => c563 u7 a11 z a12)
    have u9 : v1 := fromNegation (fun z => c12 z u6 u2)
    have u10 : v63 := fromNegation (fun z => c47 u7 z a13)
    have u11 : ¬ v32 := fun z => c127 u9 z a9
    have u12 : ¬ v180 := fun z => c195 u8 z a10
    have u13 : v111 := fromNegation (fun z => c530 a6 u11 z a8)
    have u14 : v97 := fromNegation (fun z => c655 a2 a5 z u12)
    have u15 : ¬ v213 := fun z => c805 z u14 a1 a7
    have u16 : ¬ v192 := fun z => c90 u0 z u15
    have u17 : v221 := fromNegation (fun z => c743 a0 u16 z a4)
    have u18 : ¬ v55 := fun z => c169 z u13 u17
    have u19 : ¬ v143 := fun z => c181 u10 z u17
    have u20 : ¬ v96 := fun z => c211 z a7 u17
    have u21 : v53 := fromNegation (fun z => c475 a1 u1 z u20)
    have u22 : v37 := fromNegation (fun z => c532 a6 z u19 a8)
    have u23 : ¬ v6 := fun z => c133 z u21 u14
    exact c415 u6 u22 u23 u18
  have c807 : v49 → v200 → v173 → v128 → v52 → (¬ v222) → v42 → v0 → v56 → (¬ v149) → (¬ v216) → (¬ v127) → v53 → (¬ v262) → (¬ v103) → (¬ v54) → v236 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have u0 : ¬ v86 := fun z => c154 a4 z a3
    have u1 : ¬ v180 := fun z => c229 a3 z a16
    exact c778 a0 a9 a2 a7 u1 a5 u0 a6 a1 a8 a11 a10 a15 a12 a13 a14
  have c808 : v20 → v48 → v0 → v173 → (¬ v222) → (¬ v149) → v236 → v200 → v117 → v49 → (¬ v178) → (¬ v249) → v42 → v56 → (¬ v216) → (¬ v262) → (¬ v103) → v118 → v134 → (¬ v135) → v102 → v226 → v154 → v252 → v153 → v235 → (¬ v247) → v74 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u8 : ¬ v193 := fun z => c92 u0 z u4
    have u9 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u10 : ¬ v207 := fun z => c250 u7 z u9
    have u11 : ¬ v208 := fun z => c251 u7 z u6
    have u12 : ¬ v127 := fun z => c793 a7 a11 z a3
    have u13 : ¬ v69 := fun z => c798 a7 z a11 a3
    have u14 : ¬ v54 := fun z => c803 a0 a9 a2 a20 a4 u13 z a10 a7 a11 a13 a14 a15 a3 a19 a18 a21 a22 a12 a23 a24 a25 a16 a26 a8 a17 a1 a5 u12 a27
    have u15 : ¬ v195 := fun z => c94 u8 z u11
    have u16 : v202 := fromNegation (fun z => c344 u3 u14 a16 z)
    have u17 : v106 := fromNegation (fun z => c523 a9 u3 u14 z)
    have u18 : v227 := fromNegation (fun z => c747 u16 u15 z a15)
    have u19 : v209 := fromNegation (fun z => c749 u16 z u1 a15)
    have u20 : v109 := fromNegation (fun z => c656 u17 u19 z a14)
    have u21 : v79 := fromNegation (fun z => c43 a13 z u20)
    have u22 : ¬ v26 := fun z => c119 a2 z u21
    have u23 : v81 := fromNegation (fun z => c526 a9 u22 z a4)
    have u24 : ¬ v36 := fun z => c804 a7 u23 a2 u13 a10 a11 z a18 u20
    have u25 : v137 := fromNegation (fun z => c531 a9 u24 z u10)
    have u26 : v52 := fromNegation (fun z => c806 a7 a12 u17 z a11 u19 a9 a3 a4 u20 a6 u25 a10 a18 a0 u24 a19)
    have u27 : ¬ v87 := fun z => c155 u26 z a18
    have u28 : v138 := fromNegation (fun z => c52 u27 u17 z)
    have u29 : v175 := fromNegation (fun z => c709 u28 u19 u12 z)
    have u30 : v141 := fromNegation (fun z => c710 u28 u19 z a14)
    have u31 : ¬ v88 := fun z => c156 u26 z u30
    have u32 : ¬ v96 := fun z => c213 z u29 u18
    have u33 : v53 := fromNegation (fun z => c475 a12 u3 z u32)
    have u34 : v143 := fromNegation (fun z => c636 u17 u31 z a4)
    have u35 : ¬ v128 := fun z => c807 a9 a7 a3 z u26 a4 a12 a2 a13 a5 a14 u12 u33 a15 a16 u14 a6
    have u36 : v86 := fromNegation (fun z => c615 a8 z u35 a10)
    have u37 : ¬ v221 := fun z => c694 u34 z u35 a10
    have u38 : v192 := fromNegation (fun z => c743 a7 z u37 a11)
    have u39 : v213 := fromNegation (fun z => c90 u0 u38 z)
    have u40 : v148 := fromNegation (fun z => c76 u34 z u39)
    have u41 : ¬ v89 := fun z => c157 u26 z u40
    have u42 : v29 := fromNegation (fun z => c515 a1 z u41 a5)
    have u43 : v151 := fromNegation (fun z => c653 u17 u19 u41 z)
    have u44 : ¬ v1 := fun z => c121 z u42 u36
    have u45 : ¬ v64 := fun z => c186 z u43 a6
    have u46 : v23 := fromNegation (fun z => c514 a1 z u45 a5)
    have u47 : ¬ v6 := fun z => c10 u44 z u3
    have u48 : ¬ v8 := fun z => c16 u47 z u14
    have u49 : ¬ v61 := fun z => c113 a2 u46 z
    have u50 : v77 := fromNegation (fun z => c456 a0 u48 z u10)
    exact c571 u50 u49 u35 a10
  have c809 : v20 → (¬ v178) → (¬ v54) → v0 → (¬ v128) → (¬ v89) → v48 → (¬ v149) → v236 → v86 → v106 → v209 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v167 := fromNegation (fun z => c83 u3 z u1)
    have u6 : v256 := fromNegation (fun z => c112 z u4 u0)
    have u7 : ¬ v207 := fun z => c250 u5 z u6
    have u8 : v29 := fromNegation (fun z => c515 a6 z a5 a7)
    have u9 : v151 := fromNegation (fun z => c653 a10 a11 a5 z)
    have u10 : ¬ v1 := fun z => c121 z u8 a9
    have u11 : ¬ v64 := fun z => c186 z u9 a8
    have u12 : v23 := fromNegation (fun z => c514 a6 z u11 a7)
    have u13 : ¬ v6 := fun z => c10 u10 z u2
    have u14 : ¬ v8 := fun z => c16 u13 z a2
    have u15 : ¬ v61 := fun z => c113 a3 u12 z
    have u16 : v77 := fromNegation (fun z => c456 a0 u14 z u7)
    exact c571 u16 u15 a4 a1
  have c810 : (¬ v223) → v209 → v106 → v52 → v213 → v89 → v134 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v87 := fun z => c155 a3 z a6
    have u1 : ¬ v148 := fun z => c157 a3 a5 z
    have u2 : v138 := fromNegation (fun z => c52 u0 a2 z)
    have u3 : ¬ v143 := fun z => c76 z u1 a4
    exact c711 u2 a1 u3 a0
  have c811 : v49 → (¬ v135) → (¬ v54) → v213 → v134 → (¬ v178) → v20 → v0 → v48 → (¬ v149) → v236 → (¬ v262) → (¬ v222) → v117 → v76 → v56 → (¬ v216) → (¬ v97) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : ¬ v31 := fun z => c23 u3 z a2
    have u8 : ¬ v43 := fun z => c25 u7 z a18
    have u9 : v200 := fromNegation (fun z => c29 u8 a0 z)
    have u10 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u11 : ¬ v196 := fun z => c91 u0 z u4
    have u12 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u13 : ¬ v207 := fun z => c250 u10 z u12
    have u14 : ¬ v208 := fun z => c251 u10 z u6
    have u15 : v202 := fromNegation (fun z => c344 u3 a2 a18 z)
    have u16 : v106 := fromNegation (fun z => c523 a0 u3 a2 z)
    have u17 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u18 : v209 := fromNegation (fun z => c749 u15 z u1 a11)
    have u19 : ¬ v197 := fun z => c95 u11 z u13
    have u20 : v235 := fromNegation (fun z => c396 u19 z u1 a11)
    have u21 : v180 := fromNegation (fun z => c655 u16 u18 a17 z)
    have u22 : v109 := fromNegation (fun z => c656 u16 u18 z a16)
    have u23 : v79 := fromNegation (fun z => c43 a15 z u22)
    have u24 : ¬ v26 := fun z => c119 a7 z u23
    have u25 : ¬ v55 := fun z => c167 z u22 a3
    have u26 : ¬ v70 := fun z => c195 z u21 a10
    have u27 : ¬ v128 := fun z => c229 z u21 a10
    have u28 : ¬ v215 := fun z => c252 u17 z u20
    have u29 : ¬ v36 := fun z => c472 z a4 u3 u25
    have u30 : v81 := fromNegation (fun z => c526 a0 u24 z a12)
    have u31 : v137 := fromNegation (fun z => c531 a0 u29 z u13)
    have u32 : v42 := fromNegation (fun z => c533 a0 z u0 u28)
    have u33 : ¬ v62 := fun z => c563 z u31 u26 a5
    have u34 : ¬ v203 := fun z => c568 a14 z u26 a5
    have u35 : v86 := fromNegation (fun z => c615 a13 z u27 a5)
    have u36 : v89 := fromNegation (fun z => c809 a6 a5 a2 a7 u27 z a8 a9 a10 u35 u16 u18)
    have u37 : ¬ v205 := fun z => c99 u34 z u14
    have u38 : v255 := fromNegation (fun z => c748 u15 u37 z a11)
    have u39 : ¬ v223 := fun z => c198 u30 z u38
    have u40 : ¬ v52 := fun z => c810 u39 u18 u16 z a3 u36 a4
    have u41 : ¬ v29 := fun z => c21 u3 z u40
    have u42 : ¬ v23 := fun z => c22 u3 z u41
    have u43 : v88 := fromNegation (fun z => c474 u32 u3 u40 z)
    have u44 : v138 := fromNegation (fun z => c524 a0 u42 u33 z)
    have u45 : v141 := fromNegation (fun z => c710 u44 u18 z a16)
    have u46 : v143 := fromNegation (fun z => c711 u44 u18 z u39)
    exact c777 u9 u46 u45 u43
  have c812 : v49 → (¬ v262) → (¬ v6) → (¬ v216) → (¬ v109) → (¬ v90) → (¬ v52) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v156 := fromNegation (fun z => c309 a2 a6 a5 z)
    have u3 : v93 := fromNegation (fun z => c522 a0 u1 a6 z)
    have u4 : ¬ v163 := fun z => c647 u3 z a4 a3
    exact c721 u2 u4 u0 a1
  have c813 : v49 → v117 → v0 → (¬ v87) → (¬ v247) → (¬ v6) → (¬ v178) → v209 → (¬ v23) → (¬ v216) → v31 → v213 → v102 → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : v63 := fromNegation (fun z => c470 a10 a12 a8 z)
    have u1 : v24 := fromNegation (fun z => c471 a10 a12 z a13)
    have u2 : ¬ v70 := fun z => c116 a2 u1 z
    have u3 : ¬ v141 := fun z => c180 u0 z a11
    have u4 : ¬ v138 := fun z => c710 z a7 u3 a9
    have u5 : ¬ v62 := fun z => c797 z a1 a4 u2 a5 a6 a3
    exact c524 a0 a8 u5 u4
  have c814 : v49 → v48 → v54 → (¬ v216) → v209 → v52 → v213 → (¬ v87) → (¬ v149) → (¬ v23) → v20 → (¬ v204) → v86 → (¬ v247) → (¬ v6) → (¬ v178) → v117 → v0 → v102 → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : v165 := fromNegation (fun z => c7 z)
    have u2 : ¬ v103 := fun z => c165 a2 z u0
    have u3 : ¬ v106 := fun z => c166 a2 z a4
    have u4 : ¬ v31 := fun z => c813 a0 a16 a17 a7 a13 a14 a15 a4 a9 a3 z a6 a18 a19
    have u5 : ¬ v43 := fun z => c25 u4 z u2
    have u6 : v200 := fromNegation (fun z => c29 u5 a0 z)
    have u7 : v198 := fromNegation (fun z => c97 z u6 a11)
    have u8 : ¬ v238 := fun z => c243 u1 u7 z
    have u9 : v1 := fromNegation (fun z => c452 a10 z u4 u3)
    have u10 : v47 := fromNegation (fun z => c32 z a0 u8)
    have u11 : ¬ v29 := fun z => c121 u9 z a12
    have u12 : v89 := fromNegation (fun z => c515 a1 u11 z a8)
    have u13 : v138 := fromNegation (fun z => c527 a0 u11 a7 z)
    have u14 : v141 := fromNegation (fun z => c710 u13 a4 z a3)
    have u15 : ¬ v88 := fun z => c156 a5 z u14
    have u16 : ¬ v148 := fun z => c157 a5 u12 z
    have u17 : v143 := fromNegation (fun z => c509 u10 u11 u15 z)
    exact c76 u17 u16 a6
  have c815 : v49 → v48 → v0 → (¬ v178) → (¬ v103) → (¬ v262) → (¬ v216) → v102 → v198 → (¬ v149) → v20 → (¬ v247) → v117 → v134 → v74 → v236 → v56 → v153 → v42 → v200 → v118 → v226 → v154 → v235 → (¬ v25) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u7 : ¬ v238 := fun z => c243 u4 a8 z
    have u8 : v252 := fromNegation (fun z => c400 u7 z u1 a5)
    have u9 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u10 : ¬ v204 := fun z => c745 z u8 u0 a6
    have u11 : v47 := fromNegation (fun z => c32 z a0 u7)
    have u12 : v116 := fromNegation (fun z => c64 z a20 u7)
    have u13 : v152 := fromNegation (fun z => c78 z a22 u7)
    have u14 : v76 := fromNegation (fun z => c525 a0 a24 z u10)
    have u15 : ¬ v135 := fun z => c785 a10 u11 a2 z u8 a19 a9 a5 a0 a4 a21 a20 u14 u10 a3 a8 a7 a14 a18 a16 a6 a15
    have u16 : v173 := fromNegation (fun z => c792 u14 a9 a20 a2 u10 a5 a4 a10 a0 z a3 u11 a13 u15 u12 u13 a21 a7 a6 a15 a22 a18 u8 a19)
    have u17 : ¬ v222 := fun z => c256 u16 z u8
    have u18 : v249 := fromNegation (fun z => c808 a10 a1 a2 u16 u17 a9 a15 a19 a12 a0 a3 z a18 a16 a6 a5 a4 a20 a13 u15 a7 a21 a22 u8 a17 a23 a11 a14)
    have u19 : ¬ v229 := fun z => c272 z u18 u6
    have u20 : v177 := fromNegation (fun z => c727 u4 u2 z u19)
    have u21 : v213 := fromNegation (fun z => c741 u2 u0 z u19)
    have u22 : ¬ v97 := fun z => c805 u21 z a18 u16
    have u23 : v54 := fromNegation (fun z => c811 a0 u15 z u21 a13 a3 a10 a2 a1 a9 a15 a5 u17 a12 u14 a16 a6 u22 a4)
    have u24 : v55 := fromNegation (fun z => c41 u23 z a14)
    have u25 : ¬ v6 := fun z => c134 z u23 a7
    have u26 : ¬ v109 := fun z => c167 u24 z u21
    have u27 : ¬ v69 := fun z => c188 z u9 u21
    have u28 : ¬ v127 := fun z => c222 z u9 u21
    have u29 : v61 := fromNegation (fun z => c545 u23 a7 z u28)
    have u30 : ¬ v90 := fun z => c610 z a17 u22 a3
    have u31 : v52 := fromNegation (fun z => c812 a0 a5 u25 a6 u26 u30 z)
    have u32 : ¬ v23 := fun z => c113 a2 z u29
    have u33 : ¬ v87 := fun z => c155 u31 z a13
    have u34 : ¬ v128 := fun z => c174 u29 z u20
    have u35 : v86 := fromNegation (fun z => c615 a12 z u34 a3)
    have u36 : ¬ v209 := fun z => c814 a0 a1 u23 a6 z u31 u21 u33 a9 u32 a10 u10 u35 a11 u25 a3 a12 a2 a7 u27
    have u37 : ¬ v202 := fun z => c749 z u36 u1 a5
    have u38 : v1 := fromNegation (fun z => c795 a4 a7 u36 a2 u27 a3 z u23 a5)
    have u39 : ¬ v29 := fun z => c121 u38 z u35
    exact c356 u39 u33 u15 u37
  have c816 : v49 → (¬ v240) → (¬ v262) → v0 → v134 → v154 → v200 → v226 → v102 → (¬ v149) → (¬ v178) → (¬ v216) → v48 → v20 → (¬ v247) → v117 → v74 → v236 → v56 → v153 → v42 → v118 → v235 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u8 : ¬ v193 := fun z => c92 u0 z u4
    have u9 : ¬ v25 := fun z => c118 a3 z a16
    have u10 : ¬ v95 := fun z => c208 z u5 u2
    have u11 : ¬ v126 := fun z => c221 z u5 u2
    have u12 : ¬ v208 := fun z => c251 u7 z u6
    have u13 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u14 : ¬ v103 := fun z => c776 a6 a20 a3 z a7 a10 a4 a1 a9 u9 a13 a2 a0 a5
    have u15 : ¬ v198 := fun z => c815 a0 a12 a3 a10 u14 a2 a11 a8 z a9 a13 a14 a15 a4 a16 a17 a18 a19 a20 a6 a21 a7 a5 a22 u9
    have u16 : ¬ v195 := fun z => c94 u8 z u12
    have u17 : v75 := fromNegation (fun z => c352 u9 z u15 a1)
    have u18 : v31 := fromNegation (fun z => c359 z u14 u15 a1)
    have u19 : v64 := fromNegation (fun z => c564 u17 u2 z a9)
    have u20 : v70 := fromNegation (fun z => c565 u17 u2 z a10)
    have u21 : v54 := fromNegation (fun z => c23 u3 u18 z)
    have u22 : v53 := fromNegation (fun z => c37 z u21 u10)
    have u23 : ¬ v23 := fun z => c114 a3 z u19
    have u24 : ¬ v24 := fun z => c116 a3 z u20
    have u25 : ¬ v6 := fun z => c134 z u21 a8
    have u26 : ¬ v96 := fun z => c160 u22 z u13
    have u27 : v61 := fromNegation (fun z => c467 u18 u23 z u11)
    have u28 : v69 := fromNegation (fun z => c471 u18 a8 u24 z)
    have u29 : ¬ v127 := fun z => c173 u27 z u13
    have u30 : ¬ v174 := fun z => c190 u28 z a7
    have u31 : ¬ v90 := fun z => c617 z a5 u26 u30
    have u32 : ¬ v135 := fun z => c696 z a6 u29 u30
    have u33 : v87 := fromNegation (fun z => c378 z u32 u15 a1)
    have u34 : ¬ v52 := fun z => c155 z u33 a4
    have u35 : v156 := fromNegation (fun z => c309 u25 u34 u31 z)
    have u36 : v93 := fromNegation (fun z => c522 a0 u3 u34 z)
    have u37 : v163 := fromNegation (fun z => c721 u35 z u1 a2)
    have u38 : v202 := fromNegation (fun z => c73 u32 u35 z)
    have u39 : v175 := fromNegation (fun z => c646 u36 u37 u26 z)
    have u40 : v227 := fromNegation (fun z => c747 u38 u16 z a2)
    exact c191 u28 u39 u40
  have c817 : v200 → v90 → (¬ v238) → v55 → v154 → (¬ v249) → (¬ v177) → (¬ v96) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v152 := fromNegation (fun z => c78 z a4 a2)
    have u3 : v252 := fromNegation (fun z => c400 a2 z u1 a8)
    have u4 : v173 := fromNegation (fun z => c600 a1 u2 a7 z)
    have u5 : ¬ v213 := fun z => c84 u4 a6 z
    have u6 : ¬ v192 := fun z => c90 u0 z u5
    have u7 : ¬ v222 := fun z => c256 u4 z u3
    have u8 : v111 := fromNegation (fun z => c620 a1 a4 z u7)
    have u9 : v221 := fromNegation (fun z => c743 a0 u6 z a5)
    exact c169 a3 u8 u9
  have c818 : (¬ v240) → v200 → (¬ v0) → (¬ v52) → v55 → v154 → (¬ v96) → (¬ v262) → v53 → v153 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v256 := fromNegation (fun z => c112 z u4 u0)
    have u6 : v87 := fromNegation (fun z => c277 a2 u2 a3 z)
    have u7 : v90 := fromNegation (fun z => c278 a2 u2 a3 z)
    have u8 : v94 := fromNegation (fun z => c281 a2 u2 a3 z)
    have u9 : v97 := fromNegation (fun z => c610 u7 a9 z a10)
    have u10 : ¬ v177 := fun z => c161 a8 u9 z
    have u11 : ¬ v135 := fun z => c202 u6 z u1
    have u12 : v229 := fromNegation (fun z => c727 u3 u1 u10 z)
    have u13 : ¬ v249 := fun z => c272 u12 z u5
    have u14 : v238 := fromNegation (fun z => c817 a1 u7 z a4 a5 u13 u10 a6 a7)
    have u15 : ¬ v198 := fun z => c243 u3 z u14
    have u16 : v13 := fromNegation (fun z => c320 z u11 u15 a0)
    have u17 : v54 := fromNegation (fun z => c412 u16 a2 u2 z)
    have u18 : v103 := fromNegation (fun z => c675 u8 z u15 a0)
    exact c165 u17 u18 u1
  have c819 : (¬ v262) → (¬ v86) → v103 → v173 → v222 → v217 → v221 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v127 := fun z => c224 z a3 a6
    have u4 : ¬ v252 := fun z => c256 a3 a4 z
    have u5 : v238 := fromNegation (fun z => c400 z u4 u0 a0)
    have u6 : v172 := fromNegation (fun z => c597 a2 a1 u3 z)
    have u7 : ¬ v198 := fun z => c243 u2 z u5
    have u8 : ¬ v237 := fun z => c254 u6 a5 z
    exact c96 u7 u1 u8
  have c820 : v200 → (¬ v54) → v226 → (¬ v96) → (¬ v262) → v55 → v52 → (¬ v178) → (¬ v110) → (¬ v240) → (¬ v87) → (¬ v0) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u8 : ¬ v95 := fun z => c208 z u5 u2
    have u9 : v53 := fromNegation (fun z => c282 a11 u3 z u8)
    have u10 : v103 := fromNegation (fun z => c283 a11 u3 a1 z)
    have u11 : v104 := fromNegation (fun z => c284 a11 u3 a1 z)
    have u12 : v108 := fromNegation (fun z => c287 a11 u3 a1 z)
    have u13 : v97 := fromNegation (fun z => c613 u10 u2 z a7)
    have u14 : v109 := fromNegation (fun z => c614 u10 u2 z u4)
    have u15 : v217 := fromNegation (fun z => c678 u12 a8 z a9)
    have u16 : v135 := fromNegation (fun z => c51 a10 u10 z)
    have u17 : ¬ v177 := fun z => c161 u9 u13 z
    have u18 : ¬ v213 := fun z => c167 a5 u14 z
    have u19 : v128 := fromNegation (fun z => c691 u16 u2 z a7)
    have u20 : v229 := fromNegation (fun z => c727 u5 u2 u17 z)
    have u21 : ¬ v192 := fun z => c90 u0 z u18
    have u22 : ¬ v86 := fun z => c154 a6 z u19
    have u23 : ¬ v249 := fun z => c272 u20 z u7
    have u24 : v221 := fromNegation (fun z => c743 a0 u21 z u23)
    have u25 : ¬ v111 := fun z => c169 a5 z u24
    have u26 : v222 := fromNegation (fun z => c628 u10 a0 u25 z)
    have u27 : ¬ v173 := fun z => c819 a4 u22 u10 z u26 u15 u24
    have u28 : ¬ v198 := fun z => c604 u10 z a3 u27
    have u29 : v127 := fromNegation (fun z => c606 u11 u22 z u27)
    have u30 : v204 := fromNegation (fun z => c97 u28 a0 z)
    have u31 : ¬ v174 := fun z => c225 u29 z a2
    exact c630 u11 u30 a3 u31
  have c821 : (¬ v240) → (¬ v103) → (¬ v0) → (¬ v173) → (¬ v23) → v135 → (¬ v62) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v126 := fun z => c221 z u2 u0
    have u4 : v61 := fromNegation (fun z => c294 a2 a4 z u3)
    have u5 : ¬ v11 := fun z => c409 z a2 a4 a6
    have u6 : v171 := fromNegation (fun z => c725 u2 u0 z u1)
    have u7 : ¬ v127 := fun z => c173 u4 z u6
    have u8 : v198 := fromNegation (fun z => c315 u5 a1 z a0)
    exact c687 a5 u8 u7 a3
  have c822 : v120 → v60 → v127 → (¬ v69) → (¬ v262) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v202 := fromNegation (fun z => c60 a5 a0 z)
    have u7 : v167 := fromNegation (fun z => c83 u4 z u2)
    have u8 : ¬ v193 := fun z => c92 u0 z u3
    have u9 : ¬ v208 := fun z => c251 u7 z u5
    have u10 : v124 := fromNegation (fun z => c682 a0 z u1 a4)
    have u11 : ¬ v195 := fun z => c94 u8 z u9
    have u12 : v175 := fromNegation (fun z => c588 a1 u10 a3 z)
    have u13 : v227 := fromNegation (fun z => c747 u6 u11 z a4)
    exact c226 a2 u12 u13
  have c823 : (¬ v240) → (¬ v0) → v118 → (¬ v173) → (¬ v174) → (¬ v69) → v60 → v127 → (¬ v262) → (¬ v103) → v54 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v22 := fun z => c5 z
    have u1 : v165 := fromNegation (fun z => c7 z)
    have u2 : ¬ v104 := fun z => c552 a10 z a5 a3
    have u3 : ¬ v120 := fun z => c822 z a6 a7 a5 a8 a9
    have u4 : v57 := fromNegation (fun z => c290 a1 u0 z u3)
    have u5 : ¬ v116 := fun z => c555 u4 z a5 a3
    have u6 : v238 := fromNegation (fun z => c64 u5 a2 z)
    have u7 : v121 := fromNegation (fun z => c65 u5 a2 z)
    have u8 : ¬ v198 := fun z => c243 u1 z u6
    have u9 : ¬ v58 := fun z => c576 z u7 a5 a4
    have u10 : ¬ v206 := fun z => c98 u8 z a0
    have u11 : v123 := fromNegation (fun z => c292 a1 u0 u9 z)
    exact c61 u2 u11 u10
  have c824 : v20 → (¬ v240) → (¬ v173) → v54 → (¬ v216) → (¬ v262) → (¬ v103) → v222 → (¬ v0) → v118 → v135 → v60 → v226 → v102 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v62 := fun z => c179 z a10 u2
    have u6 : ¬ v68 := fun z => c187 z u4 u2
    have u7 : v128 := fromNegation (fun z => c691 a10 u2 z a14)
    have u8 : v141 := fromNegation (fun z => c692 a10 u2 z u3)
    have u9 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u10 : v23 := fromNegation (fun z => c821 a1 a6 a8 a2 z a10 u5)
    have u11 : ¬ v61 := fun z => c139 u10 z u7
    have u12 : ¬ v63 := fun z => c141 u10 z u8
    have u13 : v127 := fromNegation (fun z => c545 a3 a13 u11 z)
    have u14 : ¬ v174 := fun z => c225 u13 z a12
    have u15 : v69 := fromNegation (fun z => c823 a1 a8 a9 a2 u14 z a11 u13 a5 a6 a3)
    have u16 : ¬ v24 := fun z => c142 z u15 u9
    have u17 : ¬ v11 := fun z => c410 z a8 u16 u6
    have u18 : v198 := fromNegation (fun z => c315 u17 a6 z a1)
    have u19 : ¬ v238 := fun z => c243 u4 u18 z
    have u20 : v252 := fromNegation (fun z => c400 u19 z u1 a5)
    have u21 : ¬ v204 := fun z => c745 z u20 u0 a4
    have u22 : ¬ v143 := fun z => c233 z a7 u20
    have u23 : v104 := fromNegation (fun z => c458 a0 u17 z u21)
    exact c551 a3 u23 u12 u22
  have c825 : (¬ v240) → v20 → v127 → (¬ v0) → (¬ v143) → v54 → (¬ v204) → v118 → (¬ v173) → v60 → (¬ v262) → (¬ v103) → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v68 := fun z => c187 z u2 u0
    have u4 : ¬ v126 := fun z => c221 z u2 u0
    have u5 : ¬ v174 := fun z => c225 a2 z a12
    have u6 : v171 := fromNegation (fun z => c725 u2 u0 z u1)
    have u7 : v69 := fromNegation (fun z => c823 a0 a3 a7 a8 u5 z a9 a2 a10 a11 a5)
    have u8 : v141 := fromNegation (fun z => c69 a2 z u6)
    have u9 : ¬ v24 := fun z => c142 z u7 u6
    have u10 : ¬ v61 := fun z => c173 z a2 u6
    have u11 : v23 := fromNegation (fun z => c294 a3 z u10 u4)
    have u12 : ¬ v11 := fun z => c410 z a3 u9 u3
    have u13 : v104 := fromNegation (fun z => c458 a1 u12 z a6)
    have u14 : v63 := fromNegation (fun z => c551 a5 u13 z a4)
    exact c141 u11 u14 u8
  have c826 : v20 → (¬ v262) → v118 → (¬ v173) → (¬ v0) → v54 → (¬ v87) → (¬ v178) → v52 → (¬ v240) → v60 → (¬ v103) → v226 → (¬ v216) → v102 → v200 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v167 := fromNegation (fun z => c83 u4 z u2)
    have u7 : ¬ v193 := fun z => c92 u0 z u3
    have u8 : v257 := fromNegation (fun z => c111 z u5 u1)
    have u9 : ¬ v208 := fun z => c251 u6 z u5
    have u10 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u11 : v221 := fromNegation (fun z => c726 u4 u2 a3 z)
    have u12 : v222 := fromNegation (fun z => c728 u4 a15 a3 z)
    have u13 : ¬ v135 := fun z => c824 a0 a9 a3 a5 a13 a1 a11 u12 a4 a2 z a10 a12 a14 a7
    have u14 : ¬ v195 := fun z => c94 u7 z u9
    have u15 : ¬ v249 := fun z => c267 u11 z u8
    have u16 : v198 := fromNegation (fun z => c378 a6 u13 z a9)
    have u17 : ¬ v238 := fun z => c243 u4 u16 z
    have u18 : v252 := fromNegation (fun z => c400 u17 z u1 a1)
    have u19 : ¬ v204 := fun z => c745 z u18 u0 a13
    have u20 : v116 := fromNegation (fun z => c64 z a2 u17)
    have u21 : ¬ v143 := fun z => c233 z u12 u18
    have u22 : v136 := fromNegation (fun z => c639 a2 a6 z u19)
    have u23 : ¬ v127 := fun z => c825 a9 a0 z a4 u21 a5 u19 a2 a3 a10 a1 a11 a12
    have u24 : v86 := fromNegation (fun z => c609 u20 z u23 a3)
    have u25 : ¬ v128 := fun z => c154 a8 u24 z
    have u26 : ¬ v203 := fun z => c693 u22 z u25 a7
    have u27 : v104 := fromNegation (fun z => c641 a2 z u26 u15)
    have u28 : v69 := fromNegation (fun z => c552 a5 u27 z a3)
    have u29 : ¬ v24 := fun z => c142 z u28 u10
    have u30 : ¬ v9 := fun z => c403 z u24 a4 u29
    have u31 : v138 := fromNegation (fun z => c457 a0 u30 a6 z)
    have u32 : v202 := fromNegation (fun z => c313 u30 a6 u13 z)
    have u33 : v227 := fromNegation (fun z => c747 u32 u14 z a1)
    have u34 : v209 := fromNegation (fun z => c749 u32 z u1 a1)
    have u35 : ¬ v175 := fun z => c191 u28 z u33
    exact c709 u31 u34 u23 u35
  have c827 : v200 → v69 → v173 → False := fun a0 a1 a2 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u7 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u8 : v249 := fromNegation (fun z => c798 a0 a1 z a2)
    have u9 : ¬ v213 := fun z => c188 a1 u7 z
    have u10 : ¬ v229 := fun z => c272 z u8 u6
    exact c741 u2 u0 u9 u10
  have c828 : v20 → (¬ v229) → v117 → (¬ v216) → (¬ v0) → (¬ v262) → v60 → v54 → (¬ v178) → v102 → v24 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v167 := fromNegation (fun z => c83 u4 z u2)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v207 := fun z => c250 u6 z u7
    have u9 : v177 := fromNegation (fun z => c727 u4 u2 z a1)
    have u10 : v213 := fromNegation (fun z => c741 u2 u0 z a1)
    have u11 : ¬ v70 := fun z => c143 a10 z u9
    have u12 : ¬ v105 := fun z => c560 a7 z u11 a8
    have u13 : ¬ v57 := fun z => c562 z a2 u11 a8
    have u14 : v120 := fromNegation (fun z => c290 a4 u3 u13 z)
    have u15 : v11 := fromNegation (fun z => c459 a0 z u12 u8)
    have u16 : v124 := fromNegation (fun z => c682 u14 z u1 a5)
    have u17 : v26 := fromNegation (fun z => c417 u15 a9 a4 z)
    have u18 : v79 := fromNegation (fun z => c589 a6 u16 z a3)
    exact c147 u17 u18 u10
  have c829 : v60 → (¬ v81) → v118 → v173 → (¬ v262) → (¬ v103) → (¬ v0) → (¬ v205) → (¬ v222) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v57 := fun z => c573 z a2 a1 a8
    have u3 : v120 := fromNegation (fun z => c290 a6 u1 u2 z)
    have u4 : v124 := fromNegation (fun z => c682 u3 z u0 a4)
    have u5 : v202 := fromNegation (fun z => c60 a5 u3 z)
    have u6 : v223 := fromNegation (fun z => c590 a0 u4 a1 z)
    have u7 : v255 := fromNegation (fun z => c748 u5 a7 z a4)
    exact c257 a3 u6 u7
  have c830 : v20 → (¬ v262) → v118 → (¬ v128) → (¬ v87) → (¬ v216) → (¬ v0) → v221 → v60 → v173 → (¬ v103) → (¬ v222) → (¬ v135) → v52 → (¬ v178) → v136 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : v167 := fromNegation (fun z => c83 u2 z u1)
    have u5 : ¬ v208 := fun z => c251 u4 z u3
    have u6 : ¬ v203 := fun z => c693 a15 z a3 a14
    have u7 : ¬ v143 := fun z => c694 z a7 a3 a14
    have u8 : ¬ v205 := fun z => c99 u6 z u5
    have u9 : v88 := fromNegation (fun z => c640 a2 z u7 a11)
    have u10 : v81 := fromNegation (fun z => c829 a8 z a2 a9 a1 a10 a6 u8 a11)
    have u11 : ¬ v26 := fun z => c148 z u10 a7
    have u12 : ¬ v141 := fun z => c156 a13 u9 z
    have u13 : ¬ v9 := fun z => c416 z u9 a6 u11
    have u14 : v138 := fromNegation (fun z => c457 a0 u13 a4 z)
    have u15 : ¬ v209 := fun z => c710 u14 z u12 a5
    have u16 : ¬ v202 := fun z => c749 z u15 u0 a1
    exact c313 u13 a4 a12 u16
  have c831 : (¬ v262) → (¬ v1) → (¬ v31) → (¬ v103) → v54 → v20 → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v202 := fromNegation (fun z => c299 a1 a2 a3 z)
    have u2 : v106 := fromNegation (fun z => c452 a5 a1 a2 z)
    have u3 : v209 := fromNegation (fun z => c749 u1 z u0 a0)
    exact c166 a4 u2 u3
  have c832 : v31 → v118 → v221 → v102 → (¬ v135) → v52 → v61 → (¬ v262) → v20 → (¬ v87) → (¬ v216) → (¬ v0) → v60 → v173 → (¬ v103) → (¬ v178) → (¬ v240) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v198 := fromNegation (fun z => c378 a9 a4 z a16)
    have u6 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u7 : ¬ v238 := fun z => c243 u4 u5 z
    have u8 : v252 := fromNegation (fun z => c400 u7 z u1 a7)
    have u9 : ¬ v204 := fun z => c745 z u8 u0 a10
    have u10 : ¬ v222 := fun z => c256 a13 z u8
    have u11 : v136 := fromNegation (fun z => c639 a1 a9 z u9)
    have u12 : v128 := fromNegation (fun z => c830 a8 a7 a1 z a9 a10 a11 a2 a12 a13 a14 u10 a4 a5 a15 u11)
    have u13 : v141 := fromNegation (fun z => c68 u12 z u6)
    have u14 : ¬ v23 := fun z => c139 z a6 u12
    have u15 : ¬ v88 := fun z => c156 a5 z u13
    have u16 : v63 := fromNegation (fun z => c470 a0 a3 u14 z)
    have u17 : v143 := fromNegation (fun z => c640 a1 u15 z u10)
    exact c181 u16 u17 a2
  have c833 : v200 → False := fun a0 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u9 : ¬ v196 := fun z => c91 u0 z u4
    have u10 : ¬ v193 := fun z => c92 u0 z u4
    have u11 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u12 : ¬ v95 := fun z => c208 z u5 u2
    have u13 : ¬ v241 := fun z => c245 u5 u2 z
    have u14 : ¬ v244 := fun z => c247 u5 a0 z
    have u15 : ¬ v207 := fun z => c250 u8 z u11
    have u16 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u17 : v232 := fromNegation (fun z => c742 a0 u0 u4 z)
    have u18 : ¬ v194 := fun z => c93 u10 z u15
    have u19 : ¬ v197 := fun z => c95 u9 z u15
    have u20 : v218 := fromNegation (fun z => c103 z u7 u13)
    have u21 : v233 := fromNegation (fun z => c105 u17 z u11)
    have u22 : v236 := fromNegation (fun z => c106 u21 z u6)
    have u23 : ¬ v247 := fun z => c107 u14 z u1
    have u24 : ¬ v114 := fun z => c220 z u17 u11
    have u25 : ¬ v149 := fun z => c239 z u17 u11
    have u26 : ¬ v216 := fun z => c253 u16 z u22
    have u27 : ¬ v178 := fun z => c261 z u17 u11
    have u28 : ¬ v262 := fun z => c275 u21 u6 z
    have u29 : v20 := fromNegation (fun z => c328 z u14 u1 u28)
    have u30 : v49 := fromNegation (fun z => c371 z u14 u1 u28)
    have u31 : v85 := fromNegation (fun z => c375 z u14 u1 u28)
    have u32 : v118 := fromNegation (fun z => c385 z u14 u1 u28)
    have u33 : v154 := fromNegation (fun z => c390 z u14 u1 u28)
    have u34 : v226 := fromNegation (fun z => c395 u18 z u1 u28)
    have u35 : v235 := fromNegation (fun z => c396 u19 z u1 u28)
    have u36 : ¬ v240 := fun z => c766 z u14 u1 u28
    have u37 : v48 := fromNegation (fun z => c33 z u30 u13)
    have u38 : v117 := fromNegation (fun z => c66 z u32 u13)
    have u39 : v153 := fromNegation (fun z => c79 z u33 u13)
    have u40 : ¬ v215 := fun z => c252 u16 z u35
    have u41 : v16 := fromNegation (fun z => c460 u29 z u0 u40)
    have u42 : v56 := fromNegation (fun z => c513 u37 u3 z u24)
    have u43 : v42 := fromNegation (fun z => c533 u30 z u0 u40)
    have u44 : v74 := fromNegation (fun z => c585 u31 z u0 u40)
    have u45 : v102 := fromNegation (fun z => c616 u38 z u0 u4)
    have u46 : v134 := fromNegation (fun z => c705 u33 z u0 u40)
    have u47 : ¬ v0 := fun z => c816 u30 u36 u28 z u46 u33 a0 u34 u45 u25 u27 u26 u37 u29 u23 u38 u44 u22 u42 u39 u43 u32 u35
    have u48 : ¬ v1 := fun z => c11 u47 z u3
    have u49 : v53 := fromNegation (fun z => c282 u47 u3 z u12)
    have u50 : v55 := fromNegation (fun z => c421 u41 u47 u3 z)
    have u51 : v60 := fromNegation (fun z => c451 u29 u47 u3 z)
    have u52 : ¬ v96 := fun z => c160 u49 z u16
    have u53 : ¬ v110 := fun z => c168 u50 z u20
    have u54 : v52 := fromNegation (fun z => c818 u36 a0 u47 z u50 u33 u52 u28 u49 u39 u27)
    have u55 : ¬ v87 := fun z => c155 u54 z u46
    have u56 : v54 := fromNegation (fun z => c820 a0 z u34 u52 u28 u50 u54 u27 u53 u36 u55 u47)
    have u57 : ¬ v103 := fun z => c165 u56 z u2
    have u58 : v173 := fromNegation (fun z => c826 u29 u28 u32 z u47 u56 u55 u27 u54 u36 u51 u57 u34 u26 u45 a0)
    have u59 : ¬ v69 := fun z => c827 a0 z u58
    have u60 : v31 := fromNegation (fun z => c831 u28 u48 z u57 u56 u29)
    have u61 : v24 := fromNegation (fun z => c422 u41 u47 z u59)
    have u62 : v229 := fromNegation (fun z => c828 u29 z u38 u26 u47 u28 u51 u56 u27 u45 u61)
    have u63 : ¬ v177 := fun z => c87 z u27 u62
    have u64 : ¬ v249 := fun z => c272 u62 z u11
    have u65 : ¬ v127 := fun z => c793 a0 u64 z u58
    have u66 : ¬ v213 := fun z => c84 u58 u63 z
    have u67 : ¬ v192 := fun z => c90 u0 z u66
    have u68 : v61 := fromNegation (fun z => c545 u56 u45 z u65)
    have u69 : v221 := fromNegation (fun z => c743 a0 u67 z u64)
    have u70 : v135 := fromNegation (fun z => c832 u60 u32 u69 u45 z u54 u68 u28 u29 u55 u26 u47 u51 u58 u57 u27 u36)
    have u71 : ¬ v62 := fun z => c179 z u70 u2
    have u72 : v128 := fromNegation (fun z => c691 u70 u2 z u27)
    have u73 : v141 := fromNegation (fun z => c692 u70 u2 z u4)
    have u74 : ¬ v23 := fun z => c139 z u68 u72
    have u75 : ¬ v88 := fun z => c156 u54 z u73
    have u76 : ¬ v11 := fun z => c409 z u47 u74 u71
    have u77 : v63 := fromNegation (fun z => c470 u60 u45 u74 z)
    have u78 : ¬ v143 := fun z => c181 u77 z u69
    have u79 : v198 := fromNegation (fun z => c315 u76 u57 z u36)
    have u80 : v222 := fromNegation (fun z => c640 u32 u75 u78 z)
    have u81 : ¬ v238 := fun z => c243 u5 u79 z
    have u82 : ¬ v252 := fun z => c256 u58 u80 z
    exact c400 u81 u82 u1 u28
  have c834 : (¬ v0) → v173 → (¬ v172) → v57 → (¬ v252) → v128 → (¬ v62) → (¬ v103) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : v219 := fromNegation (fun z => c9 z)
    have u4 : ¬ v241 := fun z => c245 u2 u1 z
    have u5 : v21 := fromNegation (fun z => c329 z a4 u0 a8)
    have u6 : v238 := fromNegation (fun z => c400 z a4 u0 a8)
    have u7 : ¬ v200 := fun z => c833 z
    have u8 : v218 := fromNegation (fun z => c103 z u3 u4)
    have u9 : ¬ v198 := fun z => c243 u2 z u6
    have u10 : v11 := fromNegation (fun z => c465 u5 z a7 u7)
    have u11 : v237 := fromNegation (fun z => c96 u9 u1 z)
    have u12 : v221 := fromNegation (fun z => c101 u8 z u11)
    have u13 : ¬ v127 := fun z => c224 z a1 u12
    have u14 : v23 := fromNegation (fun z => c409 u10 a0 z a6)
    have u15 : v61 := fromNegation (fun z => c548 a3 z u13 a2)
    exact c139 u14 u15 a5
  have c835 : v244 → v127 → v173 → False := fun a0 a1 a2 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : ¬ v221 := fun z => c224 a1 a2 z
    have u7 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u8 : v250 := fromNegation (fun z => c759 u5 a0 u6 z)
    have u9 : ¬ v213 := fun z => c222 a1 u7 z
    have u10 : ¬ v229 := fun z => c273 z u8 u4
    exact c741 u1 u0 u9 u10
  have c836 : v31 → (¬ v0) → v173 → (¬ v262) → (¬ v216) → v244 → (¬ v103) → (¬ v106) → v61 → v135 → v57 → (¬ v172) → v52 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : ¬ v62 := fun z => c179 z a9 u3
    have u9 : ¬ v200 := fun z => c247 u5 z a5
    have u10 : v128 := fromNegation (fun z => c691 a9 u3 z a13)
    have u11 : v141 := fromNegation (fun z => c692 a9 u3 z u4)
    have u12 : v252 := fromNegation (fun z => c834 a1 a2 a11 a10 z u10 u8 a6 a3)
    have u13 : ¬ v23 := fun z => c139 z a8 u10
    have u14 : ¬ v88 := fun z => c156 a12 z u11
    have u15 : ¬ v177 := fun z => c174 a8 u10 z
    have u16 : ¬ v238 := fun z => c270 u1 z u12
    have u17 : ¬ v11 := fun z => c409 z a1 u13 u8
    have u18 : v229 := fromNegation (fun z => c727 u5 u3 u15 z)
    have u19 : ¬ v12 := fun z => c17 u17 z a7
    have u20 : ¬ v250 := fun z => c273 u18 z u6
    have u21 : v198 := fromNegation (fun z => c314 u17 a6 z u16)
    have u22 : v246 := fromNegation (fun z => c316 u17 a6 u9 z)
    have u23 : v124 := fromNegation (fun z => c317 u19 z u2 a3)
    have u24 : v102 := fromNegation (fun z => c667 u23 z u0 a4)
    have u25 : v221 := fromNegation (fun z => c759 u7 a5 z u20)
    have u26 : ¬ v239 := fun z => c244 u5 u21 z
    have u27 : v63 := fromNegation (fun z => c470 a0 u24 u13 z)
    have u28 : v255 := fromNegation (fun z => c767 u22 u26 z a3)
    have u29 : ¬ v143 := fun z => c181 u27 z u25
    have u30 : ¬ v223 := fun z => c257 a2 z u28
    exact c665 u23 u14 u29 u30
  have c837 : v163 → (¬ v223) → v221 → (¬ v0) → (¬ v135) → v134 → (¬ v23) → v12 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : v67 := fromNegation (fun z => c440 a7 a3 a6 z)
    have u1 : v81 := fromNegation (fun z => c593 u0 a0 z a1)
    have u2 : ¬ v200 := fun z => c833 z
    have u3 : ¬ v26 := fun z => c148 z u1 a2
    have u4 : ¬ v13 := fun z => c419 z a5 a3 u3
    exact c444 a7 u4 a4 u2
  have c838 : v93 → (¬ v262) → (¬ v0) → (¬ v80) → v213 → (¬ v154) → (¬ v216) → v79 → v55 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v26 := fun z => c147 z a7 a4
    have u2 : ¬ v109 := fun z => c167 a8 z a4
    have u3 : ¬ v14 := fun z => c425 z a2 u1 a3
    have u4 : ¬ v163 := fun z => c647 a0 z u2 a6
    have u5 : ¬ v15 := fun z => c19 u3 z a5
    exact c322 u5 u4 u0 a1
  have c839 : (¬ v0) → (¬ v80) → (¬ v52) → (¬ v103) → v221 → (¬ v262) → (¬ v111) → v173 → (¬ v154) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v91 := fromNegation (fun z => c279 a0 u2 a2 z)
    have u5 : v93 := fromNegation (fun z => c280 a0 u2 a2 z)
    have u6 : v94 := fromNegation (fun z => c281 a0 u2 a2 z)
    have u7 : v124 := fromNegation (fun z => c677 u6 z u1 a5)
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : ¬ v158 := fun z => c623 u4 z a3 u8
    have u10 : v246 := fromNegation (fun z => c676 u6 a3 u8 z)
    have u11 : v252 := fromNegation (fun z => c391 u9 z u1 a5)
    have u12 : ¬ v238 := fun z => c270 u0 z u11
    have u13 : v198 := fromNegation (fun z => c634 u5 a3 z u12)
    have u14 : ¬ v239 := fun z => c244 u3 u13 z
    have u15 : v255 := fromNegation (fun z => c767 u10 u14 z a5)
    have u16 : ¬ v223 := fun z => c257 a7 z u15
    have u17 : ¬ v163 := fun z => c648 u5 z a6 u16
    have u18 : v15 := fromNegation (fun z => c322 z u17 u1 a5)
    have u19 : v60 := fromNegation (fun z => c445 u18 a0 u2 z)
    have u20 : v81 := fromNegation (fun z => c590 u19 u7 z u16)
    have u21 : v14 := fromNegation (fun z => c19 z u18 a8)
    have u22 : ¬ v26 := fun z => c148 z u20 a4
    exact c425 u21 a0 u22 a1
  have c840 : (¬ v223) → (¬ v262) → (¬ v0) → v57 → v9 → v221 → (¬ v23) → (¬ v135) → (¬ v87) → v134 → v163 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : ¬ v12 := fun z => c837 a10 a0 a5 a2 a7 a9 a6 z
    have u5 : v124 := fromNegation (fun z => c317 u4 z u0 a1)
    have u6 : v62 := fromNegation (fun z => c349 a6 z a7 u3)
    have u7 : v201 := fromNegation (fun z => c661 u5 a8 a7 z)
    have u8 : v63 := fromNegation (fun z => c47 u6 z a9)
    have u9 : ¬ v143 := fun z => c181 u8 z a5
    have u10 : ¬ v247 := fun z => c248 u2 u7 z
    have u11 : v88 := fromNegation (fun z => c665 u5 z u9 a0)
    have u12 : v26 := fromNegation (fun z => c416 a4 u11 a2 z)
    have u13 : ¬ v81 := fun z => c148 u12 z a5
    have u14 : ¬ v119 := fun z => c586 a3 z u13 a0
    have u15 : ¬ v60 := fun z => c590 z u5 u13 a0
    have u16 : ¬ v125 := fun z => c685 z u14 u10 a1
    exact c293 a2 u1 u15 u16
  have c841 : (¬ v262) → v61 → (¬ v0) → v57 → v173 → (¬ v178) → v221 → (¬ v135) → (¬ v216) → (¬ v118) → (¬ v172) → (¬ v80) → (¬ v154) → (¬ v103) → v55 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v111 := fun z => c169 a14 z a6
    have u6 : ¬ v69 := fun z => c189 z a4 a6
    have u7 : ¬ v200 := fun z => c833 z
    have u8 : v52 := fromNegation (fun z => c839 a2 a11 z a13 a6 a0 u5 a4 a12)
    have u9 : ¬ v90 := fun z => c547 u8 z u6 a10
    have u10 : ¬ v93 := fun z => c54 u9 z a9
    have u11 : v163 := fromNegation (fun z => c380 u10 z u2 a0)
    have u12 : v134 := fromNegation (fun z => c714 u11 z u0 a8)
    have u13 : ¬ v87 := fun z => c155 u8 z u12
    have u14 : v9 := fromNegation (fun z => c312 z u13 a7 u7)
    have u15 : v246 := fromNegation (fun z => c379 u13 a7 u7 z)
    have u16 : ¬ v121 := fun z => c643 z u13 a7 u7
    have u17 : v252 := fromNegation (fun z => c386 u16 z u2 a0)
    have u18 : ¬ v238 := fun z => c270 u1 z u17
    have u19 : v198 := fromNegation (fun z => c377 u13 a7 z u18)
    have u20 : ¬ v239 := fun z => c244 u4 u19 z
    have u21 : v255 := fromNegation (fun z => c767 u15 u20 z a0)
    have u22 : ¬ v223 := fun z => c257 a4 z u21
    have u23 : v23 := fromNegation (fun z => c840 u22 a0 a2 a3 u14 a6 z a7 u13 u12 u11)
    have u24 : ¬ v128 := fun z => c139 u23 a1 z
    have u25 : ¬ v62 := fun z => c140 u23 z u12
    have u26 : ¬ v60 := fun z => c580 z u25 a7 u7
    have u27 : ¬ v143 := fun z => c694 z a6 u24 a5
    have u28 : v125 := fromNegation (fun z => c293 a2 u3 u26 z)
    have u29 : v124 := fromNegation (fun z => c373 u26 z u2 a0)
    have u30 : v201 := fromNegation (fun z => c661 u29 u13 a7 z)
    have u31 : v88 := fromNegation (fun z => c665 u29 z u27 u22)
    have u32 : ¬ v247 := fun z => c248 u4 u30 z
    have u33 : v26 := fromNegation (fun z => c416 u14 u31 a2 z)
    have u34 : v119 := fromNegation (fun z => c685 u28 z u32 a0)
    have u35 : ¬ v81 := fun z => c148 u33 z a6
    exact c586 a3 u34 u35 u22
  have c842 : (¬ v60) → (¬ v262) → (¬ v69) → (¬ v178) → v31 → (¬ v87) → v177 → (¬ v135) → v57 → (¬ v216) → (¬ v0) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : ¬ v242 := fun z => c266 u2 z u5
    have u7 : v125 := fromNegation (fun z => c293 a10 u3 a0 z)
    have u8 : v124 := fromNegation (fun z => c373 a0 z u1 a1)
    have u9 : v201 := fromNegation (fun z => c661 u8 a5 a7 z)
    have u10 : v102 := fromNegation (fun z => c667 u8 z u0 a9)
    have u11 : ¬ v247 := fun z => c248 u4 u9 z
    have u12 : v24 := fromNegation (fun z => c471 a4 u10 z a2)
    have u13 : v119 := fromNegation (fun z => c685 u7 z u11 a1)
    have u14 : v117 := fromNegation (fun z => c67 z u13 u6)
    have u15 : ¬ v70 := fun z => c143 u12 z a6
    exact c562 a8 u14 u15 a3
  have c843 : (¬ v79) → (¬ v0) → (¬ v23) → (¬ v262) → v60 → (¬ v216) → v163 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v124 := fun z => c589 a4 z a0 a5
    have u2 : ¬ v67 := fun z => c592 z a6 a0 a5
    have u3 : v12 := fromNegation (fun z => c317 z u1 u0 a3)
    exact c440 u3 a1 a2 u2
  have c844 : (¬ v216) → v213 → (¬ v0) → (¬ v262) → v52 → (¬ v135) → (¬ v178) → v177 → (¬ v69) → v31 → v57 → (¬ v118) → (¬ v172) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v90 := fun z => c547 a4 z a8 a12
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : ¬ v93 := fun z => c54 u2 z a11
    have u5 : v163 := fromNegation (fun z => c380 u4 z u1 a3)
    have u6 : v134 := fromNegation (fun z => c714 u5 z u0 a0)
    have u7 : ¬ v87 := fun z => c155 a4 z u6
    have u8 : v9 := fromNegation (fun z => c312 z u7 a5 u3)
    have u9 : v60 := fromNegation (fun z => c842 z a3 a8 a6 a9 u7 a7 a5 a10 a0 a2)
    have u10 : v62 := fromNegation (fun z => c580 u9 z a5 u3)
    have u11 : v63 := fromNegation (fun z => c47 u10 z u6)
    have u12 : ¬ v23 := fun z => c140 z u10 u6
    have u13 : ¬ v141 := fun z => c180 u11 z a1
    have u14 : v79 := fromNegation (fun z => c843 z a2 u12 a3 u9 a0 u5)
    have u15 : ¬ v26 := fun z => c147 z u14 a1
    have u16 : ¬ v88 := fun z => c416 u8 z a2 u15
    have u17 : ¬ v13 := fun z => c419 z u6 a2 u15
    have u18 : ¬ v12 := fun z => c444 z u17 a5 u3
    have u19 : ¬ v124 := fun z => c664 z u16 u13 a0
    exact c317 u18 u19 u1 a3
  have c845 : (¬ v262) → v57 → (¬ v0) → (¬ v216) → (¬ v80) → v55 → (¬ v178) → v173 → v61 → (¬ v118) → (¬ v172) → v244 → v31 → (¬ v135) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : ¬ v200 := fun z => c247 u5 z a11
    have u9 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u10 : ¬ v154 := fun z => c71 a13 z u8
    have u11 : ¬ v221 := fun z => c841 a0 a8 a2 a1 a7 a6 z a13 a3 a9 a10 a4 u10 a14 a5
    have u12 : v250 := fromNegation (fun z => c759 u7 a11 u11 z)
    have u13 : ¬ v229 := fun z => c273 z u12 u6
    have u14 : v177 := fromNegation (fun z => c727 u5 u2 z u13)
    have u15 : v213 := fromNegation (fun z => c741 u2 u0 z u13)
    have u16 : ¬ v109 := fun z => c167 a5 z u15
    have u17 : ¬ v69 := fun z => c188 z u9 u15
    have u18 : ¬ v52 := fun z => c844 a3 u15 a2 a0 z a13 a6 u14 u17 a12 a1 a9 a10
    have u19 : v93 := fromNegation (fun z => c280 a2 u3 u18 z)
    have u20 : v94 := fromNegation (fun z => c281 a2 u3 u18 z)
    have u21 : ¬ v163 := fun z => c647 u19 z u16 a3
    have u22 : v124 := fromNegation (fun z => c677 u20 z u1 a0)
    have u23 : ¬ v79 := fun z => c838 u19 a0 a2 a4 u15 u10 a3 z a5
    have u24 : v15 := fromNegation (fun z => c322 z u21 u1 a0)
    have u25 : v60 := fromNegation (fun z => c445 u24 a2 u3 z)
    exact c589 u25 u22 u23 a3
  have c846 : v31 → (¬ v0) → v54 → (¬ v262) → (¬ v216) → v244 → (¬ v103) → (¬ v106) → v173 → v57 → (¬ v172) → (¬ v178) → (¬ v80) → v55 → (¬ v118) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v127 := fun z => c835 a5 z a8
    have u3 : v61 := fromNegation (fun z => c548 a9 z u2 a10)
    have u4 : v135 := fromNegation (fun z => c845 a3 a9 a1 a4 a12 a13 a11 a8 u3 a14 a10 a5 a0 z a6)
    have u5 : ¬ v87 := fun z => c202 z u4 u0
    have u6 : v52 := fromNegation (fun z => c277 a1 u1 z u5)
    exact c836 a0 a1 a8 a3 a4 a5 a6 a7 u3 u4 a9 a10 u6 a11
  have c847 : (¬ v103) → (¬ v0) → v135 → (¬ v173) → (¬ v238) → (¬ v23) → (¬ v62) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v126 := fun z => c221 z u2 u0
    have u4 : v61 := fromNegation (fun z => c294 a1 a5 z u3)
    have u5 : ¬ v11 := fun z => c409 z a1 a5 a6
    have u6 : v171 := fromNegation (fun z => c725 u2 u0 z u1)
    have u7 : ¬ v127 := fun z => c173 u4 z u6
    have u8 : v198 := fromNegation (fun z => c314 u5 a0 z a4)
    exact c687 a2 u8 u7 a3
  have c848 : v125 → (¬ v103) → v58 → (¬ v69) → (¬ v262) → (¬ v175) → v124 → (¬ v250) → v57 → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : v165 := fromNegation (fun z => c7 z)
    have u2 : ¬ v116 := fun z => c555 a8 z a3 a9
    have u3 : ¬ v122 := fun z => c587 a2 z a3 a5
    have u4 : v237 := fromNegation (fun z => c670 a6 u2 z a7)
    have u5 : v255 := fromNegation (fun z => c686 a0 u3 z a4)
    have u6 : ¬ v198 := fun z => c242 u1 z u4
    have u7 : ¬ v239 := fun z => c271 u0 z u5
    exact c668 a6 a1 u6 u7
  have c849 : (¬ v262) → (¬ v0) → v128 → (¬ v103) → (¬ v250) → v141 → (¬ v173) → (¬ v172) → v57 → (¬ v60) → v135 → (¬ v62) → (¬ v118) → (¬ v96) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v219 := fromNegation (fun z => c9 z)
    have u9 : ¬ v68 := fun z => c187 z u6 u3
    have u10 : v54 := fromNegation (fun z => c283 a1 u4 z a3)
    have u11 : v125 := fromNegation (fun z => c293 a1 u4 a9 z)
    have u12 : v124 := fromNegation (fun z => c373 a9 z u2 a0)
    have u13 : v244 := fromNegation (fun z => c385 a12 z u2 a0)
    have u14 : ¬ v21 := fun z => c461 z a1 u4 a9
    have u15 : v223 := fromNegation (fun z => c666 u12 a13 a6 z)
    have u16 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u17 : v233 := fromNegation (fun z => c758 u8 u13 u5 z)
    have u18 : ¬ v200 := fun z => c833 z
    have u19 : v236 := fromNegation (fun z => c106 u17 z u7)
    have u20 : ¬ v216 := fun z => c253 u16 z u19
    have u21 : v252 := fromNegation (fun z => c329 u14 z u2 a0)
    have u22 : v102 := fromNegation (fun z => c667 u12 z u0 u20)
    have u23 : v246 := fromNegation (fun z => c684 u11 a3 u18 z)
    have u24 : v227 := fromNegation (fun z => c762 u8 u23 z a0)
    have u25 : ¬ v238 := fun z => c270 u1 z u21
    have u26 : v23 := fromNegation (fun z => c847 a3 a1 a10 a6 u25 z a11)
    have u27 : ¬ v121 := fun z => c63 a12 z u25
    have u28 : ¬ v61 := fun z => c139 u26 z a2
    have u29 : ¬ v63 := fun z => c141 u26 z a5
    have u30 : v58 := fromNegation (fun z => c291 a1 u4 z u27)
    have u31 : v127 := fromNegation (fun z => c545 u10 u22 u28 z)
    have u32 : ¬ v175 := fun z => c226 u31 z u24
    have u33 : v69 := fromNegation (fun z => c848 u11 a3 u30 z a0 u32 u12 a4 a8 a6)
    have u34 : ¬ v24 := fun z => c142 z u33 u16
    have u35 : ¬ v11 := fun z => c410 z a1 u34 u9
    have u36 : v198 := fromNegation (fun z => c314 u35 a3 z u25)
    have u37 : ¬ v237 := fun z => c242 u6 u36 z
    have u38 : ¬ v239 := fun z => c244 u6 u36 z
    have u39 : v116 := fromNegation (fun z => c670 u12 z u37 a4)
    have u40 : v255 := fromNegation (fun z => c767 u23 u38 z a0)
    have u41 : ¬ v143 := fun z => c234 z u15 u40
    exact c554 a8 u39 u29 u41
  have c850 : (¬ v103) → (¬ v11) → (¬ v63) → (¬ v262) → (¬ v173) → (¬ v250) → v57 → (¬ v96) → (¬ v106) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v12 := fun z => c17 a1 z a8
    have u4 : v124 := fromNegation (fun z => c317 u3 z u1 a3)
    have u5 : v223 := fromNegation (fun z => c666 u4 a7 a4 z)
    have u6 : ¬ v200 := fun z => c833 z
    have u7 : v246 := fromNegation (fun z => c316 a1 a0 u6 z)
    have u8 : ¬ v21 := fun z => c465 z a1 a0 u6
    have u9 : v252 := fromNegation (fun z => c329 u8 z u1 a3)
    have u10 : ¬ v238 := fun z => c270 u0 z u9
    have u11 : v198 := fromNegation (fun z => c314 a1 a0 z u10)
    have u12 : ¬ v237 := fun z => c242 u2 u11 z
    have u13 : ¬ v239 := fun z => c244 u2 u11 z
    have u14 : v116 := fromNegation (fun z => c670 u4 z u12 a5)
    have u15 : v255 := fromNegation (fun z => c767 u7 u13 z a3)
    have u16 : ¬ v143 := fun z => c234 z u5 u15
    exact c554 a6 u14 a2 u16
  have c851 : v124 → (¬ v262) → (¬ v0) → (¬ v103) → (¬ v69) → (¬ v174) → (¬ v104) → v222 → v127 → (¬ v250) → (¬ v116) → v60 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v167 := fromNegation (fun z => c83 u6 z u3)
    have u9 : ¬ v193 := fun z => c92 u0 z u5
    have u10 : ¬ v208 := fun z => c251 u8 z u7
    have u11 : v175 := fromNegation (fun z => c588 a11 a0 a4 z)
    have u12 : v237 := fromNegation (fun z => c670 a0 a10 z a9)
    have u13 : ¬ v195 := fun z => c94 u9 z u10
    have u14 : ¬ v227 := fun z => c226 a8 u11 z
    have u15 : ¬ v198 := fun z => c242 u6 z u12
    have u16 : ¬ v206 := fun z => c750 z u13 u14 a1
    have u17 : ¬ v254 := fun z => c763 a7 z u14 a1
    have u18 : ¬ v123 := fun z => c61 a6 z u16
    have u19 : v58 := fromNegation (fun z => c292 a2 u4 z u18)
    have u20 : v238 := fromNegation (fun z => c382 a3 u15 z u17)
    have u21 : ¬ v121 := fun z => c576 u19 z a4 a5
    have u22 : ¬ v252 := fun z => c270 u1 u20 z
    exact c386 u21 u22 u2 a1
  have c852 : v12 → v209 → (¬ v0) → (¬ v198) → v127 → (¬ v69) → v222 → (¬ v262) → v60 → (¬ v238) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : v254 := fromNegation (fun z => c382 a10 a3 a9 z)
    have u2 : v75 := fromNegation (fun z => c582 a8 z a3 a9)
    have u3 : v227 := fromNegation (fun z => c763 a6 u1 z a7)
    have u4 : ¬ v25 := fun z => c146 z u2 u0
    have u5 : ¬ v175 := fun z => c226 a4 z u3
    have u6 : v78 := fromNegation (fun z => c441 a0 a2 u4 z)
    exact c595 u6 a1 a5 u5
  have c853 : v60 → (¬ v103) → (¬ v0) → (¬ v249) → (¬ v173) → v141 → (¬ v262) → v209 → (¬ v250) → v54 → v57 → v23 → (¬ v96) → (¬ v106) → v226 → (¬ v172) → v128 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : ¬ v61 := fun z => c139 a11 z a16
    have u7 : ¬ v63 := fun z => c141 a11 z a5
    have u8 : ¬ v68 := fun z => c187 z u5 u2
    have u9 : ¬ v126 := fun z => c221 z u5 u2
    have u10 : v127 := fromNegation (fun z => c548 a10 u6 z a15)
    have u11 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v11 := fromNegation (fun z => c850 a1 z u7 a6 a4 a8 a10 a12 a13)
    have u14 : ¬ v35 := fun z => c153 z u10 u11
    have u15 : ¬ v174 := fun z => c225 u10 z a14
    have u16 : v24 := fromNegation (fun z => c410 u13 a2 z u8)
    have u17 : v2 := fromNegation (fun z => c411 u13 z u14 u9)
    have u18 : ¬ v37 := fun z => c130 u17 z a5
    have u19 : ¬ v69 := fun z => c142 u16 z u11
    have u20 : ¬ v104 := fun z => c552 a9 z u19 a4
    have u21 : ¬ v116 := fun z => c555 a10 z u19 a4
    have u22 : v222 := fromNegation (fun z => c581 a0 u19 a4 z)
    have u23 : ¬ v124 := fun z => c851 z a6 a2 a1 u19 u15 u20 u22 u10 a8 u21 a0
    have u24 : v12 := fromNegation (fun z => c317 z u23 u1 a6)
    have u25 : ¬ v123 := fun z => c683 z u23 u1 a6
    have u26 : v58 := fromNegation (fun z => c292 a2 u3 z u25)
    have u27 : ¬ v121 := fun z => c576 u26 z u19 u15
    have u28 : v252 := fromNegation (fun z => c386 u27 z u1 a6)
    have u29 : ¬ v143 := fun z => c233 z u22 u28
    have u30 : ¬ v238 := fun z => c270 u0 z u28
    have u31 : v198 := fromNegation (fun z => c852 u24 a7 a2 z u10 u19 u22 a6 a0 u30 a1)
    have u32 : ¬ v237 := fun z => c242 u5 u31 z
    have u33 : ¬ v75 := fun z => c559 z u31 u19 a4
    have u34 : v84 := fromNegation (fun z => c583 a0 z u32 a3)
    have u35 : ¬ v85 := fun z => c49 u33 z u12
    have u36 : v28 := fromNegation (fun z => c442 u24 a2 z u35)
    exact c495 u36 u34 u18 u29
  have c854 : (¬ v262) → (¬ v0) → v135 → (¬ v103) → (¬ v173) → (¬ v249) → v209 → (¬ v250) → v54 → v57 → (¬ v96) → (¬ v106) → v226 → (¬ v172) → (¬ v118) → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : ¬ v62 := fun z => c179 z a2 u2
    have u5 : v128 := fromNegation (fun z => c691 a2 u2 z a15)
    have u6 : v141 := fromNegation (fun z => c692 a2 u2 z u3)
    have u7 : ¬ v200 := fun z => c833 z
    have u8 : v60 := fromNegation (fun z => c849 a0 a1 u5 a3 a7 u6 a4 a13 a9 z a2 u4 a14 a10)
    have u9 : ¬ v23 := fun z => c853 u8 a3 a1 a5 a4 u6 a0 a6 a7 a8 a9 z a10 a11 a12 a13 u5
    have u10 : ¬ v11 := fun z => c409 z a1 u9 u4
    have u11 : ¬ v21 := fun z => c465 z u10 a3 u7
    have u12 : v238 := fromNegation (fun z => c847 a3 a1 a2 a4 z u9 u4)
    have u13 : ¬ v252 := fun z => c270 u0 u12 z
    exact c329 u11 u13 u1 a0
  have c855 : (¬ v103) → (¬ v0) → (¬ v215) → (¬ v252) → (¬ v135) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v121 := fromNegation (fun z => c386 z a3 u1 a5)
    have u4 : v158 := fromNegation (fun z => c391 z a3 u1 a5)
    have u5 : v134 := fromNegation (fun z => c707 u4 z u0 a2)
    have u6 : ¬ v200 := fun z => c833 z
    have u7 : ¬ v91 := fun z => c623 z u4 a0 u6
    have u8 : v87 := fromNegation (fun z => c643 u3 z a4 u6)
    have u9 : ¬ v52 := fun z => c155 z u8 u5
    exact c279 a1 u2 u9 u7
  have c856 : (¬ v103) → (¬ v0) → (¬ v238) → (¬ v262) → (¬ v216) → (¬ v198) → (¬ v135) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v87 := fromNegation (fun z => c377 z a6 a5 a2)
    have u4 : ¬ v93 := fun z => c634 z a0 a5 a2
    have u5 : v52 := fromNegation (fun z => c280 a1 u2 z u4)
    have u6 : v163 := fromNegation (fun z => c380 u4 z u1 a3)
    have u7 : v134 := fromNegation (fun z => c714 u6 z u0 a4)
    exact c155 u5 u3 u7
  have c857 : v62 → (¬ v0) → (¬ v173) → (¬ v154) → (¬ v69) → (¬ v250) → (¬ v237) → (¬ v216) → (¬ v262) → (¬ v249) → v57 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v116 := fun z => c555 a10 z a4 a2
    have u3 : ¬ v93 := fun z => c635 z u2 a6 a9
    have u4 : v163 := fromNegation (fun z => c380 u3 z u1 a8)
    have u5 : v134 := fromNegation (fun z => c714 u4 z u0 a7)
    have u6 : v152 := fromNegation (fun z => c716 u4 z a6 a5)
    have u7 : ¬ v23 := fun z => c140 z a0 u5
    have u8 : v65 := fromNegation (fun z => c295 a1 u7 z a3)
    exact c557 u8 u6 a4 a2
  have c858 : v62 → (¬ v0) → (¬ v173) → (¬ v96) → (¬ v262) → (¬ v154) → (¬ v237) → (¬ v250) → (¬ v135) → (¬ v216) → (¬ v249) → v57 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : ¬ v68 := fun z => c187 z u6 u3
    have u8 : ¬ v126 := fun z => c221 z u6 u3
    have u9 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u10 : ¬ v200 := fun z => c833 z
    have u11 : v69 := fromNegation (fun z => c857 a0 a1 a2 a5 z a7 a6 a9 a4 a10 a11)
    have u12 : ¬ v24 := fun z => c142 z u11 u9
    have u13 : ¬ v13 := fun z => c413 z a1 u12 u7
    have u14 : ¬ v12 := fun z => c444 z u13 a8 u10
    have u15 : ¬ v14 := fun z => c18 u13 z a8
    have u16 : ¬ v15 := fun z => c19 u15 z a5
    have u17 : v124 := fromNegation (fun z => c317 u14 z u2 a4)
    have u18 : v134 := fromNegation (fun z => c318 u13 z u0 u1)
    have u19 : v163 := fromNegation (fun z => c322 u16 z u2 a4)
    have u20 : v116 := fromNegation (fun z => c670 u17 z a6 a7)
    have u21 : v152 := fromNegation (fun z => c716 u19 z a6 a7)
    have u22 : ¬ v23 := fun z => c140 z a0 u18
    have u23 : v61 := fromNegation (fun z => c294 a1 u22 z u8)
    have u24 : ¬ v90 := fun z => c600 z u21 a3 a2
    have u25 : ¬ v127 := fun z => c173 u23 z u9
    have u26 : v52 := fromNegation (fun z => c278 a1 u4 z u24)
    have u27 : v86 := fromNegation (fun z => c609 u20 z u25 a2)
    have u28 : ¬ v87 := fun z => c155 u26 z u18
    have u29 : v9 := fromNegation (fun z => c312 z u28 a8 u10)
    exact c403 u29 u27 a1 u12
  have c859 : (¬ v103) → (¬ v0) → (¬ v216) → (¬ v262) → (¬ v96) → (¬ v215) → v226 → (¬ v172) → (¬ v178) → v244 → (¬ v80) → v55 → (¬ v1) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v257 := fromNegation (fun z => c111 z u7 u2)
    have u9 : ¬ v200 := fun z => c247 u6 z a9
    have u10 : v54 := fromNegation (fun z => c283 a1 u4 z a0)
    have u11 : v31 := fromNegation (fun z => c298 a12 z a0 u9)
    have u12 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u13 : ¬ v118 := fun z => c58 a0 z u9
    have u14 : ¬ v106 := fun z => c59 a0 z u9
    have u15 : v57 := fromNegation (fun z => c289 a1 u4 z u13)
    have u16 : v209 := fromNegation (fun z => c384 u14 z u2 a3)
    have u17 : ¬ v173 := fun z => c846 u11 a1 u10 a3 a2 a9 a0 u14 z u15 a7 a8 a10 a11 u13
    have u18 : v221 := fromNegation (fun z => c726 u6 u3 u17 z)
    have u19 : ¬ v249 := fun z => c267 u18 z u8
    have u20 : ¬ v250 := fun z => c268 u18 z u7
    have u21 : ¬ v135 := fun z => c854 a3 a1 z a0 u17 u19 u16 u20 u10 u15 a4 u14 a6 a7 u13 a8
    have u22 : v252 := fromNegation (fun z => c855 a0 a1 a5 z u21 a3)
    have u23 : ¬ v154 := fun z => c71 u21 z u9
    have u24 : ¬ v238 := fun z => c270 u1 z u22
    have u25 : v198 := fromNegation (fun z => c856 a0 a1 u24 a3 a2 z u21)
    have u26 : ¬ v237 := fun z => c242 u6 u25 z
    have u27 : ¬ v239 := fun z => c244 u6 u25 z
    have u28 : ¬ v62 := fun z => c858 z a1 u17 a4 a3 u23 u26 u20 u21 a2 u19 u15
    have u29 : v52 := fromNegation (fun z => c34 z u10 u28)
    have u30 : v23 := fromNegation (fun z => c349 z u28 u21 u9)
    have u31 : ¬ v60 := fun z => c580 z u28 u21 u9
    have u32 : v125 := fromNegation (fun z => c293 a1 u4 u31 z)
    have u33 : v124 := fromNegation (fun z => c373 u31 z u2 a3)
    have u34 : ¬ v15 := fun z => c445 z a1 u4 u31
    have u35 : v223 := fromNegation (fun z => c666 u33 a4 u17 z)
    have u36 : v116 := fromNegation (fun z => c670 u33 z u26 u20)
    have u37 : v246 := fromNegation (fun z => c684 u32 a0 u9 z)
    have u38 : v255 := fromNegation (fun z => c767 u37 u27 z a3)
    have u39 : ¬ v143 := fun z => c234 z u35 u38
    have u40 : v163 := fromNegation (fun z => c322 u34 z u2 a3)
    have u41 : v63 := fromNegation (fun z => c554 u15 u36 z u39)
    have u42 : v69 := fromNegation (fun z => c555 u15 u36 z u17)
    have u43 : v134 := fromNegation (fun z => c714 u40 z u0 a2)
    have u44 : ¬ v141 := fun z => c141 u30 u41 z
    have u45 : ¬ v24 := fun z => c142 z u42 u12
    have u46 : ¬ v87 := fun z => c155 u29 z u43
    have u47 : v9 := fromNegation (fun z => c312 z u46 u21 u9)
    have u48 : ¬ v86 := fun z => c403 u47 z a1 u45
    have u49 : v127 := fromNegation (fun z => c609 u36 u48 z u17)
    exact c69 u49 u44 u12
  have c860 : (¬ v135) → (¬ v13) → (¬ v198) → (¬ v262) → False := fun a0 a1 a2 a3 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v238 := fromNegation (fun z => c319 a1 a0 a2 z)
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : ¬ v252 := fun z => c270 u0 u2 z
    have u5 : v21 := fromNegation (fun z => c329 z u4 u1 a3)
    exact c466 u5 a1 a0 u3
  have c861 : (¬ v262) → (¬ v0) → v69 → (¬ v96) → v222 → (¬ v238) → (¬ v198) → v106 → (¬ v71) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u5 : ¬ v200 := fun z => c833 z
    have u6 : ¬ v24 := fun z => c142 z a2 u4
    have u7 : ¬ v17 := fun z => c427 z a1 u6 a8
    have u8 : ¬ v19 := fun z => c20 u7 z u5
    have u9 : v254 := fromNegation (fun z => c324 u7 a6 a5 z)
    have u10 : v209 := fromNegation (fun z => c327 u8 z u0 a0)
    have u11 : v175 := fromNegation (fun z => c654 a7 u10 a3 z)
    have u12 : v227 := fromNegation (fun z => c763 a4 u9 z a0)
    exact c191 a2 u11 u12
  have c862 : (¬ v262) → (¬ v175) → (¬ v0) → (¬ v69) → v124 → (¬ v96) → v106 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v60 := fun z => c588 z a4 a3 a1
    have u3 : ¬ v209 := fun z => c654 a6 z a5 a1
    have u4 : v19 := fromNegation (fun z => c327 z u3 u0 a0)
    exact c448 u4 a2 u1 u2
  have c863 : (¬ v262) → (¬ v173) → (¬ v0) → v108 → v124 → (¬ v96) → v106 → (¬ v98) → v104 → v226 → (¬ v172) → v103 → (¬ v178) → (¬ v13) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : ¬ v126 := fun z => c221 z u5 u2
    have u7 : ¬ v198 := fun z => c604 a11 z a5 a1
    have u8 : v222 := fromNegation (fun z => c637 a6 a5 a1 z)
    have u9 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u10 : v135 := fromNegation (fun z => c860 z a13 u7 a0)
    have u11 : ¬ v87 := fun z => c202 z u10 u2
    have u12 : v52 := fromNegation (fun z => c277 a2 u3 z u11)
    have u13 : v128 := fromNegation (fun z => c691 u10 u2 z a12)
    have u14 : v141 := fromNegation (fun z => c692 u10 u2 z u4)
    have u15 : ¬ v86 := fun z => c154 u12 z u13
    have u16 : v127 := fromNegation (fun z => c597 a11 u15 z a10)
    have u17 : ¬ v61 := fun z => c173 z u16 u9
    have u18 : ¬ v174 := fun z => c225 u16 z a9
    have u19 : v23 := fromNegation (fun z => c294 a2 z u17 u6)
    have u20 : ¬ v204 := fun z => c630 a8 z a5 u18
    have u21 : ¬ v63 := fun z => c141 u19 z u14
    have u22 : v252 := fromNegation (fun z => c399 u20 z u1 a0)
    have u23 : ¬ v143 := fun z => c233 z u8 u22
    have u24 : ¬ v238 := fun z => c270 u0 z u22
    have u25 : v181 := fromNegation (fun z => c638 a6 a7 z u24)
    have u26 : ¬ v71 := fun z => c558 z u25 u21 u23
    have u27 : ¬ v69 := fun z => c861 a0 a2 z a5 u8 u24 u7 a6 u26
    have u28 : v175 := fromNegation (fun z => c862 a0 z a2 u27 a4 a5 a6)
    have u29 : ¬ v227 := fun z => c226 u16 u28 z
    have u30 : ¬ v254 := fun z => c763 u8 z u29 a0
    have u31 : v17 := fromNegation (fun z => c324 z u7 u24 u30)
    have u32 : v57 := fromNegation (fun z => c426 u31 a2 u3 z)
    have u33 : ¬ v116 := fun z => c554 u32 z u21 u23
    exact c680 a3 u33 u24 u30
  have c864 : (¬ v0) → (¬ v178) → v135 → v86 → False := fun a0 a1 a2 a3 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v87 := fun z => c202 z a2 u0
    have u3 : v52 := fromNegation (fun z => c277 a0 u1 z u2)
    have u4 : v128 := fromNegation (fun z => c691 a2 u0 z a1)
    exact c154 u3 a3 u4
  have c865 : (¬ v262) → (¬ v0) → (¬ v178) → (¬ v172) → v244 → v226 → (¬ v216) → (¬ v215) → (¬ v80) → (¬ v110) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : ¬ v1 := fun z => c11 a1 z u2
    have u8 : v182 := fromNegation (fun z => c82 u4 z u1)
    have u9 : ¬ v95 := fun z => c208 z u4 u1
    have u10 : ¬ v200 := fun z => c247 u4 z a4
    have u11 : v53 := fromNegation (fun z => c282 a1 u2 z u9)
    have u12 : v55 := fromNegation (fun z => c288 a1 u2 z a9)
    have u13 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u14 : ¬ v96 := fun z => c160 u11 z u13
    have u15 : ¬ v98 := fun z => c163 u11 z u8
    have u16 : v103 := fromNegation (fun z => c859 z a1 a6 a0 u14 a7 a5 a3 a2 a4 a8 u12 u7)
    have u17 : ¬ v54 := fun z => c165 z u16 u1
    have u18 : v104 := fromNegation (fun z => c284 a1 u2 u17 z)
    have u19 : v106 := fromNegation (fun z => c285 a1 u2 u17 z)
    have u20 : v108 := fromNegation (fun z => c287 a1 u2 u17 z)
    have u21 : ¬ v13 := fun z => c412 z a1 u2 u17
    have u22 : v97 := fromNegation (fun z => c613 u16 u1 z a2)
    have u23 : v124 := fromNegation (fun z => c681 u20 z u0 a0)
    have u24 : v173 := fromNegation (fun z => c863 a0 z a1 u20 u23 u14 u19 u15 u18 a5 a3 u16 a2 u21)
    have u25 : ¬ v177 := fun z => c161 u11 u22 z
    have u26 : v229 := fromNegation (fun z => c727 u4 u1 u25 z)
    have u27 : ¬ v127 := fun z => c835 a4 z u24
    have u28 : ¬ v250 := fun z => c273 u26 z u5
    have u29 : v86 := fromNegation (fun z => c597 u16 z u27 a3)
    have u30 : v221 := fromNegation (fun z => c759 u6 a4 z u28)
    have u31 : ¬ v135 := fun z => c864 a1 a2 z u29
    have u32 : ¬ v138 := fun z => c72 u31 z u10
    have u33 : ¬ v111 := fun z => c169 u12 z u30
    have u34 : v246 := fromNegation (fun z => c321 u21 u31 u10 z)
    have u35 : v209 := fromNegation (fun z => c389 u32 z u0 a0)
    have u36 : v223 := fromNegation (fun z => c657 u19 u35 u33 z)
    have u37 : v198 := fromNegation (fun z => c860 u31 u21 z a0)
    have u38 : ¬ v239 := fun z => c244 u4 u37 z
    have u39 : ¬ v255 := fun z => c257 u24 u36 z
    exact c767 u34 u38 u39 a0
  have c866 : v209 → (¬ v239) → v106 → v173 → (¬ v262) → (¬ v135) → v53 → (¬ v69) → v88 → (¬ v237) → v244 → (¬ v172) → v0 → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v70 := fromNegation (fun z => c38 a6 z a13)
    have u8 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u9 : ¬ v24 := fun z => c116 a12 z u7
    have u10 : ¬ v6 := fun z => c133 z a6 a13
    have u11 : ¬ v177 := fun z => c161 a6 a13 z
    have u12 : ¬ v200 := fun z => c247 u4 z a10
    have u13 : ¬ v29 := fun z => c469 z a8 u9 a7
    have u14 : ¬ v38 := fun z => c483 z u9 a7 a11
    have u15 : v229 := fromNegation (fun z => c727 u4 u2 u11 z)
    have u16 : ¬ v23 := fun z => c22 u3 z u13
    have u17 : ¬ v213 := fun z => c84 a3 u11 z
    have u18 : ¬ v249 := fun z => c272 u15 z u8
    have u19 : ¬ v250 := fun z => c273 u15 z u5
    have u20 : v62 := fromNegation (fun z => c349 u16 z a5 u12)
    have u21 : v152 := fromNegation (fun z => c365 u14 z a9 u18)
    have u22 : v134 := fromNegation (fun z => c690 u21 z u0 u17)
    have u23 : v221 := fromNegation (fun z => c759 u6 a10 z u19)
    have u24 : v63 := fromNegation (fun z => c47 u20 z u22)
    have u25 : ¬ v143 := fun z => c181 u24 z u23
    have u26 : ¬ v36 := fun z => c473 z u22 u9 a7
    have u27 : v2 := fromNegation (fun z => c301 z u26 a5 u12)
    have u28 : v246 := fromNegation (fun z => c364 u26 a5 u12 z)
    have u29 : v255 := fromNegation (fun z => c767 u28 a1 z a4)
    have u30 : ¬ v223 := fun z => c257 a3 z u29
    have u31 : v111 := fromNegation (fun z => c657 a2 a0 z u30)
    have u32 : ¬ v55 := fun z => c169 z u31 u23
    have u33 : ¬ v37 := fun z => c415 u27 z u10 u32
    have u34 : ¬ v13 := fun z => c420 z u22 u10 u32
    have u35 : ¬ v5 := fun z => c439 z u34 a5 u12
    have u36 : ¬ v51 := fun z => c543 z u33 u25 u30
    exact c308 u35 u36 u1 a4
  have c867 : v244 → v96 → v173 → False := fun a0 a1 a2 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : ¬ v221 := fun z => c211 a1 a2 z
    have u7 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u8 : v250 := fromNegation (fun z => c759 u5 a0 u6 z)
    have u9 : ¬ v213 := fun z => c209 a1 u7 z
    have u10 : ¬ v229 := fun z => c273 z u8 u4
    exact c741 u1 u0 u9 u10
  have c868 : (¬ v135) → (¬ v6) → v109 → (¬ v54) → v173 → v198 → (¬ v262) → (¬ v29) → (¬ v143) → (¬ v24) → (¬ v69) → v221 → (¬ v213) → v209 → v53 → v88 → v244 → (¬ v172) → v0 → v97 → (¬ v38) → (¬ v249) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v237 := fun z => c242 u2 a5 z
    have u4 : ¬ v239 := fun z => c244 u2 a5 z
    have u5 : ¬ v200 := fun z => c247 u2 z a16
    have u6 : v152 := fromNegation (fun z => c365 a20 z u3 a21)
    have u7 : v134 := fromNegation (fun z => c690 u6 z u0 a12)
    have u8 : ¬ v106 := fun z => c866 a13 u4 z a4 a6 a0 a14 a10 a15 u3 a16 a17 a18 a19
    have u9 : ¬ v5 := fun z => c435 z a1 a3 u8
    have u10 : ¬ v36 := fun z => c473 z u7 a9 a10
    have u11 : v2 := fromNegation (fun z => c301 z u10 a0 u5)
    have u12 : v51 := fromNegation (fun z => c308 u9 z u1 a6)
    have u13 : v246 := fromNegation (fun z => c364 u10 a0 u5 z)
    have u14 : v255 := fromNegation (fun z => c767 u13 u4 z a6)
    have u15 : v1 := fromNegation (fun z => c12 z u11 a7)
    have u16 : ¬ v32 := fun z => c127 u15 z a2
    have u17 : ¬ v223 := fun z => c257 a4 z u14
    have u18 : v111 := fromNegation (fun z => c542 u12 u16 z u17)
    have u19 : v37 := fromNegation (fun z => c543 u12 z a8 u17)
    have u20 : ¬ v55 := fun z => c169 z u18 a11
    exact c415 u11 u19 a1 u20
  have c869 : (¬ v135) → (¬ v152) → (¬ v54) → (¬ v238) → (¬ v6) → (¬ v38) → (¬ v198) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v2 := fromNegation (fun z => c303 z a5 a1 a3)
    have u1 : v36 := fromNegation (fun z => c362 z a0 a6 a3)
    exact c404 u0 u1 a4 a2
  have c870 : (¬ v135) → (¬ v54) → (¬ v215) → (¬ v262) → v173 → v90 → v109 → v209 → v244 → (¬ v172) → v0 → v97 → (¬ v142) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u2)
    have u9 : ¬ v200 := fun z => c247 u5 z a8
    have u10 : ¬ v96 := fun z => c867 a8 z a4
    have u11 : v53 := fromNegation (fun z => c342 u4 z u10 a9)
    have u12 : v70 := fromNegation (fun z => c38 u11 z a11)
    have u13 : ¬ v24 := fun z => c116 a10 z u12
    have u14 : ¬ v6 := fun z => c133 z u11 a11
    have u15 : ¬ v177 := fun z => c161 u11 a11 z
    have u16 : v229 := fromNegation (fun z => c727 u5 u3 u15 z)
    have u17 : ¬ v213 := fun z => c84 a4 u15 z
    have u18 : ¬ v249 := fun z => c272 u16 z u8
    have u19 : ¬ v250 := fun z => c273 u16 z u6
    have u20 : v221 := fromNegation (fun z => c759 u7 a8 z u19)
    have u21 : ¬ v69 := fun z => c189 z a4 u20
    have u22 : ¬ v38 := fun z => c483 z u13 u21 a9
    have u23 : ¬ v52 := fun z => c547 z a5 u21 a9
    have u24 : ¬ v29 := fun z => c21 u4 z u23
    have u25 : v88 := fromNegation (fun z => c335 u4 u23 z a12)
    have u26 : ¬ v143 := fun z => c206 u25 z u20
    have u27 : ¬ v198 := fun z => c868 a0 u14 a6 a1 a4 z a3 u24 u26 u13 u21 u20 u17 a7 u11 u25 a8 a9 a10 a11 u22 u18
    have u28 : v237 := fromNegation (fun z => c96 u27 u3 z)
    have u29 : ¬ v152 := fun z => c207 a5 z u28
    have u30 : v238 := fromNegation (fun z => c869 a0 u29 a1 z u14 u22 u27)
    have u31 : ¬ v252 := fun z => c270 u1 u30 z
    have u32 : v50 := fromNegation (fun z => c372 z u31 u2 a3)
    have u33 : v158 := fromNegation (fun z => c391 z u31 u2 a3)
    have u34 : v36 := fromNegation (fun z => c536 u32 z a0 u9)
    have u35 : v134 := fromNegation (fun z => c707 u33 z u0 a2)
    exact c473 u34 u35 u13 u21
  have c871 : (¬ v135) → v97 → (¬ v69) → v0 → (¬ v215) → (¬ v252) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v95 := fun z => c208 z u4 u2
    have u6 : v50 := fromNegation (fun z => c372 z a5 u1 a6)
    have u7 : v158 := fromNegation (fun z => c391 z a5 u1 a6)
    have u8 : v134 := fromNegation (fun z => c707 u7 z u0 a4)
    have u9 : ¬ v200 := fun z => c833 z
    have u10 : v36 := fromNegation (fun z => c536 u6 z a0 u9)
    have u11 : v53 := fromNegation (fun z => c468 u10 u3 z u5)
    have u12 : v24 := fromNegation (fun z => c473 u10 u8 z a2)
    have u13 : v70 := fromNegation (fun z => c38 u11 z a1)
    exact c116 a3 u12 u13
  have c872 : (¬ v135) → (¬ v152) → (¬ v54) → v0 → (¬ v172) → (¬ v69) → (¬ v198) → v97 → (¬ v215) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v95 := fun z => c208 z u3 u1
    have u5 : v252 := fromNegation (fun z => c871 a0 a7 a5 a3 a8 z a9)
    have u6 : ¬ v238 := fun z => c270 u0 z u5
    have u7 : v36 := fromNegation (fun z => c362 z a0 a6 u6)
    have u8 : v53 := fromNegation (fun z => c468 u7 u2 z u4)
    have u9 : v70 := fromNegation (fun z => c38 u8 z a7)
    have u10 : ¬ v24 := fun z => c116 a3 z u9
    have u11 : ¬ v6 := fun z => c133 z u8 a7
    have u12 : ¬ v38 := fun z => c483 z u10 a5 a4
    exact c869 a0 a1 a2 u6 u11 u12 a6
  have c873 : (¬ v262) → v254 → v106 → (¬ v96) → v69 → v209 → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v222 := fromNegation (fun z => c637 a2 a3 a6 z)
    have u1 : v175 := fromNegation (fun z => c654 a2 a5 a3 z)
    have u2 : v227 := fromNegation (fun z => c763 u0 a1 z a0)
    exact c191 a4 u1 u2
  have c874 : (¬ v106) → (¬ v227) → v97 → (¬ v173) → (¬ v96) → (¬ v31) → v254 → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v167 := fromNegation (fun z => c83 u3 z u1)
    have u6 : ¬ v193 := fun z => c92 u0 z u2
    have u7 : ¬ v208 := fun z => c251 u5 z u4
    have u8 : ¬ v222 := fun z => c763 z a6 a1 a7
    have u9 : ¬ v195 := fun z => c94 u6 z u7
    have u10 : v30 := fromNegation (fun z => c357 z a4 a3 u8)
    have u11 : ¬ v210 := fun z => c752 z u9 a1 a7
    have u12 : ¬ v1 := fun z => c124 z u10 a2
    exact c300 u12 a5 a0 u11
  have c875 : (¬ v262) → v97 → (¬ v31) → v69 → (¬ v173) → v87 → (¬ v198) → (¬ v135) → (¬ v238) → (¬ v216) → (¬ v54) → v209 → (¬ v154) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : ¬ v158 := fun z => c77 a12 z a8
    have u8 : ¬ v95 := fun z => c208 z u6 u3
    have u9 : v36 := fromNegation (fun z => c362 z a7 a6 a8)
    have u10 : v254 := fromNegation (fun z => c387 a7 a6 a8 z)
    have u11 : v53 := fromNegation (fun z => c468 u9 u4 z u8)
    have u12 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u13 : ¬ v6 := fun z => c133 z u11 a1
    have u14 : ¬ v96 := fun z => c160 u11 z u12
    have u15 : ¬ v106 := fun z => c873 a0 u10 z u14 a3 a11 a4
    have u16 : v227 := fromNegation (fun z => c874 u15 z a1 a4 u14 a2 u10 a0)
    have u17 : ¬ v175 := fun z => c191 a3 z u16
    have u18 : ¬ v15 := fun z => c447 z u13 a10 u15
    have u19 : v163 := fromNegation (fun z => c322 u18 z u2 a0)
    have u20 : ¬ v93 := fun z => c646 z u19 u14 u17
    have u21 : v134 := fromNegation (fun z => c714 u19 z u0 a9)
    have u22 : v239 := fromNegation (fun z => c715 u19 a7 a6 z)
    have u23 : ¬ v52 := fun z => c155 z a5 u21
    have u24 : ¬ v255 := fun z => c271 u1 u22 z
    have u25 : v91 := fromNegation (fun z => c337 u4 u23 z u7)
    have u26 : v164 := fromNegation (fun z => c338 u4 u23 u20 z)
    have u27 : ¬ v159 := fun z => c645 u25 z u14 u17
    exact c724 u26 u27 u24 a0
  have c876 : (¬ v135) → (¬ v54) → v209 → v97 → (¬ v262) → v226 → (¬ v215) → (¬ v198) → (¬ v173) → (¬ v31) → v87 → (¬ v216) → (¬ v154) → v0 → (¬ v172) → v90 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v167 := fromNegation (fun z => c83 u6 z u3)
    have u9 : ¬ v193 := fun z => c92 u0 z u5
    have u10 : v237 := fromNegation (fun z => c96 a7 u3 z)
    have u11 : ¬ v152 := fun z => c207 a15 z u10
    have u12 : ¬ v95 := fun z => c208 z u6 u3
    have u13 : ¬ v208 := fun z => c251 u8 z u7
    have u14 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u15 : ¬ v200 := fun z => c833 z
    have u16 : v69 := fromNegation (fun z => c872 a0 u11 a1 a13 a14 z a7 a3 a6 a4)
    have u17 : v238 := fromNegation (fun z => c875 a4 a3 a9 u16 a8 a10 a7 a0 z a11 a1 a2 a12)
    have u18 : ¬ v195 := fun z => c94 u9 z u13
    have u19 : ¬ v24 := fun z => c142 z u16 u14
    have u20 : ¬ v252 := fun z => c270 u1 u17 z
    have u21 : v21 := fromNegation (fun z => c329 z u20 u2 a4)
    have u22 : v50 := fromNegation (fun z => c372 z u20 u2 a4)
    have u23 : v158 := fromNegation (fun z => c391 z u20 u2 a4)
    have u24 : v204 := fromNegation (fun z => c399 z u20 u2 a4)
    have u25 : v36 := fromNegation (fun z => c536 u22 z a0 u15)
    have u26 : v134 := fromNegation (fun z => c707 u23 z u0 a6)
    have u27 : v206 := fromNegation (fun z => c773 u24 a1 u25 u19 a5 a3 u26 z)
    have u28 : v53 := fromNegation (fun z => c468 u25 u4 z u12)
    have u29 : v227 := fromNegation (fun z => c750 u27 u18 z a4)
    have u30 : ¬ v6 := fun z => c133 z u28 a3
    have u31 : ¬ v96 := fun z => c160 u28 z u14
    have u32 : ¬ v175 := fun z => c191 u16 z u29
    have u33 : v106 := fromNegation (fun z => c464 u21 u30 a1 z)
    exact c654 u33 a2 u31 u32
  have c877 : (¬ v262) → (¬ v127) → (¬ v237) → (¬ v53) → (¬ v46) → (¬ v173) → (¬ v6) → (¬ v250) → v2 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v95 := fun z => c208 z u2 u1
    have u4 : ¬ v35 := fun z => c402 a8 z a6 a3
    have u5 : ¬ v4 := fun z => c407 z a6 a3 u3
    have u6 : ¬ v47 := fun z => c510 z u4 a1 a5
    have u7 : ¬ v51 := fun z => c544 z u6 a2 a7
    have u8 : ¬ v5 := fun z => c15 u5 z a4
    exact c308 u8 u7 u0 a0
  have c878 : (¬ v262) → (¬ v53) → v109 → (¬ v173) → (¬ v52) → (¬ v154) → (¬ v250) → (¬ v111) → (¬ v237) → v2 → (¬ v249) → (¬ v36) → v198 → (¬ v10) → (¬ v135) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v29 := fun z => c21 u2 z a4
    have u6 : ¬ v23 := fun z => c22 u2 z u5
    have u7 : ¬ v95 := fun z => c208 z u4 u1
    have u8 : ¬ v126 := fun z => c221 z u4 u1
    have u9 : v86 := fromNegation (fun z => c330 u2 a4 z u8)
    have u10 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v1 := fromNegation (fun z => c12 z a9 u5)
    have u13 : ¬ v32 := fun z => c127 u12 z a2
    have u14 : ¬ v127 := fun z => c200 u9 z u10
    have u15 : v62 := fromNegation (fun z => c349 u6 z a14 u11)
    have u16 : ¬ v7 := fun z => c405 z u15 a13 u7
    have u17 : ¬ v43 := fun z => c502 z a12 u13 a7
    have u18 : ¬ v38 := fun z => c28 a11 z u17
    have u19 : ¬ v46 := fun z => c30 u17 z u11
    have u20 : v152 := fromNegation (fun z => c365 u18 z a8 a10)
    have u21 : v6 := fromNegation (fun z => c877 a0 u14 a8 a1 u19 a3 z a6 a9)
    have u22 : ¬ v55 := fun z => c135 u21 z a2
    have u23 : ¬ v47 := fun z => c507 z u2 u22 a7
    have u24 : ¬ v51 := fun z => c544 z u23 a8 a6
    have u25 : ¬ v65 := fun z => c556 z u20 u22 a7
    have u26 : v5 := fromNegation (fun z => c308 z u24 u0 a0)
    exact c437 u26 u16 u25 a5
  have c879 : (¬ v262) → v89 → v103 → (¬ v172) → (¬ v135) → v109 → (¬ v54) → v97 → v226 → (¬ v215) → (¬ v31) → (¬ v216) → v0 → v244 → (¬ v142) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v90 := fromNegation (fun z => c50 z a2 a4)
    have u8 : v87 := fromNegation (fun z => c51 z a2 a4)
    have u9 : v257 := fromNegation (fun z => c111 z u6 u1)
    have u10 : ¬ v95 := fun z => c208 z u5 u2
    have u11 : ¬ v200 := fun z => c247 u5 z a13
    have u12 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u13 : ¬ v154 := fun z => c71 a4 z u11
    have u14 : ¬ v138 := fun z => c72 a4 z u11
    have u15 : v209 := fromNegation (fun z => c389 u14 z u1 a0)
    have u16 : ¬ v173 := fun z => c870 a4 a6 a9 a0 z u7 a5 u15 a13 a3 a12 a7 a14
    have u17 : v198 := fromNegation (fun z => c876 a4 a6 u15 a7 a0 a8 a9 z u16 a10 u8 a11 u13 a12 a3 u7)
    have u18 : ¬ v237 := fun z => c242 u5 u17 z
    have u19 : ¬ v239 := fun z => c244 u5 u17 z
    have u20 : v96 := fromNegation (fun z => c604 a2 u17 z u16)
    have u21 : v221 := fromNegation (fun z => c726 u5 u2 u16 z)
    have u22 : ¬ v10 := fun z => c138 z u20 u12
    have u23 : ¬ v53 := fun z => c160 z u20 u12
    have u24 : ¬ v213 := fun z => c209 u20 u12 z
    have u25 : ¬ v249 := fun z => c267 u21 z u9
    have u26 : ¬ v250 := fun z => c268 u21 z u6
    have u27 : v168 := fromNegation (fun z => c339 u3 u23 u10 z)
    have u28 : ¬ v36 := fun z => c468 z u3 u23 u10
    have u29 : v223 := fromNegation (fun z => c733 u27 u15 u16 z)
    have u30 : v2 := fromNegation (fun z => c301 z u28 a4 u11)
    have u31 : v246 := fromNegation (fun z => c364 u28 a4 u11 z)
    have u32 : v255 := fromNegation (fun z => c767 u31 u19 z a0)
    have u33 : ¬ v111 := fun z => c219 z u29 u32
    have u34 : ¬ v143 := fun z => c234 z u29 u32
    have u35 : v88 := fromNegation (fun z => c602 a2 u17 z u34)
    have u36 : v52 := fromNegation (fun z => c878 a0 u23 a5 u16 z u13 u26 u33 u18 u30 u25 u28 u17 u22 a4)
    have u37 : ¬ v6 := fun z => c132 z u36 a1
    have u38 : ¬ v134 := fun z => c155 u36 u8 z
    have u39 : ¬ v141 := fun z => c156 u36 u35 z
    have u40 : ¬ v35 := fun z => c402 u30 z u37 u23
    have u41 : ¬ v152 := fun z => c690 z u38 u0 u24
    have u42 : ¬ v127 := fun z => c69 z u39 u12
    have u43 : v38 := fromNegation (fun z => c365 z u41 u18 u25)
    have u44 : ¬ v43 := fun z => c494 z u40 u42 a3
    exact c28 u28 u43 u44
  have c880 : (¬ v262) → v221 → v103 → (¬ v142) → v198 → (¬ v173) → v0 → v141 → v89 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v95 := fun z => c208 z u4 u1
    have u6 : ¬ v126 := fun z => c221 z u4 u1
    have u7 : ¬ v239 := fun z => c244 u4 a4 z
    have u8 : v96 := fromNegation (fun z => c604 a2 a4 z a5)
    have u9 : v127 := fromNegation (fun z => c687 a9 a4 z a5)
    have u10 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : ¬ v53 := fun z => c160 z u8 u10
    have u13 : ¬ v86 := fun z => c200 z u9 u10
    have u14 : v52 := fromNegation (fun z => c330 u2 z u13 u6)
    have u15 : v168 := fromNegation (fun z => c339 u2 u12 u5 z)
    have u16 : v64 := fromNegation (fun z => c35 u14 z a8)
    have u17 : ¬ v23 := fun z => c114 a6 z u16
    have u18 : ¬ v6 := fun z => c132 z u14 a8
    have u19 : ¬ v88 := fun z => c156 u14 z a7
    have u20 : ¬ v4 := fun z => c407 z u18 u12 u5
    have u21 : v143 := fromNegation (fun z => c602 a2 a4 u19 z)
    have u22 : ¬ v63 := fun z => c181 z u21 a1
    have u23 : ¬ v43 := fun z => c488 z u17 u22 a3
    have u24 : ¬ v46 := fun z => c30 u23 z u11
    have u25 : v246 := fromNegation (fun z => c306 u20 u23 u11 z)
    have u26 : v209 := fromNegation (fun z => c307 u20 u24 z u0)
    have u27 : v223 := fromNegation (fun z => c733 u15 u26 a5 z)
    have u28 : v255 := fromNegation (fun z => c767 u25 u7 z a0)
    exact c234 u21 u27 u28
  have c881 : v209 → (¬ v238) → v106 → v69 → (¬ v198) → v237 → (¬ v262) → (¬ v96) → (¬ v173) → (¬ v61) → (¬ v23) → (¬ v98) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : v181 := fromNegation (fun z => c638 a2 a11 z a1)
    have u1 : ¬ v254 := fun z => c873 a6 z a2 a7 a3 a0 a8
    have u2 : ¬ v129 := fun z => c230 z u0 a5
    have u3 : v43 := fromNegation (fun z => c368 z a4 a1 u1)
    exact c487 u3 a10 a9 u2
  have c882 : (¬ v43) → v97 → (¬ v106) → v51 → v127 → (¬ v173) → (¬ v31) → (¬ v96) → (¬ v262) → (¬ v198) → (¬ v238) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : v4 := fromNegation (fun z => c304 z a0 a9 a10)
    have u1 : v254 := fromNegation (fun z => c368 a0 a9 a10 z)
    have u2 : v227 := fromNegation (fun z => c874 a2 z a1 a5 a7 a6 u1 a8)
    have u3 : v1 := fromNegation (fun z => c14 z u0 a6)
    have u4 : ¬ v30 := fun z => c124 u3 z a1
    have u5 : ¬ v175 := fun z => c226 a4 z u2
    exact c539 a3 u4 a7 u5
  have c883 : (¬ v262) → v168 → (¬ v31) → (¬ v96) → v69 → v237 → (¬ v238) → v97 → (¬ v61) → (¬ v23) → (¬ v88) → (¬ v172) → (¬ v142) → v127 → (¬ v173) → (¬ v198) → (¬ v54) → (¬ v6) → v209 → (¬ v98) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v167 := fromNegation (fun z => c83 u6 z u3)
    have u9 : ¬ v193 := fun z => c92 u0 z u5
    have u10 : ¬ v208 := fun z => c251 u8 z u7
    have u11 : v103 := fromNegation (fun z => c358 a2 z a15 a6)
    have u12 : v252 := fromNegation (fun z => c397 a15 a6 z u2)
    have u13 : ¬ v204 := fun z => c745 z u12 u0 a20
    have u14 : v233 := fromNegation (fun z => c746 a18 u0 u5 z)
    have u15 : ¬ v106 := fun z => c881 a18 a6 z a4 a15 a5 a0 a3 a14 a8 a9 a19
    have u16 : ¬ v195 := fun z => c94 u9 z u10
    have u17 : ¬ v149 := fun z => c240 z u14 u7
    have u18 : v104 := fromNegation (fun z => c345 u4 a16 z u13)
    have u19 : ¬ v5 := fun z => c435 z a17 a16 u15
    have u20 : v89 := fromNegation (fun z => c612 u11 u3 z u17)
    have u21 : v51 := fromNegation (fun z => c308 u19 z u2 a0)
    have u22 : v43 := fromNegation (fun z => c882 z a7 u15 u21 a13 a14 a2 a3 a0 a15 a6)
    have u23 : v129 := fromNegation (fun z => c487 u22 a9 a8 z)
    have u24 : v63 := fromNegation (fun z => c488 u22 a9 z a12)
    have u25 : v29 := fromNegation (fun z => c492 u22 z a10 a12)
    have u26 : ¬ v1 := fun z => c122 z u25 u20
    have u27 : ¬ v181 := fun z => c230 u23 z a5
    have u28 : v210 := fromNegation (fun z => c300 u26 a2 u15 z)
    have u29 : v239 := fromNegation (fun z => c734 a1 a18 u27 z)
    have u30 : v227 := fromNegation (fun z => c752 u28 u16 z a0)
    have u31 : ¬ v146 := fun z => c183 u24 z u30
    have u32 : ¬ v255 := fun z => c271 u1 u29 z
    have u33 : ¬ v205 := fun z => c650 u18 z a10 u31
    exact c753 u28 u33 u32 a0
  have c884 : v209 → v69 → (¬ v54) → (¬ v96) → v52 → (¬ v262) → (¬ v6) → (¬ v31) → v237 → v97 → (¬ v172) → (¬ v142) → (¬ v173) → (¬ v198) → (¬ v174) → (¬ v98) → (¬ v216) → v103 → v0 → v141 → v128 → v89 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v64 := fromNegation (fun z => c35 a4 z a21)
    have u8 : v167 := fromNegation (fun z => c83 u5 z u3)
    have u9 : ¬ v193 := fun z => c92 u0 z u4
    have u10 : ¬ v23 := fun z => c114 a18 z u7
    have u11 : ¬ v86 := fun z => c154 a4 z a20
    have u12 : ¬ v88 := fun z => c156 a4 z a19
    have u13 : ¬ v126 := fun z => c221 z u5 u3
    have u14 : ¬ v208 := fun z => c251 u8 z u6
    have u15 : v127 := fromNegation (fun z => c597 a17 u11 z a10)
    have u16 : v171 := fromNegation (fun z => c725 u5 u3 z u4)
    have u17 : ¬ v195 := fun z => c94 u9 z u14
    have u18 : ¬ v61 := fun z => c173 z u15 u16
    have u19 : v168 := fromNegation (fun z => c348 u10 u18 u13 z)
    have u20 : v238 := fromNegation (fun z => c883 a5 u19 a7 a3 a1 a8 z a9 u18 u10 u12 a10 a11 u15 a12 a13 a2 a6 a0 a15 a16)
    have u21 : ¬ v252 := fun z => c270 u1 u20 z
    have u22 : v21 := fromNegation (fun z => c329 z u21 u2 a5)
    have u23 : v204 := fromNegation (fun z => c399 z u21 u2 a5)
    have u24 : v106 := fromNegation (fun z => c464 u22 a6 a2 z)
    have u25 : ¬ v104 := fun z => c630 z u23 a3 a14
    have u26 : v175 := fromNegation (fun z => c654 u24 a0 a3 z)
    have u27 : ¬ v227 := fun z => c191 a1 u26 z
    have u28 : v206 := fromNegation (fun z => c310 a6 a2 u25 z)
    exact c750 u28 u17 u27 a5
  have c885 : (¬ v262) → (¬ v96) → (¬ v87) → (¬ v54) → v69 → v209 → (¬ v174) → (¬ v173) → (¬ v6) → (¬ v198) → (¬ v31) → v237 → v97 → (¬ v172) → (¬ v142) → (¬ v98) → (¬ v216) → v103 → v0 → v141 → v128 → v89 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : ¬ v126 := fun z => c221 z u5 u2
    have u7 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u8 : ¬ v52 := fun z => c884 a5 a4 a3 a1 z a0 a8 a10 a11 a12 a13 a14 a7 a9 a6 a15 a16 a17 a18 a19 a20 a21
    have u9 : v86 := fromNegation (fun z => c330 u3 u8 z u6)
    have u10 : v136 := fromNegation (fun z => c332 u3 u8 a2 z)
    have u11 : v138 := fromNegation (fun z => c333 u3 u8 a2 z)
    have u12 : v140 := fromNegation (fun z => c334 u3 u8 a2 z)
    have u13 : ¬ v4 := fun z => c406 z a8 u8 a2
    have u14 : ¬ v127 := fun z => c200 u9 z u7
    have u15 : ¬ v204 := fun z => c698 u10 z u14 a6
    have u16 : v222 := fromNegation (fun z => c703 u11 u14 a7 z)
    have u17 : v175 := fromNegation (fun z => c709 u11 a5 u14 z)
    have u18 : ¬ v227 := fun z => c191 a4 u17 z
    have u19 : v252 := fromNegation (fun z => c399 u15 z u1 a0)
    have u20 : ¬ v254 := fun z => c763 u16 z u18 a0
    have u21 : ¬ v238 := fun z => c270 u0 z u19
    have u22 : v43 := fromNegation (fun z => c304 u13 z a9 u21)
    have u23 : v90 := fromNegation (fun z => c484 u22 u3 u8 z)
    have u24 : ¬ v152 := fun z => c600 u23 z a1 a7
    exact c719 u12 u24 u21 u20
  have c886 : (¬ v262) → (¬ v52) → v43 → (¬ v96) → v69 → v222 → (¬ v238) → v237 → v19 → (¬ v6) → (¬ v87) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v140 := fromNegation (fun z => c334 u1 a1 a10 z)
    have u3 : v93 := fromNegation (fun z => c450 a8 a9 a1 z)
    have u4 : v90 := fromNegation (fun z => c484 a2 u1 a1 z)
    have u5 : v163 := fromNegation (fun z => c720 u2 z u0 a0)
    have u6 : ¬ v152 := fun z => c207 u4 z a7
    have u7 : v175 := fromNegation (fun z => c646 u3 u5 a3 z)
    have u8 : v254 := fromNegation (fun z => c719 u2 u6 a6 z)
    have u9 : v227 := fromNegation (fun z => c763 a5 u8 z a0)
    exact c191 a4 u7 u9
  have c887 : (¬ v262) → v89 → v103 → v69 → v237 → v0 → v128 → (¬ v172) → (¬ v96) → (¬ v87) → (¬ v174) → (¬ v54) → (¬ v173) → (¬ v198) → (¬ v31) → v97 → (¬ v142) → (¬ v216) → v141 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v182 := fromNegation (fun z => c82 u5 z u2)
    have u7 : v53 := fromNegation (fun z => c342 u3 z a8 a7)
    have u8 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u9 : ¬ v200 := fun z => c833 z
    have u10 : ¬ v6 := fun z => c133 z u7 a15
    have u11 : ¬ v98 := fun z => c163 u7 z u6
    have u12 : ¬ v209 := fun z => c885 a0 a8 a9 a11 a3 z a10 a12 u10 a13 a14 a4 a15 a7 a16 u11 a17 a2 a5 a18 a6 a1
    have u13 : v19 := fromNegation (fun z => c327 z u12 u1 a0)
    have u14 : v46 := fromNegation (fun z => c370 z u12 u1 a0)
    have u15 : v106 := fromNegation (fun z => c384 z u12 u1 a0)
    have u16 : v222 := fromNegation (fun z => c637 u15 a8 a12 z)
    have u17 : ¬ v206 := fun z => c751 z u12 u1 a0
    have u18 : v43 := fromNegation (fun z => c30 z u14 u9)
    have u19 : v104 := fromNegation (fun z => c310 u10 a11 z u17)
    have u20 : ¬ v204 := fun z => c630 u19 z a8 a10
    have u21 : v252 := fromNegation (fun z => c399 u20 z u1 a0)
    have u22 : ¬ v238 := fun z => c270 u0 z u21
    have u23 : v181 := fromNegation (fun z => c638 u15 u11 z u22)
    have u24 : v52 := fromNegation (fun z => c886 a0 z u18 a8 a3 u16 u22 a4 u13 u10 a9)
    have u25 : v64 := fromNegation (fun z => c35 u24 z a1)
    have u26 : ¬ v23 := fun z => c114 a5 z u25
    have u27 : ¬ v86 := fun z => c154 u24 z a6
    have u28 : ¬ v129 := fun z => c230 z u23 a4
    have u29 : v61 := fromNegation (fun z => c487 u18 u26 z u28)
    have u30 : v127 := fromNegation (fun z => c597 a2 u27 z a7)
    exact c173 u29 u30 u8
  have c888 : v189 → v89 → (¬ v209) → v221 → (¬ v238) → (¬ v30) → (¬ v142) → v0 → v141 → (¬ v262) → v170 → v237 → (¬ v53) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v182 := fromNegation (fun z => c82 u3 z u1)
    have u5 : ¬ v126 := fun z => c221 z u3 u1
    have u6 : v19 := fromNegation (fun z => c327 z a2 u0 a9)
    have u7 : v46 := fromNegation (fun z => c370 z a2 u0 a9)
    have u8 : v106 := fromNegation (fun z => c384 z a2 u0 a9)
    have u9 : v138 := fromNegation (fun z => c389 z a2 u0 a9)
    have u10 : ¬ v200 := fun z => c833 z
    have u11 : v43 := fromNegation (fun z => c30 z u7 u10)
    have u12 : v98 := fromNegation (fun z => c485 u11 u2 a12 z)
    have u13 : ¬ v181 := fun z => c215 u12 z a11
    have u14 : v129 := fromNegation (fun z => c704 u9 z u13 a4)
    have u15 : v254 := fromNegation (fun z => c739 a10 u13 a4 z)
    have u16 : ¬ v86 := fun z => c201 z u14 u4
    have u17 : v52 := fromNegation (fun z => c330 u2 z u16 u5)
    have u18 : v64 := fromNegation (fun z => c35 u17 z a1)
    have u19 : ¬ v23 := fun z => c114 a7 z u18
    have u20 : ¬ v88 := fun z => c156 u17 z a8
    have u21 : v63 := fromNegation (fun z => c488 u11 u19 z a6)
    have u22 : v29 := fromNegation (fun z => c492 u11 z u20 a6)
    have u23 : ¬ v1 := fun z => c122 z u22 a1
    have u24 : ¬ v143 := fun z => c181 u21 z a3
    have u25 : v101 := fromNegation (fun z => c449 u6 u23 a5 z)
    have u26 : v222 := fromNegation (fun z => c636 u8 u20 u24 z)
    have u27 : v146 := fromNegation (fun z => c649 u25 a0 u20 z)
    have u28 : v227 := fromNegation (fun z => c763 u26 u15 z a9)
    exact c183 u21 u27 u28
  have c889 : (¬ v262) → v63 → v106 → v209 → (¬ v88) → v254 → (¬ v143) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v222 := fromNegation (fun z => c636 a2 a4 a6 z)
    have u1 : v146 := fromNegation (fun z => c652 a2 a3 a4 z)
    have u2 : v227 := fromNegation (fun z => c763 u0 a5 z a0)
    exact c183 a1 u1 u2
  have c890 : (¬ v262) → v170 → v104 → v52 → (¬ v31) → (¬ v238) → v209 → v168 → v89 → v237 → v221 → (¬ v142) → (¬ v53) → (¬ v198) → v0 → v141 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v64 := fromNegation (fun z => c35 a3 z a8)
    have u8 : v167 := fromNegation (fun z => c83 u5 z u2)
    have u9 : ¬ v193 := fun z => c92 u0 z u4
    have u10 : ¬ v23 := fun z => c114 a14 z u7
    have u11 : ¬ v6 := fun z => c132 z a3 a8
    have u12 : ¬ v88 := fun z => c156 a3 z a15
    have u13 : ¬ v95 := fun z => c208 z u5 u2
    have u14 : ¬ v208 := fun z => c251 u8 z u6
    have u15 : ¬ v4 := fun z => c407 z u11 a12 u13
    have u16 : ¬ v195 := fun z => c94 u9 z u14
    have u17 : v43 := fromNegation (fun z => c304 u15 z a13 a5)
    have u18 : v98 := fromNegation (fun z => c485 u17 u3 a12 z)
    have u19 : v63 := fromNegation (fun z => c488 u17 u10 z a11)
    have u20 : v29 := fromNegation (fun z => c492 u17 z u12 a11)
    have u21 : ¬ v1 := fun z => c122 z u20 a8
    have u22 : ¬ v143 := fun z => c181 u19 z a10
    have u23 : ¬ v181 := fun z => c215 u18 z a9
    have u24 : v239 := fromNegation (fun z => c734 a7 a6 u23 z)
    have u25 : v254 := fromNegation (fun z => c739 a1 u23 a5 z)
    have u26 : ¬ v106 := fun z => c889 a0 u19 z a6 u12 u25 u22
    have u27 : ¬ v255 := fun z => c271 u1 u24 z
    have u28 : v210 := fromNegation (fun z => c300 u21 a4 u26 z)
    have u29 : v227 := fromNegation (fun z => c752 u28 u16 z a0)
    have u30 : v205 := fromNegation (fun z => c753 u28 z u27 a0)
    have u31 : ¬ v146 := fun z => c183 u19 z u29
    exact c650 a2 u30 u12 u31
  have c891 : (¬ v262) → (¬ v53) → v69 → (¬ v198) → (¬ v238) → v237 → (¬ v173) → (¬ v87) → (¬ v31) → v168 → v170 → v89 → v221 → (¬ v142) → v0 → v141 → v189 → (¬ v30) → (¬ v54) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v182 := fromNegation (fun z => c82 u5 z u2)
    have u7 : ¬ v126 := fun z => c221 z u5 u2
    have u8 : v252 := fromNegation (fun z => c397 a3 a4 z u1)
    have u9 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u10 : ¬ v204 := fun z => c745 z u8 u0 a19
    have u11 : v209 := fromNegation (fun z => c888 a16 a11 z a12 a4 a17 a13 a14 a15 a0 a10 a5 a1)
    have u12 : v104 := fromNegation (fun z => c345 u3 a18 z u10)
    have u13 : ¬ v52 := fun z => c890 a0 a10 u12 z a8 a4 u11 a9 a11 a5 a12 a13 a1 a3 a14 a15
    have u14 : v86 := fromNegation (fun z => c330 u3 u13 z u7)
    have u15 : v138 := fromNegation (fun z => c333 u3 u13 a7 z)
    have u16 : ¬ v127 := fun z => c200 u14 z u9
    have u17 : ¬ v129 := fun z => c201 u14 z u6
    have u18 : v222 := fromNegation (fun z => c703 u15 u16 a6 z)
    have u19 : v181 := fromNegation (fun z => c704 u15 u17 z a4)
    have u20 : v175 := fromNegation (fun z => c709 u15 u11 u16 z)
    have u21 : ¬ v227 := fun z => c191 a2 u20 z
    have u22 : ¬ v98 := fun z => c215 z u19 a5
    have u23 : ¬ v43 := fun z => c485 z u3 a1 u22
    have u24 : ¬ v254 := fun z => c763 u18 z u21 a0
    exact c368 u23 a3 a4 u24
  have c892 : v204 → (¬ v52) → (¬ v174) → (¬ v87) → False := fun a0 a1 a2 a3 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v126 := fun z => c221 z u3 u0
    have u5 : v86 := fromNegation (fun z => c330 u1 a1 z u4)
    have u6 : v136 := fromNegation (fun z => c332 u1 a1 a3 z)
    have u7 : v127 := fromNegation (fun z => c698 u6 a0 z a2)
    have u8 : v171 := fromNegation (fun z => c725 u3 u0 z u2)
    exact c200 u5 u7 u8
  have c893 : v226 → (¬ v198) → (¬ v54) → (¬ v142) → v89 → v0 → v141 → v69 → (¬ v87) → (¬ v262) → v237 → (¬ v173) → (¬ v31) → v221 → (¬ v216) → v103 → v128 → (¬ v172) → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v167 := fromNegation (fun z => c83 u6 z u3)
    have u9 : ¬ v193 := fun z => c92 u0 z u5
    have u10 : ¬ v174 := fun z => c190 a7 z a0
    have u11 : ¬ v95 := fun z => c208 z u6 u3
    have u12 : ¬ v208 := fun z => c251 u8 z u7
    have u13 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u14 : ¬ v200 := fun z => c833 z
    have u15 : v96 := fromNegation (fun z => c887 a9 a4 a15 a7 a10 a5 a16 a17 z a8 u10 a2 a11 a1 a12 a18 a3 a14 a6)
    have u16 : ¬ v195 := fun z => c94 u9 z u12
    have u17 : ¬ v30 := fun z => c152 z u15 u13
    have u18 : ¬ v53 := fun z => c160 z u15 u13
    have u19 : v168 := fromNegation (fun z => c339 u4 u18 u11 z)
    have u20 : v170 := fromNegation (fun z => c341 u4 u18 u11 z)
    have u21 : v189 := fromNegation (fun z => c740 u20 z u2 a9)
    have u22 : v238 := fromNegation (fun z => c891 a9 u18 a7 a1 z a10 a11 a8 a12 u19 u20 a4 a13 a3 a5 a6 u21 u17 a2 a14)
    have u23 : ¬ v252 := fun z => c270 u1 u22 z
    have u24 : v21 := fromNegation (fun z => c329 z u23 u2 a9)
    have u25 : v204 := fromNegation (fun z => c399 z u23 u2 a9)
    have u26 : v52 := fromNegation (fun z => c892 u25 z u10 a8)
    have u27 : v64 := fromNegation (fun z => c35 u26 z a4)
    have u28 : ¬ v23 := fun z => c114 a5 z u27
    have u29 : ¬ v6 := fun z => c132 z u26 a4
    have u30 : ¬ v88 := fun z => c156 u26 z a6
    have u31 : ¬ v4 := fun z => c407 z u29 u18 u11
    have u32 : v43 := fromNegation (fun z => c463 u24 u31 z u14)
    have u33 : v106 := fromNegation (fun z => c464 u24 u29 a2 z)
    have u34 : v63 := fromNegation (fun z => c488 u32 u28 z a3)
    have u35 : ¬ v145 := fun z => c182 u34 z a0
    have u36 : ¬ v104 := fun z => c629 z u25 u30 u35
    have u37 : v206 := fromNegation (fun z => c310 u29 a2 u36 z)
    have u38 : v227 := fromNegation (fun z => c750 u37 u16 z a9)
    have u39 : v209 := fromNegation (fun z => c751 u37 z u2 a9)
    have u40 : ¬ v146 := fun z => c183 u34 z u38
    exact c652 u33 u39 u30 u40
  have c894 : v204 → v146 → (¬ v54) → (¬ v262) → v63 → (¬ v6) → (¬ v88) → v226 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v167 := fromNegation (fun z => c83 u3 z u1)
    have u6 : ¬ v193 := fun z => c92 u0 z u2
    have u7 : ¬ v145 := fun z => c182 a4 z a7
    have u8 : ¬ v227 := fun z => c183 a4 a1 z
    have u9 : ¬ v208 := fun z => c251 u5 z u4
    have u10 : ¬ v104 := fun z => c629 z a0 a6 u7
    have u11 : ¬ v195 := fun z => c94 u6 z u9
    have u12 : v206 := fromNegation (fun z => c310 a5 a2 u10 z)
    exact c750 u12 u11 u8 a3
  have c895 : v204 → (¬ v54) → v209 → (¬ v262) → v52 → v21 → (¬ v142) → v226 → (¬ v172) → v103 → v0 → v141 → v128 → v89 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v64 := fromNegation (fun z => c35 a4 z a13)
    have u6 : v167 := fromNegation (fun z => c83 u3 z u1)
    have u7 : ¬ v193 := fun z => c92 u0 z u2
    have u8 : ¬ v23 := fun z => c114 a10 z u5
    have u9 : ¬ v6 := fun z => c132 z a4 a13
    have u10 : ¬ v86 := fun z => c154 a4 z a12
    have u11 : ¬ v88 := fun z => c156 a4 z a11
    have u12 : ¬ v95 := fun z => c208 z u3 u1
    have u13 : ¬ v208 := fun z => c251 u6 z u4
    have u14 : v106 := fromNegation (fun z => c464 a5 u9 a1 z)
    have u15 : v127 := fromNegation (fun z => c597 a9 u10 z a8)
    have u16 : v146 := fromNegation (fun z => c652 u14 a2 u11 z)
    have u17 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u18 : ¬ v200 := fun z => c833 z
    have u19 : ¬ v63 := fun z => c894 a0 u16 a1 a3 z u9 u11 a7
    have u20 : ¬ v195 := fun z => c94 u7 z u13
    have u21 : ¬ v174 := fun z => c225 u15 z a7
    have u22 : ¬ v43 := fun z => c488 z u8 u19 a6
    have u23 : v4 := fromNegation (fun z => c463 a5 z u22 u18)
    have u24 : v53 := fromNegation (fun z => c407 u23 u9 z u12)
    have u25 : ¬ v96 := fun z => c160 u24 z u17
    have u26 : ¬ v104 := fun z => c630 z a0 u25 u21
    have u27 : v175 := fromNegation (fun z => c654 u14 a2 u25 z)
    have u28 : ¬ v227 := fun z => c226 u15 u27 z
    have u29 : v206 := fromNegation (fun z => c310 u9 a1 u26 z)
    exact c750 u29 u20 u28 a3
  have c896 : (¬ v69) → v21 → (¬ v87) → (¬ v52) → v0 → v97 → (¬ v172) → v226 → v204 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v22 := fun z => c5 z
    have u1 : ¬ v200 := fun z => c833 z
    have u2 : v174 := fromNegation (fun z => c892 a8 a3 z a2)
    have u3 : ¬ v96 := fun z => c212 z u2 a7
    have u4 : v53 := fromNegation (fun z => c342 u0 z u3 a6)
    have u5 : v70 := fromNegation (fun z => c38 u4 z a5)
    have u6 : ¬ v24 := fun z => c116 a4 z u5
    have u7 : ¬ v6 := fun z => c133 z u4 a5
    have u8 : ¬ v4 := fun z => c406 z u7 a3 a2
    have u9 : v43 := fromNegation (fun z => c463 a1 u8 z u1)
    exact c490 u9 u6 a0 a6
  have c897 : (¬ v262) → (¬ v252) → (¬ v54) → (¬ v69) → (¬ v142) → v0 → (¬ v172) → v103 → v141 → v128 → v89 → v226 → (¬ v87) → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v21 := fromNegation (fun z => c329 z a1 u0 a0)
    have u2 : v204 := fromNegation (fun z => c399 z a1 u0 a0)
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : v52 := fromNegation (fun z => c896 a3 u1 a12 z a5 a13 a6 a11 u2)
    have u5 : v64 := fromNegation (fun z => c35 u4 z a10)
    have u6 : ¬ v23 := fun z => c114 a5 z u5
    have u7 : ¬ v6 := fun z => c132 z u4 a10
    have u8 : ¬ v88 := fun z => c156 u4 z a8
    have u9 : ¬ v209 := fun z => c895 u2 a2 z a0 u4 u1 a4 a11 a6 a7 a5 a8 a9 a10
    have u10 : v46 := fromNegation (fun z => c370 z u9 u0 a0)
    have u11 : ¬ v206 := fun z => c751 z u9 u0 a0
    have u12 : v43 := fromNegation (fun z => c30 z u10 u3)
    have u13 : v104 := fromNegation (fun z => c310 u7 a2 z u11)
    have u14 : v63 := fromNegation (fun z => c488 u12 u6 z a4)
    have u15 : v145 := fromNegation (fun z => c629 u13 u2 u8 z)
    exact c182 u14 u15 a11
  have c898 : (¬ v69) → v128 → v43 → (¬ v129) → (¬ v23) → (¬ v172) → v0 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : v61 := fromNegation (fun z => c487 a2 a4 z a3)
    have u1 : v24 := fromNegation (fun z => c490 a2 z a0 a5)
    have u2 : v70 := fromNegation (fun z => c46 u0 z a1)
    exact c116 a6 u1 u2
  have c899 : (¬ v262) → v97 → (¬ v87) → (¬ v52) → (¬ v198) → (¬ v172) → (¬ v238) → v0 → v128 → (¬ v69) → (¬ v173) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v29 := fun z => c21 u2 z a3
    have u6 : ¬ v23 := fun z => c22 u2 z u5
    have u7 : v182 := fromNegation (fun z => c82 u4 z u1)
    have u8 : ¬ v126 := fun z => c221 z u4 u1
    have u9 : v86 := fromNegation (fun z => c330 u2 a3 z u8)
    have u10 : v138 := fromNegation (fun z => c333 u2 a3 a2 z)
    have u11 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : ¬ v127 := fun z => c200 u9 z u11
    have u14 : ¬ v129 := fun z => c201 u9 z u7
    have u15 : v222 := fromNegation (fun z => c703 u10 u13 a10 z)
    have u16 : ¬ v43 := fun z => c898 a9 a8 z u14 u6 a5 a7
    have u17 : ¬ v46 := fun z => c30 u16 z u12
    have u18 : v4 := fromNegation (fun z => c304 z u16 a4 a6)
    have u19 : v254 := fromNegation (fun z => c368 u16 a4 a6 z)
    have u20 : v209 := fromNegation (fun z => c370 u17 z u0 a0)
    have u21 : v6 := fromNegation (fun z => c406 u18 z a3 a2)
    have u22 : v175 := fromNegation (fun z => c709 u10 u20 u13 z)
    have u23 : v227 := fromNegation (fun z => c763 u15 u19 z a0)
    have u24 : ¬ v53 := fun z => c133 u21 z a1
    have u25 : ¬ v96 := fun z => c213 z u22 u23
    exact c342 u2 u24 u25 a5
  have c900 : v209 → v127 → (¬ v54) → (¬ v262) → (¬ v96) → (¬ v6) → (¬ v173) → v97 → (¬ v31) → (¬ v198) → (¬ v238) → (¬ v172) → (¬ v69) → v0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v53 := fromNegation (fun z => c342 u1 z a4 a11)
    have u3 : v70 := fromNegation (fun z => c38 u2 z a7)
    have u4 : ¬ v24 := fun z => c116 a13 z u3
    have u5 : ¬ v43 := fun z => c490 z u4 a12 a11
    have u6 : v4 := fromNegation (fun z => c304 z u5 a9 a10)
    have u7 : v254 := fromNegation (fun z => c368 u5 a9 a10 z)
    have u8 : v1 := fromNegation (fun z => c14 z u6 a8)
    have u9 : ¬ v30 := fun z => c124 u8 z a7
    have u10 : v222 := fromNegation (fun z => c357 u9 a4 a6 z)
    have u11 : v227 := fromNegation (fun z => c763 u10 u7 z a3)
    have u12 : ¬ v175 := fun z => c226 a1 z u11
    have u13 : ¬ v51 := fun z => c539 z u9 a4 u12
    have u14 : ¬ v106 := fun z => c654 z a0 a4 u12
    have u15 : v5 := fromNegation (fun z => c308 z u13 u0 a3)
    exact c435 u15 a5 a2 u14
  have c901 : v209 → v89 → v168 → (¬ v262) → v52 → (¬ v31) → (¬ v238) → v104 → v237 → v221 → (¬ v142) → (¬ v198) → v0 → v141 → (¬ v6) → (¬ v54) → v127 → (¬ v173) → v97 → (¬ v172) → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v95 := fun z => c208 z u3 u0
    have u5 : v171 := fromNegation (fun z => c725 u3 u0 z u2)
    have u6 : v96 := fromNegation (fun z => c900 a0 a16 a15 a3 z a14 a17 a18 a5 a11 a6 a19 a20 a12)
    have u7 : ¬ v53 := fun z => c160 z u6 u5
    have u8 : v170 := fromNegation (fun z => c341 u1 u7 u4 z)
    exact c890 a3 u8 a7 a4 a5 a6 a0 a2 a1 a8 a9 a10 u7 a11 a12 a13
  have c902 : (¬ v262) → (¬ v142) → v97 → v0 → v141 → v89 → (¬ v172) → (¬ v173) → (¬ v31) → (¬ v54) → v103 → v128 → (¬ v87) → (¬ v216) → v226 → v135 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : ¬ v95 := fun z => c208 z u6 u3
    have u8 : ¬ v126 := fun z => c221 z u6 u3
    have u9 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u10 : v221 := fromNegation (fun z => c726 u6 u3 a7 z)
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : ¬ v198 := fun z => c880 a0 u10 a10 a1 z a7 a3 a4 a5 a15
    have u13 : v237 := fromNegation (fun z => c96 u12 u3 z)
    have u14 : ¬ v69 := fun z => c893 a14 u12 a9 a1 a5 a3 a4 z a12 a0 u13 a7 a8 u10 a13 a10 a11 a6 a2
    have u15 : v252 := fromNegation (fun z => c897 a0 z a9 u14 a1 a3 a6 a10 a4 a11 a5 a14 a12 a2)
    have u16 : ¬ v238 := fun z => c270 u1 z u15
    have u17 : ¬ v204 := fun z => c745 z u15 u0 a13
    have u18 : v52 := fromNegation (fun z => c899 a0 a2 a12 z u12 a6 u16 a3 a11 u14 a7)
    have u19 : v64 := fromNegation (fun z => c35 u18 z a5)
    have u20 : ¬ v23 := fun z => c114 a3 z u19
    have u21 : ¬ v6 := fun z => c132 z u18 a5
    have u22 : ¬ v86 := fun z => c154 u18 z a11
    have u23 : v104 := fromNegation (fun z => c345 u4 a9 z u17)
    have u24 : v127 := fromNegation (fun z => c597 a10 u22 z a6)
    have u25 : ¬ v61 := fun z => c173 z u24 u9
    have u26 : v168 := fromNegation (fun z => c348 u20 u25 u8 z)
    have u27 : ¬ v209 := fun z => c901 z a5 u26 a0 u18 a8 u16 u23 u13 u10 a1 u12 a3 a4 u21 a9 u24 a7 a2 a6 u14
    have u28 : v46 := fromNegation (fun z => c370 z u27 u2 a0)
    have u29 : v43 := fromNegation (fun z => c30 z u28 u11)
    have u30 : v24 := fromNegation (fun z => c490 u29 z u14 a6)
    have u31 : ¬ v70 := fun z => c116 a3 u30 z
    have u32 : ¬ v53 := fun z => c38 z u31 a2
    have u33 : v170 := fromNegation (fun z => c341 u4 u32 u7 z)
    have u34 : v96 := fromNegation (fun z => c342 u4 u32 z a6)
    have u35 : v189 := fromNegation (fun z => c740 u33 z u2 a0)
    have u36 : v30 := fromNegation (fun z => c888 u35 a5 u27 u10 u16 z a1 a3 a4 a0 u33 u13 u32)
    exact c152 u36 u34 u9
  have c903 : (¬ v262) → v103 → (¬ v172) → (¬ v142) → v0 → v226 → v244 → (¬ v216) → (¬ v178) → (¬ v215) → (¬ v149) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : ¬ v54 := fun z => c165 z a1 u2
    have u9 : ¬ v200 := fun z => c247 u5 z a6
    have u10 : v89 := fromNegation (fun z => c612 a1 u2 z a10)
    have u11 : v97 := fromNegation (fun z => c613 a1 u2 z a8)
    have u12 : v109 := fromNegation (fun z => c614 a1 u2 z u4)
    have u13 : ¬ v31 := fun z => c23 u3 z u8
    have u14 : v135 := fromNegation (fun z => c879 a0 u10 a1 a2 z u12 u8 u11 a5 a9 u13 a7 a4 a6 a3)
    have u15 : ¬ v87 := fun z => c202 z u14 u2
    have u16 : v128 := fromNegation (fun z => c691 u14 u2 z a8)
    have u17 : v141 := fromNegation (fun z => c692 u14 u2 z u4)
    have u18 : v173 := fromNegation (fun z => c902 a0 a3 u11 a4 u17 u10 a2 z u13 u8 a1 u16 u15 a7 a5 u14)
    have u19 : ¬ v127 := fun z => c835 a6 z u18
    have u20 : ¬ v96 := fun z => c867 a6 z u18
    have u21 : v53 := fromNegation (fun z => c342 u3 z u20 a2)
    have u22 : v86 := fromNegation (fun z => c597 a1 z u19 a2)
    have u23 : v70 := fromNegation (fun z => c38 u21 z u11)
    have u24 : ¬ v24 := fun z => c116 a4 z u23
    have u25 : ¬ v6 := fun z => c133 z u21 u11
    have u26 : ¬ v52 := fun z => c154 z u22 u16
    have u27 : ¬ v177 := fun z => c161 u21 u11 z
    have u28 : v138 := fromNegation (fun z => c333 u3 u26 u15 z)
    have u29 : v88 := fromNegation (fun z => c335 u3 u26 z a3)
    have u30 : ¬ v4 := fun z => c406 z u25 u26 u15
    have u31 : v229 := fromNegation (fun z => c727 u5 u2 u27 z)
    have u32 : ¬ v250 := fun z => c273 u31 z u6
    have u33 : v221 := fromNegation (fun z => c759 u7 a6 z u32)
    have u34 : ¬ v69 := fun z => c189 z u18 u33
    have u35 : ¬ v143 := fun z => c206 u29 z u33
    have u36 : ¬ v43 := fun z => c490 z u24 u34 a2
    have u37 : v252 := fromNegation (fun z => c897 a0 z u8 u34 a3 a4 a2 a1 u17 u16 u10 a5 u15 u11)
    have u38 : ¬ v46 := fun z => c30 u36 z u9
    have u39 : ¬ v238 := fun z => c270 u0 z u37
    have u40 : v198 := fromNegation (fun z => c304 u30 u36 z u39)
    have u41 : v246 := fromNegation (fun z => c306 u30 u36 u9 z)
    have u42 : v209 := fromNegation (fun z => c307 u30 u38 z u1)
    have u43 : v223 := fromNegation (fun z => c711 u28 u42 u35 z)
    have u44 : ¬ v239 := fun z => c244 u5 u40 z
    have u45 : ¬ v255 := fun z => c257 u18 u43 z
    exact c767 u41 u44 u45 a0
  have c904 : (¬ v223) → (¬ v216) → v90 → (¬ v262) → v163 → (¬ v111) → (¬ v103) → (¬ v31) → (¬ v52) → (¬ v6) → v1 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v93 := fun z => c648 z a4 a5 a0
    have u4 : v164 := fromNegation (fun z => c338 u1 a8 u3 z)
    have u5 : ¬ v5 := fun z => c434 z a9 a8 u3
    have u6 : v51 := fromNegation (fun z => c308 u5 z u0 a3)
    have u7 : v201 := fromNegation (fun z => c540 u6 a7 a6 z)
    have u8 : v32 := fromNegation (fun z => c542 u6 z a5 a0)
    have u9 : ¬ v109 := fun z => c127 a10 u8 z
    have u10 : ¬ v247 := fun z => c248 u2 u7 z
    have u11 : ¬ v155 := fun z => c644 a2 z u9 a1
    exact c723 u4 u11 u10 a3
  have c905 : (¬ v262) → (¬ v239) → v173 → (¬ v52) → (¬ v6) → v90 → (¬ v216) → v55 → v244 → (¬ v31) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : ¬ v200 := fun z => c247 u4 z a8
    have u8 : v1 := fromNegation (fun z => c298 z a9 a10 u7)
    have u9 : v246 := fromNegation (fun z => c360 a9 a10 u7 z)
    have u10 : ¬ v39 := fun z => c520 z a9 a10 u7
    have u11 : v255 := fromNegation (fun z => c767 u9 a1 z a0)
    have u12 : ¬ v223 := fun z => c257 a2 z u11
    have u13 : v163 := fromNegation (fun z => c366 u10 z u1 a0)
    have u14 : v111 := fromNegation (fun z => c904 u12 a6 a5 a0 u13 z a10 a9 a3 a4 u8)
    have u15 : ¬ v221 := fun z => c169 a7 u14 z
    have u16 : v250 := fromNegation (fun z => c759 u6 a8 u15 z)
    have u17 : ¬ v229 := fun z => c273 z u16 u5
    have u18 : v213 := fromNegation (fun z => c741 u2 u0 z u17)
    have u19 : ¬ v109 := fun z => c167 a7 z u18
    have u20 : ¬ v155 := fun z => c644 a5 z u19 a6
    have u21 : ¬ v93 := fun z => c647 z u13 u19 a6
    have u22 : v164 := fromNegation (fun z => c338 u3 a3 u21 z)
    have u23 : ¬ v5 := fun z => c434 z a4 a3 u21
    have u24 : v247 := fromNegation (fun z => c723 u22 u20 z a0)
    have u25 : ¬ v201 := fun z => c248 u4 z u24
    have u26 : v51 := fromNegation (fun z => c308 u23 z u1 a0)
    exact c540 u26 a9 a10 u25
  have c906 : (¬ v75) → (¬ v6) → (¬ v25) → (¬ v262) → (¬ v109) → v90 → (¬ v52) → (¬ v216) → v163 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v155 := fun z => c644 a5 z a4 a7
    have u4 : ¬ v93 := fun z => c647 z a8 a4 a7
    have u5 : v164 := fromNegation (fun z => c338 u1 a6 u4 z)
    have u6 : ¬ v5 := fun z => c434 z a1 a6 u4
    have u7 : v247 := fromNegation (fun z => c723 u5 u3 z a3)
    have u8 : ¬ v201 := fun z => c248 u2 z u7
    have u9 : v51 := fromNegation (fun z => c308 u6 z u0 a3)
    exact c537 u9 a2 a0 u8
  have c907 : (¬ v262) → v198 → v173 → (¬ v25) → (¬ v6) → (¬ v178) → v55 → v54 → v244 → (¬ v52) → (¬ v216) → v90 → v0 → v102 → (¬ v69) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : v166 := fromNegation (fun z => c81 u3 z a1)
    have u7 : ¬ v239 := fun z => c244 u3 a1 z
    have u8 : ¬ v200 := fun z => c247 u3 z a8
    have u9 : v31 := fromNegation (fun z => c905 a0 u7 a2 a9 a4 a11 a10 a6 a8 z a15)
    have u10 : v24 := fromNegation (fun z => c471 u9 a13 z a14)
    have u11 : ¬ v70 := fun z => c116 a12 u10 z
    have u12 : ¬ v75 := fun z => c565 z u2 u11 a5
    have u13 : v246 := fromNegation (fun z => c353 a3 u12 u8 z)
    have u14 : ¬ v34 := fun z => c517 z a3 u12 u8
    have u15 : ¬ v39 := fun z => c519 z a3 u12 u8
    have u16 : v255 := fromNegation (fun z => c767 u13 u7 z a0)
    have u17 : ¬ v205 := fun z => c249 u6 z u16
    have u18 : ¬ v223 := fun z => c257 a2 z u16
    have u19 : v124 := fromNegation (fun z => c361 u14 z u1 a0)
    have u20 : v163 := fromNegation (fun z => c366 u15 z u1 a0)
    have u21 : v109 := fromNegation (fun z => c906 u12 a4 a3 a0 z a11 a9 a10 u20)
    have u22 : ¬ v213 := fun z => c167 a6 u21 z
    have u23 : v229 := fromNegation (fun z => c741 u2 u0 u22 z)
    have u24 : ¬ v177 := fun z => c87 z a5 u23
    have u25 : ¬ v250 := fun z => c273 u23 z u4
    have u26 : ¬ v104 := fun z => c553 a7 z u11 u24
    have u27 : v203 := fromNegation (fun z => c669 u19 u26 z u25)
    have u28 : v221 := fromNegation (fun z => c759 u5 a8 z u25)
    have u29 : ¬ v111 := fun z => c169 a6 z u28
    have u30 : ¬ v76 := fun z => c568 z u27 u11 a5
    have u31 : ¬ v93 := fun z => c648 z u20 u29 u18
    have u32 : ¬ v5 := fun z => c434 z a4 a9 u31
    have u33 : ¬ v51 := fun z => c538 z a3 u30 u17
    exact c308 u32 u33 u1 a0
  have c908 : (¬ v103) → (¬ v198) → (¬ v31) → (¬ v262) → False := fun a0 a1 a2 a3 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v238 := fromNegation (fun z => c358 a2 a0 a1 z)
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : ¬ v252 := fun z => c270 u0 u2 z
    have u5 : v50 := fromNegation (fun z => c372 z u4 u1 a3)
    exact c535 u5 a2 a0 u3
  have c909 : (¬ v69) → (¬ v103) → (¬ v52) → v0 → v173 → (¬ v178) → (¬ v262) → v54 → v244 → (¬ v216) → (¬ v6) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : v228 := fromNegation (fun z => c2 z)
    have u3 : ¬ v259 := fun z => c3 z
    have u4 : v199 := fromNegation (fun z => c4 z)
    have u5 : ¬ v22 := fun z => c5 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v62 := fromNegation (fun z => c34 a2 a7 z)
    have u8 : ¬ v135 := fun z => c179 u7 z u4
    have u9 : ¬ v200 := fun z => c247 u6 z a8
    have u10 : ¬ v154 := fun z => c71 u8 z u9
    have u11 : v90 := fromNegation (fun z => c336 u5 a2 z u10)
    have u12 : v102 := fromNegation (fun z => c596 u11 z u0 u1)
    have u13 : v74 := fromNegation (fun z => c40 a7 z u12)
    have u14 : v55 := fromNegation (fun z => c41 a7 z u13)
    have u15 : ¬ v25 := fun z => c118 a3 z u13
    have u16 : ¬ v198 := fun z => c907 a6 z a4 u15 a10 a5 u14 a7 a8 a2 a9 u11 a3 u12 a0 a1
    have u17 : v31 := fromNegation (fun z => c908 a1 u16 z a6)
    have u18 : v24 := fromNegation (fun z => c471 u17 u12 z a0)
    have u19 : ¬ v70 := fun z => c116 a3 u18 z
    have u20 : ¬ v75 := fun z => c565 z u4 u19 a5
    have u21 : v238 := fromNegation (fun z => c351 u15 u20 u16 z)
    have u22 : ¬ v50 := fun z => c534 z u15 u20 u9
    have u23 : ¬ v252 := fun z => c270 u2 u21 z
    exact c372 u22 u23 u3 a6
  have c910 : v54 → (¬ v172) → (¬ v127) → (¬ v61) → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : ¬ v243 := fun z => c246 u4 u1 z
    have u6 : ¬ v102 := fun z => c545 a0 z a3 a2
    have u7 : ¬ v57 := fun z => c548 z a3 a2 a1
    have u8 : ¬ v117 := fun z => c616 z u6 u0 u3
    exact c347 u2 u7 u8 u5
  have c911 : v31 → (¬ v69) → (¬ v216) → (¬ v172) → (¬ v24) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : ¬ v102 := fun z => c471 a0 z a4 a1
    have u3 : ¬ v33 := fun z => c482 z a4 a1 a3
    have u4 : ¬ v43 := fun z => c490 z a4 a1 a3
    have u5 : ¬ v124 := fun z => c667 z u2 u0 a2
    have u6 : ¬ v200 := fun z => c833 z
    have u7 : ¬ v49 := fun z => c29 u4 z u6
    have u8 : v34 := fromNegation (fun z => c361 z u5 u1 a5)
    exact c27 u3 u8 u7
  have c912 : (¬ v74) → v54 → False := fun a0 a1 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : ¬ v102 := fun z => c40 a1 a0 z
    have u7 : ¬ v243 := fun z => c246 u5 u2 z
    have u8 : ¬ v57 := fun z => c549 z a0 u0 u1
    have u9 : ¬ v117 := fun z => c616 z u6 u0 u4
    exact c347 u3 u8 u9 u7
  have c913 : (¬ v178) → (¬ v70) → (¬ v62) → v61 → v0 → False := fun a0 a1 a2 a3 a4 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v128 := fun z => c46 a3 a1 z
    have u2 : ¬ v23 := fun z => c113 a4 z a3
    have u3 : ¬ v135 := fun z => c691 z u0 u1 a0
    have u4 : ¬ v200 := fun z => c833 z
    exact c349 u2 a2 u3 u4
  have c914 : v31 → (¬ v69) → (¬ v25) → (¬ v87) → (¬ v118) → (¬ v178) → v54 → (¬ v6) → (¬ v96) → v244 → (¬ v172) → v0 → (¬ v262) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v167 := fromNegation (fun z => c83 u5 z u3)
    have u9 : ¬ v126 := fun z => c221 z u5 u3
    have u10 : ¬ v200 := fun z => c247 u5 z a9
    have u11 : ¬ v208 := fun z => c251 u8 z u6
    have u12 : v171 := fromNegation (fun z => c725 u5 u3 z u4)
    have u13 : v233 := fromNegation (fun z => c758 u7 a9 u4 z)
    have u14 : v24 := fromNegation (fun z => c911 a0 a1 a13 a10 z a12)
    have u15 : ¬ v70 := fun z => c116 a11 u14 z
    have u16 : ¬ v149 := fun z => c240 z u13 u6
    have u17 : ¬ v75 := fun z => c565 z u3 u15 a5
    have u18 : v246 := fromNegation (fun z => c353 a2 u17 u10 z)
    have u19 : ¬ v34 := fun z => c517 z a2 u17 u10
    have u20 : ¬ v50 := fun z => c534 z a2 u17 u10
    have u21 : v124 := fromNegation (fun z => c361 u19 z u2 a12)
    have u22 : v252 := fromNegation (fun z => c372 u20 z u2 a12)
    have u23 : v137 := fromNegation (fun z => c663 u21 a3 z u11)
    have u24 : v102 := fromNegation (fun z => c667 u21 z u0 a13)
    have u25 : ¬ v238 := fun z => c270 u1 z u22
    have u26 : v198 := fromNegation (fun z => c351 a2 u17 z u25)
    have u27 : ¬ v62 := fun z => c563 z u23 u15 a5
    have u28 : ¬ v61 := fun z => c913 a5 u15 u27 z a11
    have u29 : v166 := fromNegation (fun z => c81 u5 z u26)
    have u30 : ¬ v237 := fun z => c242 u5 u26 z
    have u31 : ¬ v239 := fun z => c244 u5 u26 z
    have u32 : v23 := fromNegation (fun z => c467 a0 z u28 u9)
    have u33 : v127 := fromNegation (fun z => c545 a6 u24 u28 z)
    have u34 : v255 := fromNegation (fun z => c767 u18 u31 z a12)
    have u35 : ¬ v173 := fun z => c835 a9 u33 z
    have u36 : v141 := fromNegation (fun z => c69 u33 z u12)
    have u37 : ¬ v64 := fun z => c114 a11 u32 z
    have u38 : ¬ v63 := fun z => c141 u32 z u36
    have u39 : ¬ v205 := fun z => c249 u29 z u34
    have u40 : ¬ v104 := fun z => c552 a6 z a1 u35
    have u41 : v223 := fromNegation (fun z => c666 u21 a8 u35 z)
    have u42 : v221 := fromNegation (fun z => c726 u5 u3 u35 z)
    have u43 : ¬ v143 := fun z => c234 z u41 u34
    have u44 : ¬ v250 := fun z => c268 u42 z u6
    have u45 : v203 := fromNegation (fun z => c669 u21 u40 z u44)
    have u46 : v116 := fromNegation (fun z => c670 u21 z u30 u44)
    have u47 : ¬ v57 := fun z => c554 z u46 u38 u43
    have u48 : ¬ v76 := fun z => c567 z u45 u37 u16
    have u49 : ¬ v5 := fun z => c436 z a7 u47 a4
    have u50 : ¬ v51 := fun z => c538 z a2 u48 u39
    exact c308 u49 u50 u2 a12
  have c915 : v124 → (¬ v118) → (¬ v69) → (¬ v237) → (¬ v262) → (¬ v6) → (¬ v173) → (¬ v31) → (¬ v205) → v54 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : ¬ v104 := fun z => c552 a9 z a2 a6
    have u5 : v221 := fromNegation (fun z => c726 u2 u1 a6 z)
    have u6 : ¬ v250 := fun z => c268 u5 z u3
    have u7 : ¬ v51 := fun z => c541 z a7 u4 a8
    have u8 : v116 := fromNegation (fun z => c670 a0 z a3 u6)
    have u9 : v5 := fromNegation (fun z => c308 z u7 u0 a4)
    have u10 : v57 := fromNegation (fun z => c436 u9 a5 z a1)
    exact c555 u10 u8 a2 a6
  have c916 : v137 → (¬ v178) → (¬ v70) → v0 → v61 → False := fun a0 a1 a2 a3 a4 => by
    have u0 : ¬ v62 := fun z => c563 z a0 a2 a1
    exact c913 a1 a2 u0 a4 a3
  have c917 : v11 → v143 → v221 → v102 → v61 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v63 := fun z => c181 z a1 a2
    have u1 : v7 := fromNegation (fun z => c418 a0 a3 z u0)
    have u2 : v128 := fromNegation (fun z => c694 a1 a2 z a5)
    exact c136 u1 a4 u2
  have c918 : v52 → (¬ v69) → v88 → (¬ v87) → (¬ v24) → False := fun a0 a1 a2 a3 a4 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : ¬ v141 := fun z => c156 a0 a2 z
    have u3 : ¬ v29 := fun z => c469 z a2 a4 a1
    have u4 : ¬ v135 := fun z => c692 z u0 u2 u1
    have u5 : ¬ v200 := fun z => c833 z
    exact c355 u3 a3 u4 u5
  have c919 : (¬ v229) → (¬ v178) → v61 → v134 → (¬ v23) → v141 → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : v177 := fromNegation (fun z => c727 u2 u1 z a0)
    have u4 : v213 := fromNegation (fun z => c741 u1 u0 z a0)
    have u5 : ¬ v200 := fun z => c833 z
    have u6 : ¬ v128 := fun z => c174 a2 z u3
    have u7 : ¬ v63 := fun z => c180 z a5 u4
    have u8 : ¬ v135 := fun z => c691 z u1 u6 a1
    have u9 : ¬ v62 := fun z => c47 z u7 a3
    exact c349 a4 u9 u8 u5
  have c920 : (¬ v103) → (¬ v69) → v52 → (¬ v178) → v55 → v244 → (¬ v216) → (¬ v6) → v0 → (¬ v172) → v54 → (¬ v118) → (¬ v262) → (¬ v25) → (¬ v96) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : v167 := fromNegation (fun z => c83 u3 z u2)
    have u7 : ¬ v200 := fun z => c247 u3 z a5
    have u8 : ¬ v208 := fun z => c251 u6 z u4
    have u9 : ¬ v90 := fun z => c547 a2 z a1 a9
    have u10 : ¬ v93 := fun z => c54 u9 z a11
    have u11 : v163 := fromNegation (fun z => c380 u10 z u1 a12)
    have u12 : v134 := fromNegation (fun z => c714 u11 z u0 a6)
    have u13 : ¬ v87 := fun z => c155 a2 z u12
    have u14 : ¬ v31 := fun z => c914 z a1 a13 u13 a11 a3 a10 a7 a14 a5 a9 a8 a12 a6
    have u15 : ¬ v43 := fun z => c25 u14 z a0
    have u16 : ¬ v33 := fun z => c26 u14 z u15
    have u17 : ¬ v49 := fun z => c29 u15 z u7
    have u18 : v1 := fromNegation (fun z => c298 z u14 a0 u7)
    have u19 : v246 := fromNegation (fun z => c360 u14 a0 u7 z)
    have u20 : v198 := fromNegation (fun z => c908 a0 z u14 a12)
    have u21 : ¬ v34 := fun z => c27 u16 z u17
    have u22 : v166 := fromNegation (fun z => c81 u3 z u20)
    have u23 : ¬ v237 := fun z => c242 u3 u20 z
    have u24 : ¬ v239 := fun z => c244 u3 u20 z
    have u25 : v124 := fromNegation (fun z => c361 u21 z u1 a12)
    have u26 : v137 := fromNegation (fun z => c663 u25 u13 z u8)
    have u27 : v102 := fromNegation (fun z => c667 u25 z u0 a6)
    have u28 : v255 := fromNegation (fun z => c767 u19 u24 z a12)
    have u29 : ¬ v205 := fun z => c249 u22 z u28
    have u30 : v173 := fromNegation (fun z => c915 u25 a11 a1 u23 a12 a7 z u14 u29 a10)
    have u31 : ¬ v223 := fun z => c257 u30 z u28
    have u32 : ¬ v127 := fun z => c835 a5 z u30
    have u33 : v61 := fromNegation (fun z => c910 a10 a9 u32 z)
    have u34 : v70 := fromNegation (fun z => c916 u26 a3 z a8 u33)
    have u35 : ¬ v23 := fun z => c113 a8 z u33
    have u36 : ¬ v24 := fun z => c116 a8 z u34
    have u37 : ¬ v88 := fun z => c918 a2 a1 z u13 u36
    have u38 : v141 := fromNegation (fun z => c664 u25 u37 z a6)
    have u39 : v143 := fromNegation (fun z => c665 u25 u37 z u31)
    have u40 : v229 := fromNegation (fun z => c919 z a3 u33 u12 u35 u38)
    have u41 : ¬ v250 := fun z => c273 u40 z u4
    have u42 : v221 := fromNegation (fun z => c759 u5 a5 z u41)
    have u43 : ¬ v11 := fun z => c917 z u39 u42 u27 u33 a3
    have u44 : ¬ v111 := fun z => c169 a4 z u42
    have u45 : ¬ v63 := fun z => c181 z u39 u42
    have u46 : ¬ v5 := fun z => c438 z u43 a0 u7
    have u47 : v128 := fromNegation (fun z => c694 u39 u42 z a3)
    have u48 : ¬ v7 := fun z => c136 z u33 u47
    have u49 : v51 := fromNegation (fun z => c308 u46 z u1 a12)
    have u50 : ¬ v32 := fun z => c414 u18 z u48 u45
    exact c542 u49 u50 u44 u31
  have c921 : (¬ v262) → (¬ v152) → (¬ v250) → (¬ v31) → (¬ v103) → False := fun a0 a1 a2 a3 a4 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v165 := fromNegation (fun z => c7 z)
    have u2 : ¬ v200 := fun z => c833 z
    have u3 : v198 := fromNegation (fun z => c908 a4 z a3 a0)
    have u4 : ¬ v237 := fun z => c242 u1 u3 z
    have u5 : ¬ v39 := fun z => c520 z a3 a4 u2
    have u6 : ¬ v163 := fun z => c716 z a1 u4 a2
    exact c366 u5 u6 u0 a0
  have c922 : (¬ v262) → (¬ v6) → (¬ v69) → (¬ v178) → v0 → (¬ v216) → (¬ v172) → (¬ v25) → (¬ v103) → (¬ v96) → v54 → v244 → v55 → (¬ v118) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : v228 := fromNegation (fun z => c2 z)
    have u3 : ¬ v259 := fun z => c3 z
    have u4 : v199 := fromNegation (fun z => c4 z)
    have u5 : ¬ v22 := fun z => c5 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : ¬ v200 := fun z => c247 u6 z a11
    have u9 : ¬ v52 := fun z => c920 a8 a2 z a3 a12 a11 a5 a1 a4 a6 a10 a13 a0 a7 a9
    have u10 : v62 := fromNegation (fun z => c34 u9 a10 z)
    have u11 : ¬ v135 := fun z => c179 u10 z u4
    have u12 : ¬ v173 := fun z => c909 a2 a8 u9 a4 z a3 a0 a10 a11 a5 a1
    have u13 : ¬ v154 := fun z => c71 u11 z u8
    have u14 : v90 := fromNegation (fun z => c336 u5 u9 z u13)
    have u15 : v102 := fromNegation (fun z => c596 u14 z u0 u1)
    have u16 : ¬ v152 := fun z => c600 u14 z a9 u12
    have u17 : v221 := fromNegation (fun z => c726 u6 u4 u12 z)
    have u18 : ¬ v250 := fun z => c268 u17 z u7
    have u19 : v31 := fromNegation (fun z => c921 a0 u16 u18 z a8)
    have u20 : v24 := fromNegation (fun z => c471 u19 u15 z a2)
    have u21 : ¬ v70 := fun z => c116 a4 u20 z
    have u22 : ¬ v75 := fun z => c565 z u4 u21 a3
    have u23 : ¬ v39 := fun z => c519 z a7 u22 u8
    have u24 : ¬ v50 := fun z => c534 z a7 u22 u8
    have u25 : v163 := fromNegation (fun z => c366 u23 z u3 a0)
    have u26 : v252 := fromNegation (fun z => c372 u24 z u3 a0)
    have u27 : v237 := fromNegation (fun z => c716 u25 u16 z u18)
    have u28 : ¬ v198 := fun z => c242 u6 z u27
    have u29 : ¬ v238 := fun z => c270 u2 z u26
    exact c351 a7 u22 u28 u29
  have c923 : (¬ v262) → (¬ v178) → (¬ v69) → (¬ v172) → (¬ v25) → v0 → (¬ v216) → v54 → (¬ v103) → (¬ v96) → v244 → v55 → (¬ v118) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v200 := fun z => c247 u3 z a10
    have u5 : v6 := fromNegation (fun z => c922 a0 z a2 a1 a5 a6 a3 a4 a8 a9 a7 a10 a11 a12)
    have u6 : ¬ v102 := fun z => c134 u5 a7 z
    have u7 : ¬ v124 := fun z => c667 z u6 u0 a6
    have u8 : v34 := fromNegation (fun z => c361 z u7 u1 a0)
    have u9 : v75 := fromNegation (fun z => c517 u8 a4 z u4)
    have u10 : v70 := fromNegation (fun z => c565 u9 u2 z a1)
    have u11 : ¬ v24 := fun z => c116 a5 z u10
    have u12 : ¬ v33 := fun z => c482 z u11 a2 a3
    have u13 : ¬ v43 := fun z => c490 z u11 a2 a3
    have u14 : v49 := fromNegation (fun z => c27 u12 u8 z)
    exact c29 u13 u14 u4
  have c924 : (¬ v90) → v54 → (¬ v52) → False := fun a0 a1 a2 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v22 := fun z => c5 z
    have u2 : v62 := fromNegation (fun z => c34 a2 a1 z)
    have u3 : ¬ v135 := fun z => c179 u2 z u0
    have u4 : v154 := fromNegation (fun z => c336 u1 a2 a0 z)
    have u5 : ¬ v200 := fun z => c833 z
    exact c71 u3 u4 u5
  have c925 : (¬ v46) → (¬ v61) → (¬ v7) → (¬ v96) → (¬ v175) → v1 → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v126 := fun z => c221 z u2 u1
    have u4 : ¬ v30 := fun z => c401 a5 z a2 a1
    have u5 : ¬ v4 := fun z => c408 z a2 a1 u3
    have u6 : ¬ v51 := fun z => c539 z u4 a3 a4
    have u7 : ¬ v5 := fun z => c15 u5 z a0
    exact c308 u7 u6 u0 a6
  have c926 : (¬ v262) → (¬ v63) → (¬ v31) → (¬ v118) → (¬ v6) → (¬ v205) → v116 → (¬ v143) → v54 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v104 := fun z => c551 a8 z a1 a7
    have u2 : ¬ v57 := fun z => c554 z a6 a1 a7
    have u3 : ¬ v5 := fun z => c436 z a4 u2 a3
    have u4 : ¬ v51 := fun z => c541 z a2 u1 a5
    exact c308 u3 u4 u0 a0
  have c927 : (¬ v46) → (¬ v61) → v63 → (¬ v96) → (¬ v175) → v1 → (¬ v262) → (¬ v172) → v54 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : v199 := fromNegation (fun z => c4 z)
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : v171 := fromNegation (fun z => c725 u2 u0 z u1)
    have u4 : v127 := fromNegation (fun z => c910 a8 a7 z a1)
    have u5 : v7 := fromNegation (fun z => c925 a0 a1 z a3 a4 a5 a6)
    have u6 : v141 := fromNegation (fun z => c69 u4 z u3)
    exact c137 u5 a2 u6
  have c928 : (¬ v262) → (¬ v96) → (¬ v31) → (¬ v173) → (¬ v172) → v54 → (¬ v118) → (¬ v250) → (¬ v216) → v69 → (¬ v213) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : ¬ v43 := fun z => c25 a2 z a11
    have u7 : ¬ v33 := fun z => c26 a2 z u6
    have u8 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u9 : ¬ v200 := fun z => c833 z
    have u10 : v198 := fromNegation (fun z => c908 a11 z a2 a0)
    have u11 : v152 := fromNegation (fun z => c921 a0 z a7 a2 a11)
    have u12 : ¬ v49 := fun z => c29 u6 z u9
    have u13 : ¬ v46 := fun z => c30 u6 z u9
    have u14 : v166 := fromNegation (fun z => c81 u4 z u10)
    have u15 : ¬ v237 := fun z => c242 u4 u10 z
    have u16 : ¬ v239 := fun z => c244 u4 u10 z
    have u17 : v1 := fromNegation (fun z => c298 z a2 a11 u9)
    have u18 : v246 := fromNegation (fun z => c360 a2 a11 u9 z)
    have u19 : ¬ v90 := fun z => c600 z u11 a1 a3
    have u20 : v134 := fromNegation (fun z => c690 u11 z u0 a10)
    have u21 : v227 := fromNegation (fun z => c762 u5 u18 z a0)
    have u22 : v255 := fromNegation (fun z => c767 u18 u16 z a0)
    have u23 : v52 := fromNegation (fun z => c924 u19 a5 z)
    have u24 : ¬ v34 := fun z => c27 u7 z u12
    have u25 : ¬ v87 := fun z => c155 u23 z u20
    have u26 : ¬ v175 := fun z => c191 a9 z u21
    have u27 : ¬ v205 := fun z => c249 u14 z u22
    have u28 : v124 := fromNegation (fun z => c361 u24 z u1 a0)
    have u29 : v223 := fromNegation (fun z => c666 u28 a1 a3 z)
    have u30 : v102 := fromNegation (fun z => c667 u28 z u0 a8)
    have u31 : v116 := fromNegation (fun z => c670 u28 z u15 a7)
    have u32 : ¬ v6 := fun z => c134 z a5 u30
    have u33 : ¬ v143 := fun z => c234 z u29 u22
    have u34 : v63 := fromNegation (fun z => c926 a0 z a2 a6 u32 u27 u31 u33 a5)
    have u35 : v61 := fromNegation (fun z => c927 u13 z u34 a1 u26 u17 a0 a4 a5)
    have u36 : ¬ v127 := fun z => c173 u35 z u8
    have u37 : v86 := fromNegation (fun z => c609 u31 z u36 a3)
    have u38 : ¬ v135 := fun z => c687 z u10 u36 a3
    have u39 : ¬ v29 := fun z => c121 u17 z u37
    exact c355 u39 u25 u38 u9
  have c929 : v255 → (¬ v102) → (¬ v237) → (¬ v26) → (¬ v173) → (¬ v127) → (¬ v250) → (¬ v154) → (¬ v216) → (¬ v135) → (¬ v262) → (¬ v118) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : ¬ v90 := fun z => c596 z a1 u0 u1
    have u4 : ¬ v124 := fun z => c667 z a1 u0 a8
    have u5 : ¬ v200 := fun z => c833 z
    have u6 : ¬ v93 := fun z => c54 u3 z a11
    have u7 : v12 := fromNegation (fun z => c317 z u4 u2 a10)
    have u8 : v34 := fromNegation (fun z => c361 z u4 u2 a10)
    have u9 : v163 := fromNegation (fun z => c380 u6 z u2 a10)
    have u10 : v36 := fromNegation (fun z => c518 u8 z a9 u5)
    have u11 : v223 := fromNegation (fun z => c713 u9 a5 a4 z)
    have u12 : v134 := fromNegation (fun z => c714 u9 z u0 a8)
    have u13 : v152 := fromNegation (fun z => c716 u9 z a2 a6)
    have u14 : ¬ v2 := fun z => c129 z u10 u12
    have u15 : ¬ v81 := fun z => c198 z u11 a0
    have u16 : v38 := fromNegation (fun z => c443 u7 u14 z a7)
    exact c498 u16 u13 a3 u15
  have c930 : (¬ v38) → (¬ v124) → (¬ v154) → v134 → (¬ v135) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v12 := fromNegation (fun z => c317 z a1 u0 a5)
    have u2 : v34 := fromNegation (fun z => c361 z a1 u0 a5)
    have u3 : v2 := fromNegation (fun z => c443 u1 z a0 a2)
    have u4 : ¬ v200 := fun z => c833 z
    have u5 : ¬ v36 := fun z => c129 u3 z a3
    exact c518 u2 u5 a4 u4
  have c931 : (¬ v205) → v255 → v52 → (¬ v250) → (¬ v178) → (¬ v87) → (¬ v127) → v163 → (¬ v135) → (¬ v154) → (¬ v262) → (¬ v26) → v31 → (¬ v175) → (¬ v173) → (¬ v237) → (¬ v216) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v223 := fromNegation (fun z => c713 a7 a6 a14 z)
    have u2 : v134 := fromNegation (fun z => c714 a7 z u0 a16)
    have u3 : v152 := fromNegation (fun z => c716 a7 z a15 a3)
    have u4 : ¬ v81 := fun z => c198 z u1 a1
    have u5 : ¬ v104 := fun z => c496 a12 z a11 u4
    have u6 : ¬ v38 := fun z => c498 z u3 a11 u4
    have u7 : v124 := fromNegation (fun z => c930 u6 z a9 u2 a8 a10)
    have u8 : v86 := fromNegation (fun z => c660 u7 z a6 a13)
    have u9 : v136 := fromNegation (fun z => c662 u7 a5 z a0)
    have u10 : v203 := fromNegation (fun z => c669 u7 u5 z a3)
    have u11 : v128 := fromNegation (fun z => c693 u9 u10 z a4)
    exact c154 a2 u8 u11
  have c932 : (¬ v173) → (¬ v237) → (¬ v26) → (¬ v96) → v166 → v52 → (¬ v249) → (¬ v118) → (¬ v262) → (¬ v127) → (¬ v250) → (¬ v178) → (¬ v135) → (¬ v87) → (¬ v154) → v31 → (¬ v216) → v252 → v69 → (¬ v239) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v219 := fromNegation (fun z => c9 z)
    have u2 : ¬ v200 := fun z => c833 z
    have u3 : v246 := fromNegation (fun z => c379 a13 a12 u2 z)
    have u4 : v227 := fromNegation (fun z => c762 u1 u3 z a8)
    have u5 : v255 := fromNegation (fun z => c767 u3 a19 z a8)
    have u6 : v102 := fromNegation (fun z => c929 u5 z a1 a2 a0 a9 a10 a14 a16 a12 a8 a7)
    have u7 : ¬ v1 := fun z => c126 z a15 u6
    have u8 : ¬ v175 := fun z => c191 a18 z u4
    have u9 : ¬ v205 := fun z => c249 a4 z u5
    have u10 : ¬ v163 := fun z => c931 u9 u5 a5 a10 a11 a13 a9 z a12 a14 a8 a2 a15 u8 a0 a1 a16
    have u11 : v15 := fromNegation (fun z => c322 z u10 u0 a8)
    have u12 : v93 := fromNegation (fun z => c380 z u10 u0 a8)
    have u13 : v33 := fromNegation (fun z => c446 u11 u7 z a7)
    have u14 : v222 := fromNegation (fun z => c633 u12 a3 a0 z)
    have u15 : v116 := fromNegation (fun z => c635 u12 z a1 a6)
    have u16 : ¬ v81 := fun z => c197 z u14 a17
    exact c497 u13 u15 a2 u16
  have c933 : (¬ v163) → v31 → (¬ v237) → (¬ v26) → (¬ v118) → (¬ v173) → (¬ v96) → v252 → (¬ v249) → (¬ v262) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v15 := fromNegation (fun z => c322 z a0 u2 a9)
    have u4 : v93 := fromNegation (fun z => c380 z a0 u2 a9)
    have u5 : v222 := fromNegation (fun z => c633 u4 a6 a5 z)
    have u6 : v116 := fromNegation (fun z => c635 u4 z a2 a8)
    have u7 : v90 := fromNegation (fun z => c54 z u4 a4)
    have u8 : ¬ v81 := fun z => c197 z u5 a7
    have u9 : ¬ v33 := fun z => c497 z u6 a3 u8
    have u10 : v102 := fromNegation (fun z => c596 u7 z u0 u1)
    have u11 : ¬ v1 := fun z => c126 z a1 u10
    exact c446 u3 u11 u9 a4
  have c934 : (¬ v118) → v52 → v134 → (¬ v6) → (¬ v25) → (¬ v149) → (¬ v250) → (¬ v173) → (¬ v96) → (¬ v262) → (¬ v26) → v31 → v221 → (¬ v135) → v0 → v166 → (¬ v239) → (¬ v249) → (¬ v237) → (¬ v178) → v252 → (¬ v87) → (¬ v216) → v69 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v165 := fromNegation (fun z => c7 z)
    have u4 : ¬ v126 := fun z => c221 z u3 u1
    have u5 : v171 := fromNegation (fun z => c725 u3 u1 z u2)
    have u6 : ¬ v200 := fun z => c833 z
    have u7 : ¬ v154 := fun z => c71 a13 z u6
    have u8 : v246 := fromNegation (fun z => c379 a21 a13 u6 z)
    have u9 : v255 := fromNegation (fun z => c767 u8 a16 z a9)
    have u10 : v127 := fromNegation (fun z => c932 a7 a18 a10 a8 a15 a1 a17 a0 a9 z a6 a19 a13 a21 u7 a11 a22 a20 a23 a16)
    have u11 : v141 := fromNegation (fun z => c69 u10 z u5)
    have u12 : ¬ v61 := fun z => c173 z u10 u5
    have u13 : ¬ v205 := fun z => c249 a15 z u9
    have u14 : v23 := fromNegation (fun z => c467 a11 z u12 u4)
    have u15 : ¬ v64 := fun z => c114 a14 u14 z
    have u16 : ¬ v62 := fun z => c140 u14 z a2
    have u17 : ¬ v63 := fun z => c141 u14 z u11
    have u18 : ¬ v81 := fun z => c569 z a12 u15 a5
    have u19 : ¬ v60 := fun z => c580 z u16 a13 u6
    have u20 : v124 := fromNegation (fun z => c373 u19 z u0 a9)
    have u21 : ¬ v104 := fun z => c496 a11 z a10 u18
    have u22 : v223 := fromNegation (fun z => c666 u20 a8 a7 z)
    have u23 : v203 := fromNegation (fun z => c669 u20 u21 z a6)
    have u24 : v116 := fromNegation (fun z => c670 u20 z a18 a6)
    have u25 : ¬ v143 := fun z => c234 z u22 u9
    have u26 : ¬ v57 := fun z => c554 z u24 u17 u25
    have u27 : ¬ v76 := fun z => c567 z u23 u15 a5
    have u28 : ¬ v5 := fun z => c436 z a3 u26 a0
    have u29 : ¬ v51 := fun z => c538 z a4 u27 u13
    exact c308 u28 u29 u0 a9
  have c935 : (¬ v118) → (¬ v149) → v52 → v198 → (¬ v25) → (¬ v6) → (¬ v250) → (¬ v173) → (¬ v96) → (¬ v26) → v31 → v221 → v0 → (¬ v249) → (¬ v262) → (¬ v178) → (¬ v216) → v69 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v166 := fromNegation (fun z => c81 u4 z a3)
    have u6 : ¬ v126 := fun z => c221 z u4 u2
    have u7 : ¬ v237 := fun z => c242 u4 a3 z
    have u8 : ¬ v238 := fun z => c243 u4 a3 z
    have u9 : ¬ v239 := fun z => c244 u4 a3 z
    have u10 : v252 := fromNegation (fun z => c400 u8 z u1 a14)
    have u11 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v163 := fromNegation (fun z => c933 z a10 u7 a9 a0 a7 a8 u10 a13 a14)
    have u14 : v134 := fromNegation (fun z => c714 u13 z u0 a16)
    have u15 : ¬ v87 := fun z => c155 a2 z u14
    have u16 : v135 := fromNegation (fun z => c934 a0 a2 u14 a5 a4 a1 a6 a7 a8 a14 a9 a10 a11 z a12 u5 u9 a13 u7 a15 u10 u15 a16 a17)
    have u17 : v127 := fromNegation (fun z => c687 u16 a3 z a7)
    have u18 : v141 := fromNegation (fun z => c692 u16 u2 z u3)
    have u19 : ¬ v61 := fun z => c173 z u17 u11
    have u20 : v23 := fromNegation (fun z => c467 a10 z u19 u6)
    have u21 : ¬ v64 := fun z => c114 a12 u20 z
    have u22 : ¬ v63 := fun z => c141 u20 z u18
    have u23 : ¬ v75 := fun z => c564 z u2 u21 a1
    have u24 : ¬ v81 := fun z => c569 z a11 u21 a1
    have u25 : v246 := fromNegation (fun z => c353 a4 u23 u12 z)
    have u26 : ¬ v104 := fun z => c496 a10 z a9 u24
    have u27 : ¬ v34 := fun z => c517 z a4 u23 u12
    have u28 : v255 := fromNegation (fun z => c767 u25 u9 z a14)
    have u29 : ¬ v205 := fun z => c249 u5 z u28
    have u30 : v124 := fromNegation (fun z => c361 u27 z u1 a14)
    have u31 : v223 := fromNegation (fun z => c666 u30 a8 a7 z)
    have u32 : v203 := fromNegation (fun z => c669 u30 u26 z a6)
    have u33 : v116 := fromNegation (fun z => c670 u30 z u7 a6)
    have u34 : ¬ v143 := fun z => c234 z u31 u28
    have u35 : ¬ v57 := fun z => c554 z u33 u22 u34
    have u36 : ¬ v76 := fun z => c567 z u32 u21 a1
    have u37 : ¬ v5 := fun z => c436 z a5 u35 a0
    have u38 : ¬ v51 := fun z => c538 z a4 u36 u29
    exact c308 u37 u38 u1 a14
  have c936 : (¬ v75) → (¬ v198) → (¬ v25) → (¬ v262) → False := fun a0 a1 a2 a3 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v238 := fromNegation (fun z => c351 a2 a0 a1 z)
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : ¬ v252 := fun z => c270 u0 u2 z
    have u5 : v50 := fromNegation (fun z => c372 z u4 u1 a3)
    exact c534 u5 a2 a0 u3
  have c937 : (¬ v262) → (¬ v198) → v135 → (¬ v23) → v209 → v69 → (¬ v103) → (¬ v127) → (¬ v173) → (¬ v174) → v52 → (¬ v178) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v62 := fun z => c179 z a2 u2
    have u4 : v128 := fromNegation (fun z => c691 a2 u2 z a11)
    have u5 : ¬ v86 := fun z => c154 a10 z u4
    have u6 : v222 := fromNegation (fun z => c376 u5 a7 a8 z)
    have u7 : ¬ v121 := fun z => c642 z u5 a7 a9
    have u8 : v252 := fromNegation (fun z => c386 u7 z u1 a0)
    have u9 : ¬ v238 := fun z => c270 u0 z u8
    have u10 : v254 := fromNegation (fun z => c382 a6 a1 u9 z)
    have u11 : v227 := fromNegation (fun z => c763 u6 u10 z a0)
    have u12 : ¬ v175 := fun z => c191 a5 z u11
    have u13 : ¬ v124 := fun z => c660 z u5 a7 u12
    have u14 : ¬ v138 := fun z => c709 z a4 a7 u12
    have u15 : v34 := fromNegation (fun z => c361 z u13 u1 a0)
    exact c516 u15 a3 u3 u14
  have c938 : (¬ v262) → (¬ v216) → (¬ v198) → (¬ v238) → v52 → (¬ v135) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v87 := fromNegation (fun z => c377 z a5 a2 a3)
    have u3 : ¬ v93 := fun z => c634 z a6 a2 a3
    have u4 : ¬ v134 := fun z => c155 a4 u2 z
    have u5 : v163 := fromNegation (fun z => c380 u3 z u1 a0)
    exact c714 u5 u4 u0 a1
  have c939 : (¬ v262) → (¬ v6) → v52 → (¬ v216) → (¬ v103) → v209 → v69 → (¬ v173) → (¬ v174) → (¬ v178) → v31 → v0 → (¬ v149) → (¬ v25) → (¬ v215) → (¬ v118) → (¬ v250) → (¬ v96) → (¬ v26) → v221 → (¬ v249) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : ¬ v126 := fun z => c221 z u5 u3
    have u7 : v171 := fromNegation (fun z => c725 u5 u3 z u4)
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : ¬ v198 := fun z => c935 a15 a12 a2 z a13 a1 a16 a7 a17 a18 a10 a19 a11 a20 a0 a9 a3 a6
    have u10 : v75 := fromNegation (fun z => c936 z u9 a13 a0)
    have u11 : v64 := fromNegation (fun z => c564 u10 u3 z a12)
    have u12 : ¬ v23 := fun z => c114 a11 z u11
    have u13 : v61 := fromNegation (fun z => c467 a10 u12 z u6)
    have u14 : ¬ v127 := fun z => c173 u13 z u7
    have u15 : ¬ v135 := fun z => c937 a0 u9 z u12 a5 a6 a4 u14 a7 a8 a2 a9
    have u16 : v238 := fromNegation (fun z => c938 a0 a3 u9 z a2 u15 a4)
    have u17 : ¬ v252 := fun z => c270 u1 u16 z
    have u18 : v121 := fromNegation (fun z => c386 z u17 u2 a0)
    have u19 : v158 := fromNegation (fun z => c391 z u17 u2 a0)
    have u20 : v87 := fromNegation (fun z => c643 u18 z u15 u8)
    have u21 : v134 := fromNegation (fun z => c707 u19 z u0 a14)
    exact c155 a2 u20 u21
  have c940 : (¬ v136) → (¬ v252) → (¬ v96) → (¬ v262) → v69 → (¬ v29) → (¬ v1) → (¬ v103) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v167 := fromNegation (fun z => c83 u4 z u2)
    have u7 : ¬ v193 := fun z => c92 u0 z u3
    have u8 : ¬ v208 := fun z => c251 u6 z u5
    have u9 : v21 := fromNegation (fun z => c329 z a1 u1 a3)
    have u10 : v158 := fromNegation (fun z => c391 z a1 u1 a3)
    have u11 : v93 := fromNegation (fun z => c462 u9 a6 a5 z)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : ¬ v195 := fun z => c94 u7 z u8
    have u14 : ¬ v91 := fun z => c623 z u10 a7 u12
    have u15 : v160 := fromNegation (fun z => c297 a6 a5 u14 z)
    have u16 : v163 := fromNegation (fun z => c722 u15 z u1 a3)
    have u17 : v206 := fromNegation (fun z => c74 a0 u15 z)
    have u18 : v175 := fromNegation (fun z => c646 u11 u16 a2 z)
    have u19 : v227 := fromNegation (fun z => c750 u17 u13 z a3)
    exact c191 a4 u18 u19
  have c941 : (¬ v262) → v91 → (¬ v198) → v69 → (¬ v96) → (¬ v138) → (¬ v135) → (¬ v52) → (¬ v103) → (¬ v238) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v167 := fromNegation (fun z => c83 u6 z u3)
    have u9 : ¬ v193 := fun z => c92 u0 z u5
    have u10 : ¬ v208 := fun z => c251 u8 z u7
    have u11 : ¬ v93 := fun z => c634 z a8 a2 a9
    have u12 : ¬ v195 := fun z => c94 u9 z u10
    have u13 : v164 := fromNegation (fun z => c338 u4 a7 u11 z)
    have u14 : v163 := fromNegation (fun z => c380 u11 z u2 a0)
    have u15 : v239 := fromNegation (fun z => c715 u14 a6 a2 z)
    have u16 : v210 := fromNegation (fun z => c75 a5 u13 z)
    have u17 : ¬ v255 := fun z => c271 u1 u15 z
    have u18 : v159 := fromNegation (fun z => c724 u13 z u17 a0)
    have u19 : v227 := fromNegation (fun z => c752 u16 u12 z a0)
    have u20 : ¬ v175 := fun z => c191 a3 z u19
    exact c645 a1 u18 a4 u20
  have c942 : v31 → (¬ v26) → (¬ v52) → (¬ v118) → (¬ v173) → (¬ v96) → (¬ v249) → (¬ v262) → (¬ v250) → v69 → (¬ v103) → (¬ v174) → v54 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : v228 := fromNegation (fun z => c2 z)
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : ¬ v29 := fun z => c21 u4 z a2
    have u7 : v62 := fromNegation (fun z => c34 a2 a12 z)
    have u8 : ¬ v135 := fun z => c179 u7 z u3
    have u9 : v87 := fromNegation (fun z => c331 u4 a2 z u8)
    have u10 : ¬ v136 := fun z => c599 u9 z a5 a4
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v90 := fromNegation (fun z => c924 z a12 a2)
    have u13 : ¬ v154 := fun z => c71 u8 z u11
    have u14 : ¬ v138 := fun z => c72 u8 z u11
    have u15 : v102 := fromNegation (fun z => c596 u12 z u0 u1)
    have u16 : ¬ v152 := fun z => c600 u12 z a5 a4
    have u17 : ¬ v1 := fun z => c126 z a0 u15
    have u18 : v252 := fromNegation (fun z => c940 u10 z a5 a7 a9 u6 u17 a10)
    have u19 : ¬ v238 := fun z => c270 u2 z u18
    have u20 : ¬ v158 := fun z => c77 u13 z u19
    have u21 : v91 := fromNegation (fun z => c337 u4 a2 z u20)
    have u22 : v198 := fromNegation (fun z => c941 a7 u21 z a9 a5 u14 u8 a2 a10 u19)
    have u23 : ¬ v237 := fun z => c242 u5 u22 z
    have u24 : ¬ v163 := fun z => c716 z u16 u23 a8
    exact c933 u24 a0 u23 a1 a3 a4 a5 u18 a6 a7
  have c943 : (¬ v135) → v163 → (¬ v250) → (¬ v26) → (¬ v216) → (¬ v262) → v52 → (¬ v103) → (¬ v127) → (¬ v173) → v1 → (¬ v124) → v134 → (¬ v87) → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    have u0 : v228 := fromNegation (fun z => c2 z)
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v165 := fromNegation (fun z => c7 z)
    have u3 : ¬ v200 := fun z => c833 z
    have u4 : ¬ v154 := fun z => c71 a0 z u3
    have u5 : v29 := fromNegation (fun z => c355 z a13 a0 u3)
    have u6 : ¬ v121 := fun z => c643 z a13 a0 u3
    have u7 : v38 := fromNegation (fun z => c930 z a11 u4 a12 a0 a5)
    have u8 : ¬ v86 := fun z => c121 a10 u5 z
    have u9 : v222 := fromNegation (fun z => c376 u8 a8 a9 z)
    have u10 : v252 := fromNegation (fun z => c386 u6 z u1 a5)
    have u11 : ¬ v81 := fun z => c197 z u9 u10
    have u12 : ¬ v238 := fun z => c270 u0 z u10
    have u13 : v198 := fromNegation (fun z => c377 a13 a0 z u12)
    have u14 : ¬ v152 := fun z => c498 u7 z a3 u11
    have u15 : v237 := fromNegation (fun z => c716 a1 u14 z a2)
    exact c242 u2 u13 u15
  have c944 : (¬ v262) → False := fun a0 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v212 := fun z => c1 z
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v219 := fromNegation (fun z => c9 z)
    have u9 : v167 := fromNegation (fun z => c83 u6 z u3)
    have u10 : ¬ v196 := fun z => c91 u0 z u5
    have u11 : ¬ v193 := fun z => c92 u0 z u5
    have u12 : v256 := fromNegation (fun z => c112 z u7 u2)
    have u13 : ¬ v95 := fun z => c208 z u6 u3
    have u14 : ¬ v126 := fun z => c221 z u6 u3
    have u15 : ¬ v207 := fun z => c250 u9 z u12
    have u16 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u17 : ¬ v200 := fun z => c833 z
    have u18 : ¬ v194 := fun z => c93 u11 z u15
    have u19 : ¬ v197 := fun z => c95 u10 z u15
    have u20 : v226 := fromNegation (fun z => c395 u18 z u2 a0)
    have u21 : v235 := fromNegation (fun z => c396 u19 z u2 a0)
    have u22 : v244 := fromNegation (fun z => c398 u17 z u2 a0)
    have u23 : v233 := fromNegation (fun z => c758 u8 u22 u5 z)
    have u24 : v236 := fromNegation (fun z => c106 u23 z u7)
    have u25 : ¬ v80 := fun z => c196 z u8 u22
    have u26 : ¬ v110 := fun z => c217 z u8 u22
    have u27 : ¬ v142 := fun z => c232 z u8 u22
    have u28 : ¬ v149 := fun z => c240 z u23 u7
    have u29 : ¬ v215 := fun z => c252 u16 z u21
    have u30 : ¬ v216 := fun z => c253 u16 z u24
    have u31 : ¬ v172 := fun z => c255 z u8 u22
    have u32 : ¬ v178 := fun z => c262 z u23 u7
    have u33 : v0 := fromNegation (fun z => c865 a0 z u32 u31 u22 u20 u30 u29 u25 u26)
    have u34 : ¬ v103 := fun z => c903 a0 z u31 u27 u33 u20 u22 u30 u32 u29 u28
    have u35 : ¬ v118 := fun z => c58 u34 z u17
    have u36 : ¬ v106 := fun z => c59 u34 z u17
    have u37 : v54 := fromNegation (fun z => c343 u4 z u34 u17)
    have u38 : v209 := fromNegation (fun z => c384 u36 z u2 a0)
    have u39 : v74 := fromNegation (fun z => c912 z u37)
    have u40 : v53 := fromNegation (fun z => c37 z u37 u13)
    have u41 : v55 := fromNegation (fun z => c41 u37 z u39)
    have u42 : ¬ v25 := fun z => c118 u33 z u39
    have u43 : ¬ v96 := fun z => c160 u40 z u16
    have u44 : v69 := fromNegation (fun z => c923 a0 u32 z u31 u42 u33 u30 u37 u34 u43 u22 u41 u35)
    have u45 : v79 := fromNegation (fun z => c48 u44 z u16)
    have u46 : ¬ v26 := fun z => c119 u33 z u45
    have u47 : ¬ v213 := fun z => c188 u44 u16 z
    have u48 : ¬ v174 := fun z => c190 u44 z u20
    have u49 : v229 := fromNegation (fun z => c741 u3 u0 u47 z)
    have u50 : ¬ v249 := fun z => c272 u49 z u12
    have u51 : ¬ v250 := fun z => c273 u49 z u7
    have u52 : v221 := fromNegation (fun z => c759 u8 u22 z u51)
    have u53 : ¬ v173 := fun z => c189 u44 z u52
    have u54 : v31 := fromNegation (fun z => c928 a0 u43 z u53 u31 u37 u35 u51 u30 u44 u47 u34)
    have u55 : v52 := fromNegation (fun z => c942 u54 u46 z u35 u53 u43 u50 a0 u51 u44 u34 u48 u37)
    have u56 : v6 := fromNegation (fun z => c939 a0 z u55 u30 u34 u38 u44 u53 u48 u32 u54 u33 u28 u42 u29 u35 u51 u43 u46 u52 u50)
    have u57 : v1 := fromNegation (fun z => c10 z u56 u4)
    have u58 : ¬ v102 := fun z => c126 u57 u54 z
    have u59 : ¬ v90 := fun z => c596 z u58 u0 u1
    have u60 : ¬ v124 := fun z => c667 z u58 u0 u30
    have u61 : ¬ v93 := fun z => c54 u59 z u35
    have u62 : v34 := fromNegation (fun z => c361 z u60 u2 a0)
    have u63 : v163 := fromNegation (fun z => c380 u61 z u2 a0)
    have u64 : v75 := fromNegation (fun z => c517 u62 u42 z u17)
    have u65 : v64 := fromNegation (fun z => c564 u64 u3 z u28)
    have u66 : v134 := fromNegation (fun z => c714 u63 z u0 u30)
    have u67 : ¬ v23 := fun z => c114 u33 z u65
    have u68 : ¬ v87 := fun z => c155 u55 z u66
    have u69 : v61 := fromNegation (fun z => c467 u54 u67 z u14)
    have u70 : ¬ v127 := fun z => c173 u69 z u16
    have u71 : v135 := fromNegation (fun z => c943 z u63 u51 u46 u30 a0 u55 u34 u70 u53 u57 u60 u66 u68)
    have u72 : ¬ v198 := fun z => c687 u71 z u70 u53
    exact c937 a0 u72 u71 u67 u38 u44 u34 u70 u53 u48 u55 u32
  have c945 : (¬ v173) → v198 → v52 → v221 → v229 → (¬ v88) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v257 := fromNegation (fun z => c111 z u5 u0)
    have u8 : v256 := fromNegation (fun z => c112 z u5 u0)
    have u9 : ¬ v95 := fun z => c208 z u4 u1
    have u10 : ¬ v249 := fun z => c267 a3 z u7
    have u11 : v171 := fromNegation (fun z => c725 u4 u1 z u3)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : ¬ v162 := fun z => c241 z u5 u13
    have u15 : ¬ v233 := fun z => c275 z u5 u13
    have u16 : ¬ v244 := fun z => c758 u6 z u3 u15
    have u17 : ¬ v161 := fun z => c80 z u14 u8
    have u18 : ¬ v232 := fun z => c105 z u15 u8
    have u19 : v17 := fromNegation (fun z => c325 z u12 u16 u0)
    have u20 : v43 := fromNegation (fun z => c369 z u12 u16 u0)
    have u21 : v103 := fromNegation (fun z => c383 z u12 u16 u0)
    have u22 : v135 := fromNegation (fun z => c388 z u12 u16 u0)
    have u23 : v59 := fromNegation (fun z => c511 u20 u1 u2 z)
    have u24 : v143 := fromNegation (fun z => c602 u21 a1 a5 z)
    have u25 : v96 := fromNegation (fun z => c604 u21 a1 z a0)
    have u26 : v127 := fromNegation (fun z => c687 u22 a1 z a0)
    have u27 : ¬ v10 := fun z => c138 z u25 u11
    have u28 : ¬ v53 := fun z => c160 z u25 u11
    have u29 : ¬ v61 := fun z => c173 z u26 u11
    have u30 : ¬ v63 := fun z => c181 z u24 a3
    have u31 : ¬ v172 := fun z => c210 u25 z u6
    have u32 : v0 := fromNegation (fun z => c282 z u2 u28 u9)
    have u33 : v169 := fromNegation (fun z => c340 u2 u28 u9 z)
    have u34 : v98 := fromNegation (fun z => c485 u20 u2 u28 z)
    have u35 : v183 := fromNegation (fun z => c735 u33 z u16 u0)
    have u36 : v92 := fromNegation (fun z => c624 u34 u35 z u17)
    have u37 : v66 := fromNegation (fun z => c36 u23 z u36)
    have u38 : ¬ v23 := fun z => c115 u32 z u37
    have u39 : v129 := fromNegation (fun z => c487 u20 u38 u29 z)
    have u40 : v142 := fromNegation (fun z => c488 u20 u38 u30 z)
    have u41 : v149 := fromNegation (fun z => c695 u39 u35 z u18)
    have u42 : v157 := fromNegation (fun z => c701 u40 u6 z u10)
    have u43 : ¬ v89 := fun z => c158 a2 z u41
    have u44 : ¬ v91 := fun z => c159 a2 z u42
    have u45 : v29 := fromNegation (fun z => c500 u20 a1 z u44)
    have u46 : v148 := fromNegation (fun z => c603 u21 a1 u43 z)
    have u47 : ¬ v1 := fun z => c123 z u45 u36
    have u48 : ¬ v64 := fun z => c184 z u46 a4
    have u49 : ¬ v40 := fun z => c481 z u11 u38 u48
    have u50 : ¬ v3 := fun z => c13 u47 z u27
    exact c430 u19 u50 u49 u31
  have c946 : (¬ v88) → v252 → (¬ v23) → v237 → v221 → False := fun a0 a1 a2 a3 a4 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : ¬ v238 := fun z => c270 u1 z a1
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : v262 := fromNegation (fun z => c944 z)
    have u10 : v217 := fromNegation (fun z => c102 z u6 u7)
    have u11 : ¬ v142 := fun z => c231 z u10 a3
    have u12 : ¬ v233 := fun z => c275 z u5 u9
    have u13 : ¬ v209 := fun z => c746 z u0 u4 u12
    have u14 : ¬ v244 := fun z => c758 u6 z u4 u12
    have u15 : ¬ v222 := fun z => c760 z a1 u4 u12
    have u16 : v43 := fromNegation (fun z => c369 z u8 u14 u2)
    have u17 : v75 := fromNegation (fun z => c374 z u8 u14 u2)
    have u18 : v103 := fromNegation (fun z => c383 z u8 u14 u2)
    have u19 : v63 := fromNegation (fun z => c488 u16 a2 z u11)
    have u20 : ¬ v25 := fun z => c146 z u17 u3
    have u21 : ¬ v54 := fun z => c165 z u18 u3
    have u22 : ¬ v143 := fun z => c181 u19 z a4
    have u23 : v78 := fromNegation (fun z => c354 u20 z u13 u2)
    have u24 : ¬ v106 := fun z => c636 z a0 u22 u15
    exact c42 u21 u23 u24
  have c947 : v52 → v96 → v221 → (¬ v198) → v237 → (¬ v88) → (¬ v147) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v95 := fun z => c208 z u5 u2
    have u10 : ¬ v172 := fun z => c210 a1 z u7
    have u11 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : ¬ v53 := fun z => c160 z a1 u11
    have u15 : ¬ v162 := fun z => c241 z u6 u13
    have u16 : ¬ v225 := fun z => c269 z u6 u13
    have u17 : ¬ v233 := fun z => c275 z u6 u13
    have u18 : v0 := fromNegation (fun z => c282 z u3 u14 u9)
    have u19 : v169 := fromNegation (fun z => c340 u3 u14 u9 z)
    have u20 : ¬ v209 := fun z => c746 z u0 u4 u17
    have u21 : ¬ v244 := fun z => c758 u7 z u4 u17
    have u22 : ¬ v161 := fun z => c80 z u15 u8
    have u23 : ¬ v224 := fun z => c104 z u16 u8
    have u24 : ¬ v232 := fun z => c105 z u17 u8
    have u25 : v43 := fromNegation (fun z => c369 z u12 u21 u1)
    have u26 : v75 := fromNegation (fun z => c374 z u12 u21 u1)
    have u27 : v135 := fromNegation (fun z => c388 z u12 u21 u1)
    have u28 : v98 := fromNegation (fun z => c485 u25 u3 u14 z)
    have u29 : v59 := fromNegation (fun z => c511 u25 u2 u3 z)
    have u30 : v183 := fromNegation (fun z => c735 u19 z u21 u1)
    have u31 : ¬ v204 := fun z => c744 z u0 u4 u24
    have u32 : ¬ v215 := fun z => c100 u4 z u23
    have u33 : ¬ v4 := fun z => c131 z u25 u2
    have u34 : ¬ v25 := fun z => c146 z u26 u2
    have u35 : ¬ v62 := fun z => c179 z u27 u2
    have u36 : v46 := fromNegation (fun z => c307 u33 z u20 u1)
    have u37 : v78 := fromNegation (fun z => c354 u34 z u20 u1)
    have u38 : v235 := fromNegation (fun z => c393 u0 u32 z u1)
    have u39 : v136 := fromNegation (fun z => c584 u37 u35 z u31)
    have u40 : v92 := fromNegation (fun z => c624 u28 u30 z u22)
    have u41 : v44 := fromNegation (fun z => c31 z u36 u31)
    have u42 : v66 := fromNegation (fun z => c36 u29 z u40)
    have u43 : ¬ v23 := fun z => c115 u18 z u42
    have u44 : v64 := fromNegation (fun z => c489 u25 u43 z a6)
    have u45 : v99 := fromNegation (fun z => c504 u41 u3 u14 z)
    have u46 : ¬ v252 := fun z => c946 a5 z u43 a4 a2
    have u47 : ¬ v150 := fun z => c185 u44 z u38
    have u48 : v238 := fromNegation (fun z => c397 a3 z u46 u1)
    have u49 : v185 := fromNegation (fun z => c736 u19 z u46 u1)
    have u50 : ¬ v217 := fun z => c757 z u48 u4 u24
    have u51 : v89 := fromNegation (fun z => c626 u45 u49 z u47)
    have u52 : v127 := fromNegation (fun z => c689 u39 z u10 u50)
    have u53 : ¬ v149 := fun z => c158 a0 u51 z
    have u54 : ¬ v61 := fun z => c173 z u52 u11
    have u55 : v129 := fromNegation (fun z => c487 u25 u43 u54 z)
    exact c695 u55 u30 u53 u24
  have c948 : (¬ v88) → (¬ v173) → (¬ v24) → v52 → v229 → False := fun a0 a1 a2 a3 a4 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v219 := fromNegation (fun z => c9 z)
    have u9 : v256 := fromNegation (fun z => c112 z u7 u2)
    have u10 : ¬ v241 := fun z => c245 u6 u3 z
    have u11 : v221 := fromNegation (fun z => c726 u6 u3 a1 z)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : ¬ v198 := fun z => c945 a1 z a3 u11 a4 a0
    have u15 : v237 := fromNegation (fun z => c96 u14 u3 z)
    have u16 : v218 := fromNegation (fun z => c103 z u8 u10)
    have u17 : ¬ v147 := fun z => c236 z u1 u15
    have u18 : ¬ v176 := fun z => c258 z u1 u15
    have u19 : ¬ v225 := fun z => c269 z u7 u13
    have u20 : ¬ v233 := fun z => c275 z u7 u13
    have u21 : ¬ v209 := fun z => c746 z u0 u5 u20
    have u22 : ¬ v244 := fun z => c758 u8 z u5 u20
    have u23 : ¬ v96 := fun z => c947 a3 z u11 u14 u15 a0 u17
    have u24 : ¬ v224 := fun z => c104 z u19 u9
    have u25 : ¬ v232 := fun z => c105 z u20 u9
    have u26 : v43 := fromNegation (fun z => c369 z u12 u22 u2)
    have u27 : v75 := fromNegation (fun z => c374 z u12 u22 u2)
    have u28 : v103 := fromNegation (fun z => c383 z u12 u22 u2)
    have u29 : v70 := fromNegation (fun z => c491 u26 a2 z u18)
    have u30 : ¬ v204 := fun z => c744 z u0 u5 u25
    have u31 : ¬ v215 := fun z => c100 u5 z u24
    have u32 : ¬ v25 := fun z => c146 z u27 u3
    have u33 : ¬ v54 := fun z => c165 z u28 u3
    have u34 : v104 := fromNegation (fun z => c345 u4 u33 z u30)
    have u35 : v78 := fromNegation (fun z => c354 u32 z u21 u2)
    have u36 : v235 := fromNegation (fun z => c393 u0 u31 z u2)
    have u37 : v106 := fromNegation (fun z => c42 u33 u35 z)
    have u38 : ¬ v179 := fun z => c194 u29 z u36
    have u39 : v222 := fromNegation (fun z => c637 u37 u23 a1 z)
    have u40 : ¬ v252 := fun z => c760 u39 z u5 u20
    have u41 : v238 := fromNegation (fun z => c397 u14 z u40 u2)
    have u42 : ¬ v217 := fun z => c757 z u41 u5 u25
    have u43 : v142 := fromNegation (fun z => c607 u34 a0 z u42)
    have u44 : v172 := fromNegation (fun z => c608 u34 u23 z u42)
    have u45 : v128 := fromNegation (fun z => c699 u43 u8 z u38)
    have u46 : ¬ v86 := fun z => c154 a3 z u45
    have u47 : ¬ v127 := fun z => c223 z u44 u16
    exact c606 u34 u46 u47 a1
  have c949 : (¬ v88) → v198 → (¬ v29) → v52 → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : ¬ v214 := fun z => c6 z
    have u2 : v258 := fromNegation (fun z => c8 z)
    have u3 : v219 := fromNegation (fun z => c9 z)
    have u4 : v256 := fromNegation (fun z => c112 z u2 u0)
    have u5 : ¬ v200 := fun z => c833 z
    have u6 : v262 := fromNegation (fun z => c944 z)
    have u7 : ¬ v233 := fun z => c275 z u2 u6
    have u8 : ¬ v250 := fun z => c276 z u2 u6
    have u9 : ¬ v244 := fun z => c758 u3 z u1 u7
    have u10 : ¬ v249 := fun z => c110 z u8 u4
    have u11 : v43 := fromNegation (fun z => c369 z u5 u9 u0)
    have u12 : v142 := fromNegation (fun z => c492 u11 a2 a0 z)
    have u13 : v91 := fromNegation (fun z => c500 u11 a1 a2 z)
    have u14 : v157 := fromNegation (fun z => c701 u12 u3 z u10)
    exact c159 a3 u13 u14
  have c950 : v69 → (¬ v221) → (¬ v96) → (¬ v192) → v222 → v229 → v198 → v29 → v53 → v143 → v173 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v252 := fun z => c233 a9 a4 z
    have u10 : ¬ v238 := fun z => c243 u5 a6 z
    have u11 : ¬ v249 := fun z => c272 a5 z u8
    have u12 : ¬ v250 := fun z => c273 a5 z u6
    have u13 : v262 := fromNegation (fun z => c400 u10 u9 u1 z)
    have u14 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u15 : ¬ v200 := fun z => c743 z a3 a1 u11
    have u16 : ¬ v244 := fun z => c759 u7 z a1 u12
    have u17 : ¬ v162 := fun z => c241 z u6 u13
    have u18 : ¬ v188 := fun z => c265 z u6 u13
    have u19 : ¬ v233 := fun z => c275 z u6 u13
    have u20 : v16 := fromNegation (fun z => c323 z u0 u4 u19)
    have u21 : v42 := fromNegation (fun z => c367 z u0 u4 u19)
    have u22 : v43 := fromNegation (fun z => c369 z u15 u16 u1)
    have u23 : v103 := fromNegation (fun z => c383 z u15 u16 u1)
    have u24 : v59 := fromNegation (fun z => c511 u22 u2 u3 z)
    have u25 : v109 := fromNegation (fun z => c614 u23 u2 z u4)
    have u26 : ¬ v161 := fun z => c80 z u17 u8
    have u27 : ¬ v187 := fun z => c89 z u18 u8
    have u28 : ¬ v232 := fun z => c105 z u19 u8
    have u29 : v131 := fromNegation (fun z => c702 a9 a4 z u27)
    have u30 : v178 := fromNegation (fun z => c732 a10 a4 z u28)
    have u31 : v184 := fromNegation (fun z => c86 u30 z a5)
    have u32 : ¬ v86 := fun z => c151 a7 z u29
    have u33 : ¬ v97 := fun z => c162 a8 z u30
    have u34 : v130 := fromNegation (fun z => c601 u23 a6 u32 z)
    have u35 : v177 := fromNegation (fun z => c605 u23 a6 u33 z)
    have u36 : ¬ v61 := fun z => c176 z u34 u31
    have u37 : ¬ v128 := fun z => c227 z u35 a5
    have u38 : ¬ v55 := fun z => c546 z u25 u36 u37
    have u39 : ¬ v127 := fun z => c70 z u37 u14
    have u40 : v0 := fromNegation (fun z => c421 u20 z u3 u38)
    have u41 : v23 := fromNegation (fun z => c476 u21 z u36 u39)
    have u42 : v110 := fromNegation (fun z => c486 u22 u3 u38 z)
    have u43 : v92 := fromNegation (fun z => c631 u42 u7 z u26)
    have u44 : v66 := fromNegation (fun z => c36 u24 z u43)
    exact c115 u40 u41 u44
  have c951 : (¬ v61) → v198 → v229 → (¬ v127) → v0 → v53 → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : v262 := fromNegation (fun z => c944 z)
    have u10 : ¬ v162 := fun z => c241 z u5 u9
    have u11 : ¬ v233 := fun z => c275 z u5 u9
    have u12 : v42 := fromNegation (fun z => c367 z u0 u4 u11)
    have u13 : v23 := fromNegation (fun z => c476 u12 z a0 a3)
    have u14 : ¬ v244 := fun z => c758 u6 z u4 u11
    have u15 : ¬ v161 := fun z => c80 z u10 u7
    have u16 : ¬ v232 := fun z => c105 z u11 u7
    have u17 : ¬ v66 := fun z => c115 a4 u13 z
    have u18 : v43 := fromNegation (fun z => c369 z u8 u14 u1)
    have u19 : v75 := fromNegation (fun z => c374 z u8 u14 u1)
    have u20 : v103 := fromNegation (fun z => c383 z u8 u14 u1)
    have u21 : v59 := fromNegation (fun z => c511 u18 u2 u3 z)
    have u22 : v172 := fromNegation (fun z => c550 u19 a0 a3 z)
    have u23 : v109 := fromNegation (fun z => c614 u20 u2 z u4)
    have u24 : v178 := fromNegation (fun z => c730 u22 u6 z u16)
    have u25 : ¬ v92 := fun z => c36 u21 u17 z
    have u26 : ¬ v97 := fun z => c162 a5 z u24
    have u27 : v177 := fromNegation (fun z => c605 u20 a1 u26 z)
    have u28 : ¬ v110 := fun z => c631 z u6 u25 u15
    have u29 : ¬ v128 := fun z => c227 z u27 a2
    have u30 : v55 := fromNegation (fun z => c486 u18 u3 z u28)
    exact c546 u30 u23 a0 u29
  have c952 : v29 → (¬ v24) → v229 → v61 → v178 → v198 → (¬ v88) → v53 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : v184 := fromNegation (fun z => c86 a4 z a2)
    have u7 : v256 := fromNegation (fun z => c112 z u4 u1)
    have u8 : ¬ v97 := fun z => c162 a7 z a4
    have u9 : ¬ v130 := fun z => c176 a3 z u6
    have u10 : ¬ v232 := fun z => c261 a4 z u7
    have u11 : ¬ v233 := fun z => c262 a4 z u4
    have u12 : ¬ v200 := fun z => c742 z u0 u3 u10
    have u13 : ¬ v244 := fun z => c758 u5 z u3 u11
    have u14 : v262 := fromNegation (fun z => c944 z)
    have u15 : ¬ v188 := fun z => c265 z u4 u14
    have u16 : v17 := fromNegation (fun z => c325 z u12 u13 u1)
    have u17 : v103 := fromNegation (fun z => c383 z u12 u13 u1)
    have u18 : v86 := fromNegation (fun z => c601 u17 a5 z u9)
    have u19 : v177 := fromNegation (fun z => c605 u17 a5 u8 z)
    have u20 : v109 := fromNegation (fun z => c614 u17 u2 z u3)
    have u21 : ¬ v187 := fun z => c89 z u15 u7
    have u22 : ¬ v1 := fun z => c121 z a0 u18
    have u23 : ¬ v131 := fun z => c151 a0 u18 z
    have u24 : ¬ v70 := fun z => c192 z u19 a2
    have u25 : ¬ v32 := fun z => c478 z u20 a1 u24
    have u26 : ¬ v142 := fun z => c700 z u5 u23 u21
    have u27 : ¬ v110 := fun z => c53 a6 z u26
    exact c428 u16 u22 u25 u27
  have c953 : v52 → (¬ v178) → (¬ v127) → False := fun a0 a1 a2 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : v219 := fromNegation (fun z => c9 z)
    have u5 : v256 := fromNegation (fun z => c112 z u3 u0)
    have u6 : ¬ v200 := fun z => c833 z
    have u7 : v262 := fromNegation (fun z => c944 z)
    have u8 : ¬ v233 := fun z => c275 z u3 u7
    have u9 : ¬ v244 := fun z => c758 u4 z u2 u8
    have u10 : ¬ v232 := fun z => c105 z u8 u5
    have u11 : v103 := fromNegation (fun z => c383 z u6 u9 u0)
    have u12 : v135 := fromNegation (fun z => c388 z u6 u9 u0)
    have u13 : v128 := fromNegation (fun z => c691 u12 u1 z a1)
    have u14 : ¬ v172 := fun z => c730 z u4 a1 u10
    have u15 : ¬ v86 := fun z => c154 a0 z u13
    exact c597 u11 u15 a2 u14
  have c954 : v29 → v53 → v229 → (¬ v127) → v198 → (¬ v24) → (¬ v88) → v52 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : ¬ v200 := fun z => c833 z
    have u8 : v178 := fromNegation (fun z => c953 a7 z a3)
    have u9 : ¬ v97 := fun z => c162 a1 z u8
    have u10 : ¬ v233 := fun z => c262 u8 z u5
    have u11 : v16 := fromNegation (fun z => c323 z u0 u4 u10)
    have u12 : ¬ v244 := fun z => c758 u6 z u4 u10
    have u13 : ¬ v61 := fun z => c952 a0 a5 a2 z u8 a4 a6 a1
    have u14 : v103 := fromNegation (fun z => c383 z u7 u12 u1)
    have u15 : v177 := fromNegation (fun z => c605 u14 a4 u9 z)
    have u16 : v109 := fromNegation (fun z => c614 u14 u2 z u4)
    have u17 : ¬ v0 := fun z => c951 u13 a4 a2 a3 z a1
    have u18 : ¬ v128 := fun z => c227 z u15 a2
    have u19 : v55 := fromNegation (fun z => c421 u11 u17 u3 z)
    exact c546 u19 u16 u13 u18
  have c955 : v52 → v252 → v198 → v127 → (¬ v0) → (¬ v96) → v229 → v10 → v97 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : v256 := fromNegation (fun z => c112 z u4 u0)
    have u7 : v27 := fromNegation (fun z => c424 a7 a8 a4 z)
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : v262 := fromNegation (fun z => c944 z)
    have u10 : ¬ v82 := fun z => c149 u7 z a6
    have u11 : ¬ v233 := fun z => c275 z u4 u9
    have u12 : ¬ v244 := fun z => c758 u5 z u3 u11
    have u13 : ¬ v232 := fun z => c105 z u11 u6
    have u14 : v17 := fromNegation (fun z => c325 z u8 u12 u0)
    have u15 : v103 := fromNegation (fun z => c383 z u8 u12 u0)
    have u16 : v57 := fromNegation (fun z => c426 u14 a4 u2 z)
    have u17 : ¬ v54 := fun z => c165 z u15 u1
    have u18 : v107 := fromNegation (fun z => c286 a4 u2 u17 z)
    have u19 : v118 := fromNegation (fun z => c674 u18 z u12 u0)
    have u20 : v230 := fromNegation (fun z => c574 u16 u19 u10 z)
    have u21 : v83 := fromNegation (fun z => c575 u16 u19 z u13)
    have u22 : ¬ v234 := fun z => c150 u7 u21 z
    have u23 : ¬ v148 := fun z => c238 z u20 a1
    have u24 : v89 := fromNegation (fun z => c603 u15 a2 z u23)
    have u25 : ¬ v227 := fun z => c764 z u9 u3 u22
    have u26 : ¬ v149 := fun z => c158 a0 u24 z
    have u27 : v175 := fromNegation (fun z => c672 u18 a5 z u25)
    exact c708 a3 u27 u26 u11
  have c956 : v23 → v69 → (¬ v192) → (¬ v221) → v229 → v198 → (¬ v96) → v52 → v0 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : v219 := fromNegation (fun z => c9 z)
    have u5 : v256 := fromNegation (fun z => c112 z u3 u0)
    have u6 : ¬ v64 := fun z => c114 a8 a0 z
    have u7 : ¬ v66 := fun z => c115 a8 a0 z
    have u8 : ¬ v249 := fun z => c272 a4 z u5
    have u9 : ¬ v250 := fun z => c273 a4 z u3
    have u10 : ¬ v200 := fun z => c743 z a2 a3 u8
    have u11 : ¬ v244 := fun z => c759 u4 z a3 u9
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : ¬ v89 := fun z => c35 a7 u6 z
    have u14 : ¬ v162 := fun z => c241 z u3 u12
    have u15 : v103 := fromNegation (fun z => c383 z u10 u11 u0)
    have u16 : ¬ v175 := fun z => c594 a1 z u7 u14
    have u17 : v148 := fromNegation (fun z => c603 u15 a5 u13 z)
    have u18 : ¬ v54 := fun z => c165 z u15 u1
    have u19 : ¬ v251 := fun z => c237 u17 a4 z
    have u20 : ¬ v211 := fun z => c755 z a2 a3 u19
    have u21 : ¬ v227 := fun z => c765 z u12 a3 u19
    have u22 : v107 := fromNegation (fun z => c346 u2 u18 z u20)
    exact c672 u22 a6 u16 u21
  have c957 : v52 → v69 → (¬ v96) → v198 → (¬ v192) → (¬ v221) → v229 → (¬ v24) → v29 → (¬ v88) → v143 → v173 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v182 := fromNegation (fun z => c82 u5 z u2)
    have u9 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u10 : ¬ v241 := fun z => c245 u5 u2 z
    have u11 : ¬ v249 := fun z => c272 a6 z u9
    have u12 : ¬ v250 := fun z => c273 a6 z u6
    have u13 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u14 : ¬ v200 := fun z => c743 z a4 a5 u11
    have u15 : ¬ v244 := fun z => c759 u7 z a5 u12
    have u16 : v262 := fromNegation (fun z => c944 z)
    have u17 : v218 := fromNegation (fun z => c103 z u7 u10)
    have u18 : ¬ v233 := fun z => c275 z u6 u16
    have u19 : v17 := fromNegation (fun z => c325 z u14 u15 u1)
    have u20 : v42 := fromNegation (fun z => c367 z u0 u4 u18)
    have u21 : v43 := fromNegation (fun z => c369 z u14 u15 u1)
    have u22 : v103 := fromNegation (fun z => c383 z u14 u15 u1)
    have u23 : v53 := fromNegation (fun z => c475 u20 u3 z a2)
    have u24 : v109 := fromNegation (fun z => c614 u22 u2 z u4)
    have u25 : ¬ v222 := fun z => c950 a1 a5 a2 a4 z a6 a3 a8 u23 a10 a11
    have u26 : v127 := fromNegation (fun z => c954 a8 u23 a6 z a3 a7 a9 a0)
    have u27 : v128 := fromNegation (fun z => c70 u26 z u13)
    have u28 : ¬ v232 := fun z => c105 z u18 u9
    have u29 : ¬ v98 := fun z => c163 u23 z u8
    have u30 : ¬ v61 := fun z => c173 z u26 u13
    have u31 : ¬ v172 := fun z => c223 u26 z u17
    have u32 : ¬ v177 := fun z => c227 u27 z a6
    have u33 : v183 := fromNegation (fun z => c381 u29 z u15 u1)
    have u34 : v252 := fromNegation (fun z => c394 a4 u25 z u1)
    have u35 : v10 := fromNegation (fun z => c432 u19 z a2 u31)
    have u36 : v30 := fromNegation (fun z => c493 u21 z a2 u31)
    have u37 : v97 := fromNegation (fun z => c605 u22 a3 z u32)
    have u38 : v0 := fromNegation (fun z => c955 a0 u34 a3 u26 z a2 a6 u35 u37)
    have u39 : ¬ v23 := fun z => c956 z a1 a4 a5 a6 a3 a2 a0 u38
    have u40 : ¬ v110 := fun z => c56 a2 z u31
    have u41 : ¬ v1 := fun z => c124 z u36 u37
    have u42 : v32 := fromNegation (fun z => c428 u19 u41 z u40)
    have u43 : v64 := fromNegation (fun z => c477 u42 u24 u39 z)
    have u44 : v129 := fromNegation (fun z => c487 u21 u39 u30 z)
    have u45 : v149 := fromNegation (fun z => c695 u44 u33 z u28)
    have u46 : ¬ v89 := fun z => c158 a0 z u45
    have u47 : ¬ v148 := fun z => c184 u43 z a6
    exact c603 u22 a3 u46 u47
  have c958 : v52 → v69 → (¬ v88) → False := fun a0 a1 a2 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v95 := fun z => c208 z u5 u2
    have u10 : ¬ v241 := fun z => c245 u5 u2 z
    have u11 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : v218 := fromNegation (fun z => c103 z u7 u10)
    have u15 : ¬ v24 := fun z => c142 z a1 u11
    have u16 : ¬ v213 := fun z => c188 a1 u11 z
    have u17 : ¬ v162 := fun z => c241 z u6 u13
    have u18 : ¬ v233 := fun z => c275 z u6 u13
    have u19 : v229 := fromNegation (fun z => c741 u2 u0 u16 z)
    have u20 : ¬ v244 := fun z => c758 u7 z u4 u18
    have u21 : v173 := fromNegation (fun z => c948 a2 z u15 a0 u19)
    have u22 : ¬ v161 := fun z => c80 z u17 u8
    have u23 : ¬ v192 := fun z => c90 u0 z u16
    have u24 : ¬ v232 := fun z => c105 z u18 u8
    have u25 : ¬ v221 := fun z => c189 a1 u21 z
    have u26 : v17 := fromNegation (fun z => c325 z u12 u20 u1)
    have u27 : v43 := fromNegation (fun z => c369 z u12 u20 u1)
    have u28 : v103 := fromNegation (fun z => c383 z u12 u20 u1)
    have u29 : v135 := fromNegation (fun z => c388 z u12 u20 u1)
    have u30 : v59 := fromNegation (fun z => c511 u27 u2 u3 z)
    have u31 : ¬ v237 := fun z => c101 u14 u25 z
    have u32 : v198 := fromNegation (fun z => c96 z u2 u31)
    have u33 : v143 := fromNegation (fun z => c602 u28 u32 a2 z)
    have u34 : v29 := fromNegation (fun z => c949 a2 u32 z a0)
    have u35 : v96 := fromNegation (fun z => c957 a0 a1 z u32 u23 u25 u19 u15 u34 a2 u33 u21)
    have u36 : v97 := fromNegation (fun z => c55 u35 z u11)
    have u37 : ¬ v10 := fun z => c138 z u35 u11
    have u38 : ¬ v53 := fun z => c160 z u35 u11
    have u39 : ¬ v172 := fun z => c210 u35 z u7
    have u40 : ¬ v177 := fun z => c214 u36 z u19
    have u41 : v0 := fromNegation (fun z => c282 z u3 u38 u9)
    have u42 : v169 := fromNegation (fun z => c340 u3 u38 u9 z)
    have u43 : v98 := fromNegation (fun z => c485 u27 u3 u38 z)
    have u44 : v128 := fromNegation (fun z => c688 u29 u32 z u40)
    have u45 : v183 := fromNegation (fun z => c735 u42 z u20 u1)
    have u46 : ¬ v86 := fun z => c154 a0 z u44
    have u47 : v127 := fromNegation (fun z => c597 u28 u46 z u39)
    have u48 : v92 := fromNegation (fun z => c624 u43 u45 z u22)
    have u49 : v66 := fromNegation (fun z => c36 u30 z u48)
    have u50 : ¬ v23 := fun z => c115 u41 z u49
    have u51 : ¬ v1 := fun z => c123 z u34 u48
    have u52 : ¬ v61 := fun z => c173 z u47 u11
    have u53 : v129 := fromNegation (fun z => c487 u27 u50 u52 z)
    have u54 : v149 := fromNegation (fun z => c695 u53 u45 z u24)
    have u55 : ¬ v3 := fun z => c13 u51 z u37
    have u56 : ¬ v89 := fun z => c158 a0 z u54
    have u57 : v40 := fromNegation (fun z => c430 u26 u55 z u39)
    have u58 : v64 := fromNegation (fun z => c481 u57 u11 u50 z)
    have u59 : v148 := fromNegation (fun z => c603 u28 u32 u56 z)
    exact c184 u58 u59 u19
  have c959 : (¬ v61) → v198 → v52 → v229 → (¬ v53) → v29 → v24 → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u0)
    have u8 : ¬ v95 := fun z => c208 z u4 u1
    have u9 : v0 := fromNegation (fun z => c282 z u2 a4 u8)
    have u10 : v169 := fromNegation (fun z => c340 u2 a4 u8 z)
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : ¬ v54 := fun z => c37 a4 z u8
    have u14 : ¬ v73 := fun z => c117 u9 a6 z
    have u15 : ¬ v162 := fun z => c241 z u5 u12
    have u16 : ¬ v188 := fun z => c265 z u5 u12
    have u17 : ¬ v233 := fun z => c275 z u5 u12
    have u18 : v103 := fromNegation (fun z => c343 u2 u13 z u11)
    have u19 : v109 := fromNegation (fun z => c614 u18 u1 z u3)
    have u20 : ¬ v244 := fun z => c758 u6 z u3 u17
    have u21 : ¬ v161 := fun z => c80 z u15 u7
    have u22 : ¬ v187 := fun z => c89 z u16 u7
    have u23 : ¬ v232 := fun z => c105 z u17 u7
    have u24 : v17 := fromNegation (fun z => c325 z u11 u20 u0)
    have u25 : v43 := fromNegation (fun z => c369 z u11 u20 u0)
    have u26 : v98 := fromNegation (fun z => c485 u25 u2 a4 z)
    have u27 : v59 := fromNegation (fun z => c511 u25 u1 u2 z)
    have u28 : v183 := fromNegation (fun z => c735 u10 z u20 u0)
    have u29 : ¬ v100 := fun z => c39 u27 u14 z
    have u30 : v92 := fromNegation (fun z => c624 u26 u28 z u21)
    have u31 : ¬ v110 := fun z => c632 z u6 u29 u22
    have u32 : v66 := fromNegation (fun z => c36 u27 z u30)
    have u33 : ¬ v23 := fun z => c115 u9 z u32
    have u34 : ¬ v1 := fun z => c123 z a5 u30
    have u35 : v32 := fromNegation (fun z => c428 u24 u34 z u31)
    have u36 : v64 := fromNegation (fun z => c477 u35 u19 u33 z)
    have u37 : v129 := fromNegation (fun z => c487 u25 u33 a0 z)
    have u38 : v149 := fromNegation (fun z => c695 u37 u28 z u23)
    have u39 : ¬ v89 := fun z => c158 a2 z u38
    have u40 : ¬ v148 := fun z => c184 u36 z a3
    exact c603 u18 a1 u39 u40
  have c960 : v127 → v198 → v52 → v173 → v29 → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v241 := fun z => c245 u4 u2 z
    have u9 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u10 : ¬ v200 := fun z => c833 z
    have u11 : ¬ v244 := fun z => c835 z a0 a3
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : v128 := fromNegation (fun z => c70 a0 z u9)
    have u14 : v218 := fromNegation (fun z => c103 z u6 u8)
    have u15 : ¬ v61 := fun z => c173 z a0 u9
    have u16 : ¬ v213 := fun z => c222 a0 u9 z
    have u17 : ¬ v172 := fun z => c223 a0 z u14
    have u18 : ¬ v233 := fun z => c275 z u5 u12
    have u19 : v17 := fromNegation (fun z => c325 z u10 u11 u1)
    have u20 : v43 := fromNegation (fun z => c369 z u10 u11 u1)
    have u21 : v103 := fromNegation (fun z => c383 z u10 u11 u1)
    have u22 : v24 := fromNegation (fun z => c490 u20 z a5 u17)
    have u23 : v229 := fromNegation (fun z => c741 u2 u0 u16 z)
    have u24 : v53 := fromNegation (fun z => c959 u15 a1 a2 u23 z a4 u22)
    have u25 : ¬ v192 := fun z => c90 u0 z u16
    have u26 : ¬ v232 := fun z => c105 z u18 u7
    have u27 : ¬ v96 := fun z => c160 u24 z u9
    have u28 : ¬ v177 := fun z => c227 u13 z u23
    have u29 : v10 := fromNegation (fun z => c432 u19 z u27 u17)
    have u30 : v97 := fromNegation (fun z => c605 u21 a1 z u28)
    have u31 : v70 := fromNegation (fun z => c38 u24 z u30)
    have u32 : ¬ v0 := fun z => c116 z u22 u31
    have u33 : ¬ v178 := fun z => c144 u22 u31 z
    have u34 : ¬ v222 := fun z => c732 a3 z u33 u26
    have u35 : ¬ v252 := fun z => c955 a2 z a1 a0 u32 u27 u23 u29 u30
    exact c394 u25 u34 u35 u1
  have c961 : (¬ v0) → v198 → (¬ v88) → v143 → v29 → v178 → (¬ v69) → False := fun a0 a1 a2 a3 a4 a5 a6 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v95 := fun z => c208 z u5 u2
    have u10 : ¬ v241 := fun z => c245 u5 u2 z
    have u11 : ¬ v232 := fun z => c261 a5 z u8
    have u12 : ¬ v233 := fun z => c262 a5 z u6
    have u13 : v53 := fromNegation (fun z => c282 a0 u3 z u9)
    have u14 : v16 := fromNegation (fun z => c323 z u0 u4 u12)
    have u15 : v55 := fromNegation (fun z => c421 u14 a0 u3 z)
    have u16 : v24 := fromNegation (fun z => c422 u14 a0 z a6)
    have u17 : ¬ v200 := fun z => c742 z u0 u4 u11
    have u18 : ¬ v244 := fun z => c758 u7 z u4 u12
    have u19 : v262 := fromNegation (fun z => c944 z)
    have u20 : v218 := fromNegation (fun z => c103 z u7 u10)
    have u21 : ¬ v245 := fun z => c108 u18 z u1
    have u22 : ¬ v97 := fun z => c162 u13 z a5
    have u23 : ¬ v110 := fun z => c168 u15 z u20
    have u24 : ¬ v188 := fun z => c265 z u6 u19
    have u25 : ¬ v225 := fun z => c269 z u6 u19
    have u26 : v17 := fromNegation (fun z => c325 z u17 u18 u1)
    have u27 : v75 := fromNegation (fun z => c374 z u17 u18 u1)
    have u28 : v103 := fromNegation (fun z => c383 z u17 u18 u1)
    have u29 : v57 := fromNegation (fun z => c426 u26 a0 u3 z)
    have u30 : v79 := fromNegation (fun z => c566 u27 u2 z u4)
    have u31 : v177 := fromNegation (fun z => c605 u28 a1 u22 z)
    have u32 : v109 := fromNegation (fun z => c614 u28 u2 z u4)
    have u33 : v56 := fromNegation (fun z => c44 u15 z u30)
    have u34 : ¬ v187 := fun z => c89 z u24 u8
    have u35 : ¬ v224 := fun z => c104 z u25 u8
    have u36 : ¬ v54 := fun z => c165 z u28 u2
    have u37 : ¬ v213 := fun z => c167 u15 u32 z
    have u38 : v107 := fromNegation (fun z => c286 a0 u3 u36 z)
    have u39 : v108 := fromNegation (fun z => c287 a0 u3 u36 z)
    have u40 : v118 := fromNegation (fun z => c674 u38 z u18 u1)
    have u41 : v229 := fromNegation (fun z => c741 u2 u0 u37 z)
    have u42 : v184 := fromNegation (fun z => c86 a5 z u41)
    have u43 : ¬ v192 := fun z => c90 u0 z u37
    have u44 : ¬ v215 := fun z => c100 u4 z u35
    have u45 : ¬ v72 := fun z => c145 u16 z u42
    have u46 : ¬ v128 := fun z => c227 z u31 u41
    have u47 : v235 := fromNegation (fun z => c393 u0 u44 z u1)
    have u48 : v61 := fromNegation (fun z => c546 u15 u32 z u46)
    have u49 : v185 := fromNegation (fun z => c572 u29 u40 u45 z)
    have u50 : ¬ v115 := fun z => c171 u33 z u47
    have u51 : ¬ v130 := fun z => c176 u48 z u42
    have u52 : v86 := fromNegation (fun z => c601 u28 a1 z u51)
    have u53 : ¬ v101 := fun z => c57 u22 z u50
    have u54 : ¬ v131 := fun z => c151 a4 u52 z
    have u55 : v189 := fromNegation (fun z => c673 u38 u53 z u1)
    have u56 : ¬ v142 := fun z => c700 z u7 u54 u34
    have u57 : ¬ v222 := fun z => c702 a3 z u54 u34
    have u58 : v186 := fromNegation (fun z => c88 u49 z u55)
    have u59 : ¬ v255 := fun z => c264 u58 z u19
    have u60 : v252 := fromNegation (fun z => c394 u43 u57 z u1)
    have u61 : v9 := fromNegation (fun z => c431 u26 z a2 u56)
    have u62 : ¬ v230 := fun z => c260 u31 z u60
    have u63 : v253 := fromNegation (fun z => c392 u0 u37 u62 z)
    have u64 : v82 := fromNegation (fun z => c574 u29 u40 z u62)
    have u65 : ¬ v27 := fun z => c149 z u64 u41
    have u66 : ¬ v261 := fun z => c263 u49 u63 z
    have u67 : ¬ v89 := fun z => c423 u61 z a0 u65
    have u68 : v148 := fromNegation (fun z => c603 u28 a1 u67 z)
    have u69 : ¬ v231 := fun z => c712 u68 z u54 u24
    have u70 : ¬ v220 := fun z => c761 z u37 u69 u59
    have u71 : ¬ v248 := fun z => c109 u21 z u66
    exact c679 u39 u23 u70 u71
  have c962 : v143 → (¬ v88) → (¬ v23) → v177 → v29 → v198 → v61 → v0 → v229 → v178 → v53 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v184 := fromNegation (fun z => c86 a9 z a8)
    have u8 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u9 : ¬ v130 := fun z => c176 a6 z u7
    have u10 : ¬ v251 := fun z => c259 a3 a8 z
    have u11 : ¬ v232 := fun z => c261 a9 z u8
    have u12 : ¬ v233 := fun z => c262 a9 z u5
    have u13 : ¬ v200 := fun z => c742 z u0 u4 u11
    have u14 : ¬ v244 := fun z => c758 u6 z u4 u12
    have u15 : v262 := fromNegation (fun z => c944 z)
    have u16 : v24 := fromNegation (fun z => c952 a4 z a8 a6 a9 a5 a1 a10)
    have u17 : ¬ v73 := fun z => c117 a7 u16 z
    have u18 : ¬ v188 := fun z => c265 z u5 u15
    have u19 : v43 := fromNegation (fun z => c369 z u13 u14 u1)
    have u20 : v103 := fromNegation (fun z => c383 z u13 u14 u1)
    have u21 : v59 := fromNegation (fun z => c511 u19 u2 u3 z)
    have u22 : v86 := fromNegation (fun z => c601 u20 a5 z u9)
    have u23 : v109 := fromNegation (fun z => c614 u20 u2 z u4)
    have u24 : ¬ v100 := fun z => c39 u21 u17 z
    have u25 : ¬ v187 := fun z => c89 z u18 u8
    have u26 : ¬ v131 := fun z => c151 a4 u22 z
    have u27 : ¬ v54 := fun z => c165 z u20 u2
    have u28 : ¬ v110 := fun z => c632 z u6 u24 u25
    have u29 : ¬ v142 := fun z => c700 z u6 u26 u25
    have u30 : v55 := fromNegation (fun z => c486 u19 u3 z u28)
    have u31 : v63 := fromNegation (fun z => c488 u19 a2 z u29)
    have u32 : ¬ v146 := fun z => c591 u31 z u17 u18
    have u33 : ¬ v213 := fun z => c167 u30 u23 z
    have u34 : ¬ v221 := fun z => c181 u31 a0 z
    have u35 : ¬ v227 := fun z => c765 z u15 u34 u10
    have u36 : ¬ v192 := fun z => c90 u0 z u33
    have u37 : ¬ v107 := fun z => c671 z a1 u32 u35
    have u38 : ¬ v211 := fun z => c755 z u36 u34 u10
    exact c346 u3 u27 u37 u38
  have c963 : v29 → v198 → (¬ v96) → v61 → v143 → (¬ v88) → v0 → v177 → v178 → v53 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v23 := fun z => c113 a6 z a3
    have u9 : ¬ v232 := fun z => c261 a8 z u7
    have u10 : ¬ v233 := fun z => c262 a8 z u5
    have u11 : ¬ v200 := fun z => c742 z u0 u4 u9
    have u12 : ¬ v244 := fun z => c758 u6 z u4 u10
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : ¬ v229 := fun z => c962 a4 a5 u8 a7 a0 a1 a3 a6 z a8 a9
    have u15 : ¬ v188 := fun z => c265 z u5 u13
    have u16 : ¬ v250 := fun z => c276 z u5 u13
    have u17 : v43 := fromNegation (fun z => c369 z u11 u12 u1)
    have u18 : v103 := fromNegation (fun z => c383 z u11 u12 u1)
    have u19 : v135 := fromNegation (fun z => c388 z u11 u12 u1)
    have u20 : v109 := fromNegation (fun z => c614 u18 u2 z u4)
    have u21 : v141 := fromNegation (fun z => c692 u19 u2 z u4)
    have u22 : v213 := fromNegation (fun z => c741 u2 u0 z u14)
    have u23 : ¬ v187 := fun z => c89 z u15 u7
    have u24 : ¬ v249 := fun z => c110 z u16 u7
    have u25 : ¬ v55 := fun z => c167 z u20 u22
    have u26 : ¬ v63 := fun z => c180 z u21 u22
    have u27 : v110 := fromNegation (fun z => c486 u17 u3 u25 z)
    have u28 : v142 := fromNegation (fun z => c488 u17 u8 u26 z)
    have u29 : v131 := fromNegation (fun z => c700 u28 u6 z u23)
    have u30 : v172 := fromNegation (fun z => c56 a2 u27 z)
    have u31 : ¬ v86 := fun z => c151 a0 z u29
    have u32 : v130 := fromNegation (fun z => c601 u18 a1 u31 z)
    have u33 : v184 := fromNegation (fun z => c731 u30 u6 z u24)
    exact c176 a3 u32 u33
  have c964 : v29 → (¬ v96) → v0 → (¬ v127) → v198 → v143 → (¬ v88) → v178 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v232 := fun z => c261 a7 z u7
    have u9 : ¬ v233 := fun z => c262 a7 z u5
    have u10 : v42 := fromNegation (fun z => c367 z u0 u4 u9)
    have u11 : v53 := fromNegation (fun z => c475 u10 u3 z a1)
    have u12 : ¬ v200 := fun z => c742 z u0 u4 u8
    have u13 : ¬ v244 := fun z => c758 u6 z u4 u9
    have u14 : v262 := fromNegation (fun z => c944 z)
    have u15 : ¬ v97 := fun z => c162 u11 z a7
    have u16 : ¬ v162 := fun z => c241 z u5 u14
    have u17 : v43 := fromNegation (fun z => c369 z u12 u13 u1)
    have u18 : v103 := fromNegation (fun z => c383 z u12 u13 u1)
    have u19 : v59 := fromNegation (fun z => c511 u17 u2 u3 z)
    have u20 : v177 := fromNegation (fun z => c605 u18 a4 u15 z)
    have u21 : v109 := fromNegation (fun z => c614 u18 u2 z u4)
    have u22 : ¬ v61 := fun z => c963 a0 a4 a1 z a5 a6 a2 u20 a7 u11
    have u23 : ¬ v161 := fun z => c80 z u16 u7
    have u24 : v23 := fromNegation (fun z => c476 u10 z u22 a3)
    have u25 : ¬ v229 := fun z => c951 u22 a4 z a3 a2 u11
    have u26 : ¬ v66 := fun z => c115 a2 u24 z
    have u27 : v213 := fromNegation (fun z => c741 u2 u0 z u25)
    have u28 : ¬ v92 := fun z => c36 u19 u26 z
    have u29 : ¬ v55 := fun z => c167 z u21 u27
    have u30 : v110 := fromNegation (fun z => c486 u17 u3 u29 z)
    exact c631 u30 u6 u28 u23
  have c965 : v52 → v198 → (¬ v88) → (¬ v69) → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v165 := fromNegation (fun z => c7 z)
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v171 := fromNegation (fun z => c725 u4 u2 z u3)
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : v262 := fromNegation (fun z => c944 z)
    have u10 : v29 := fromNegation (fun z => c949 a2 a1 z a0)
    have u11 : ¬ v233 := fun z => c275 z u5 u9
    have u12 : ¬ v244 := fun z => c758 u6 z u3 u11
    have u13 : v75 := fromNegation (fun z => c374 z u8 u12 u1)
    have u14 : v103 := fromNegation (fun z => c383 z u8 u12 u1)
    have u15 : v135 := fromNegation (fun z => c388 z u8 u12 u1)
    have u16 : v173 := fromNegation (fun z => c559 u13 a1 a3 z)
    have u17 : v143 := fromNegation (fun z => c602 u14 a1 a2 z)
    have u18 : ¬ v127 := fun z => c960 z a1 a0 u16 u10 a3
    have u19 : v178 := fromNegation (fun z => c953 a0 z u18)
    have u20 : v0 := fromNegation (fun z => c961 z a1 a2 u17 u10 u19 a3)
    have u21 : v96 := fromNegation (fun z => c964 u10 z u20 u18 a1 u17 a2 u19)
    have u22 : v97 := fromNegation (fun z => c55 u21 z u7)
    have u23 : ¬ v213 := fun z => c209 u21 u7 z
    have u24 : ¬ v172 := fun z => c210 u21 z u6
    have u25 : v86 := fromNegation (fun z => c597 u14 z u18 u24)
    have u26 : v229 := fromNegation (fun z => c741 u2 u0 u23 z)
    have u27 : ¬ v128 := fun z => c154 a0 u25 z
    have u28 : ¬ v177 := fun z => c214 u22 z u26
    exact c688 u15 a1 u27 u28
  have c966 : (¬ v88) → (¬ v176) → v0 → (¬ v26) → v61 → (¬ v198) → v221 → v237 → v52 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 a8 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v23 := fun z => c113 a2 z a4
    have u10 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : ¬ v252 := fun z => c946 a0 z u9 a7 a6
    have u14 : ¬ v127 := fun z => c173 a4 z u10
    have u15 : ¬ v188 := fun z => c265 z u6 u12
    have u16 : ¬ v225 := fun z => c269 z u6 u12
    have u17 : ¬ v233 := fun z => c275 z u6 u12
    have u18 : v238 := fromNegation (fun z => c397 a5 z u13 u1)
    have u19 : ¬ v209 := fun z => c746 z u0 u4 u17
    have u20 : ¬ v244 := fun z => c758 u7 z u4 u17
    have u21 : v178 := fromNegation (fun z => c953 a8 z u14)
    have u22 : ¬ v187 := fun z => c89 z u15 u8
    have u23 : ¬ v224 := fun z => c104 z u16 u8
    have u24 : ¬ v232 := fun z => c105 z u17 u8
    have u25 : ¬ v128 := fun z => c175 a4 z u21
    have u26 : v43 := fromNegation (fun z => c369 z u11 u20 u1)
    have u27 : v103 := fromNegation (fun z => c383 z u11 u20 u1)
    have u28 : ¬ v204 := fun z => c744 z u0 u4 u24
    have u29 : ¬ v217 := fun z => c757 z u18 u4 u24
    have u30 : ¬ v215 := fun z => c100 u4 z u23
    have u31 : ¬ v4 := fun z => c131 z u26 u2
    have u32 : ¬ v54 := fun z => c165 z u27 u2
    have u33 : v46 := fromNegation (fun z => c307 u31 z u19 u1)
    have u34 : v104 := fromNegation (fun z => c345 u3 u32 z u28)
    have u35 : v235 := fromNegation (fun z => c393 u0 u30 z u1)
    have u36 : v142 := fromNegation (fun z => c607 u34 a0 z u29)
    have u37 : v179 := fromNegation (fun z => c699 u36 u7 u25 z)
    have u38 : v44 := fromNegation (fun z => c31 z u33 u28)
    have u39 : ¬ v70 := fun z => c194 z u37 u35
    have u40 : v24 := fromNegation (fun z => c491 u26 z u39 a1)
    have u41 : v80 := fromNegation (fun z => c505 u38 a3 z u29)
    have u42 : v73 := fromNegation (fun z => c579 u41 u7 z u22)
    exact c117 a2 u40 u42
  have c967 : (¬ v61) → v237 → v0 → (¬ v26) → (¬ v127) → False := fun a0 a1 a2 a3 a4 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : v256 := fromNegation (fun z => c112 z u4 u1)
    have u7 : ¬ v200 := fun z => c833 z
    have u8 : v262 := fromNegation (fun z => c944 z)
    have u9 : ¬ v162 := fun z => c241 z u4 u8
    have u10 : ¬ v233 := fun z => c275 z u4 u8
    have u11 : v42 := fromNegation (fun z => c367 z u0 u3 u10)
    have u12 : v23 := fromNegation (fun z => c476 u11 z a0 a4)
    have u13 : ¬ v209 := fun z => c746 z u0 u3 u10
    have u14 : ¬ v244 := fun z => c758 u5 z u3 u10
    have u15 : ¬ v161 := fun z => c80 z u9 u6
    have u16 : ¬ v232 := fun z => c105 z u10 u6
    have u17 : ¬ v66 := fun z => c115 a2 u12 z
    have u18 : v43 := fromNegation (fun z => c369 z u7 u14 u1)
    have u19 : v75 := fromNegation (fun z => c374 z u7 u14 u1)
    have u20 : v172 := fromNegation (fun z => c550 u19 a0 a4 z)
    have u21 : ¬ v80 := fun z => c578 z u5 u17 u15
    have u22 : ¬ v204 := fun z => c744 z u0 u3 u16
    have u23 : ¬ v4 := fun z => c131 z u18 u2
    have u24 : ¬ v217 := fun z => c254 u20 z a1
    have u25 : v46 := fromNegation (fun z => c307 u23 z u13 u1)
    have u26 : ¬ v44 := fun z => c505 z a3 u21 u24
    exact c31 u26 u25 u22
  have c968 : v127 → (¬ v198) → (¬ v96) → v221 → False := fun a0 a1 a2 a3 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v173 := fun z => c224 a0 z a3
    have u10 : ¬ v241 := fun z => c245 u5 u2 z
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : v218 := fromNegation (fun z => c103 z u7 u10)
    have u14 : ¬ v172 := fun z => c223 a0 z u13
    have u15 : ¬ v233 := fun z => c275 z u6 u12
    have u16 : ¬ v209 := fun z => c746 z u0 u4 u15
    have u17 : ¬ v244 := fun z => c758 u7 z u4 u15
    have u18 : ¬ v232 := fun z => c105 z u15 u8
    have u19 : v75 := fromNegation (fun z => c374 z u11 u17 u1)
    have u20 : v103 := fromNegation (fun z => c383 z u11 u17 u1)
    have u21 : ¬ v204 := fun z => c744 z u0 u4 u18
    have u22 : ¬ v25 := fun z => c146 z u19 u2
    have u23 : ¬ v54 := fun z => c165 z u20 u2
    have u24 : v104 := fromNegation (fun z => c345 u3 u23 z u21)
    have u25 : v78 := fromNegation (fun z => c354 u22 z u16 u1)
    have u26 : v217 := fromNegation (fun z => c608 u24 a2 u14 z)
    have u27 : ¬ v238 := fun z => c757 u26 z u4 u18
    have u28 : v106 := fromNegation (fun z => c42 u23 u25 z)
    have u29 : v252 := fromNegation (fun z => c397 a1 u27 z u1)
    have u30 : v222 := fromNegation (fun z => c637 u28 a2 u9 z)
    exact c760 u30 u29 u4 u15
  have c969 : (¬ v88) → (¬ v176) → v0 → (¬ v127) → v237 → (¬ v198) → v221 → v52 → False := fun a0 a1 a2 a3 a4 a5 a6 a7 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v214 := fun z => c6 z
    have u3 : v258 := fromNegation (fun z => c8 z)
    have u4 : v219 := fromNegation (fun z => c9 z)
    have u5 : ¬ v200 := fun z => c833 z
    have u6 : v178 := fromNegation (fun z => c953 a7 z a3)
    have u7 : ¬ v233 := fun z => c262 u6 z u3
    have u8 : ¬ v244 := fun z => c758 u4 z u2 u7
    have u9 : v75 := fromNegation (fun z => c374 z u5 u8 u0)
    have u10 : v79 := fromNegation (fun z => c566 u9 u1 z u2)
    have u11 : ¬ v26 := fun z => c119 a2 z u10
    have u12 : ¬ v61 := fun z => c966 a0 a1 a2 u11 z a5 a6 a4 a7
    exact c967 u12 a4 a2 u11 a3
  have c970 : v52 → False := fun a0 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v219 := fromNegation (fun z => c9 z)
    have u9 : v256 := fromNegation (fun z => c112 z u7 u2)
    have u10 : ¬ v241 := fun z => c245 u6 u3 z
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : v218 := fromNegation (fun z => c103 z u8 u10)
    have u14 : ¬ v188 := fun z => c265 z u7 u12
    have u15 : ¬ v225 := fun z => c269 z u7 u12
    have u16 : ¬ v233 := fun z => c275 z u7 u12
    have u17 : v16 := fromNegation (fun z => c323 z u0 u5 u16)
    have u18 : ¬ v244 := fun z => c758 u8 z u5 u16
    have u19 : ¬ v187 := fun z => c89 z u14 u9
    have u20 : ¬ v224 := fun z => c104 z u15 u9
    have u21 : ¬ v232 := fun z => c105 z u16 u9
    have u22 : v17 := fromNegation (fun z => c325 z u11 u18 u2)
    have u23 : v103 := fromNegation (fun z => c383 z u11 u18 u2)
    have u24 : v135 := fromNegation (fun z => c388 z u11 u18 u2)
    have u25 : v141 := fromNegation (fun z => c692 u24 u3 z u5)
    have u26 : ¬ v204 := fun z => c744 z u0 u5 u21
    have u27 : ¬ v215 := fun z => c100 u5 z u20
    have u28 : ¬ v88 := fun z => c156 a0 z u25
    have u29 : ¬ v54 := fun z => c165 z u23 u3
    have u30 : v104 := fromNegation (fun z => c345 u4 u29 z u26)
    have u31 : v235 := fromNegation (fun z => c393 u0 u27 z u2)
    have u32 : ¬ v69 := fun z => c958 a0 z u28
    have u33 : ¬ v198 := fun z => c965 a0 z u28 u32
    have u34 : v237 := fromNegation (fun z => c96 u33 u3 z)
    have u35 : v221 := fromNegation (fun z => c101 u13 z u34)
    have u36 : ¬ v147 := fun z => c236 z u1 u34
    have u37 : ¬ v176 := fun z => c258 z u1 u34
    have u38 : ¬ v96 := fun z => c947 a0 z u35 u33 u34 u28 u36
    have u39 : ¬ v127 := fun z => c968 z u33 u38 u35
    have u40 : ¬ v0 := fun z => c969 u28 u37 z u39 u34 u33 u35 a0
    have u41 : ¬ v1 := fun z => c11 u40 z u4
    have u42 : v107 := fromNegation (fun z => c286 u40 u4 u29 z)
    have u43 : v55 := fromNegation (fun z => c421 u17 u40 u4 z)
    have u44 : v24 := fromNegation (fun z => c422 u17 u40 z u32)
    have u45 : v57 := fromNegation (fun z => c426 u22 u40 u4 z)
    have u46 : v118 := fromNegation (fun z => c674 u42 z u18 u2)
    have u47 : v178 := fromNegation (fun z => c953 a0 z u39)
    have u48 : ¬ v70 := fun z => c144 u44 z u47
    have u49 : ¬ v110 := fun z => c168 u43 z u13
    have u50 : ¬ v116 := fun z => c172 u45 z u34
    have u51 : v32 := fromNegation (fun z => c428 u22 u41 z u49)
    have u52 : v29 := fromNegation (fun z => c24 z u51 u28)
    have u53 : v238 := fromNegation (fun z => c64 u50 u46 z)
    have u54 : v121 := fromNegation (fun z => c65 u50 u46 z)
    have u55 : ¬ v252 := fun z => c270 u1 u53 z
    have u56 : v18 := fromNegation (fun z => c326 z u26 u55 u2)
    have u57 : v58 := fromNegation (fun z => c433 u56 u40 u4 z)
    have u58 : v179 := fromNegation (fun z => c577 u57 u54 u48 z)
    have u59 : ¬ v217 := fun z => c757 z u53 u5 u21
    have u60 : ¬ v128 := fun z => c228 z u58 u31
    have u61 : v86 := fromNegation (fun z => c598 u23 z u60 u37)
    have u62 : v142 := fromNegation (fun z => c607 u30 u28 z u59)
    have u63 : v131 := fromNegation (fun z => c700 u62 u8 z u19)
    exact c151 u52 u61 u63
  have c971 : v70 → (¬ v97) → v178 → False := fun a0 a1 a2 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v234 := fun z => c193 a0 a2 z
    have u9 : ¬ v232 := fun z => c261 a2 z u7
    have u10 : ¬ v233 := fun z => c262 a2 z u5
    have u11 : ¬ v200 := fun z => c742 z u0 u4 u9
    have u12 : ¬ v211 := fun z => c754 z u0 u4 u8
    have u13 : ¬ v244 := fun z => c758 u6 z u4 u10
    have u14 : v262 := fromNegation (fun z => c944 z)
    have u15 : ¬ v52 := fun z => c970 z
    have u16 : ¬ v29 := fun z => c21 u3 z u15
    have u17 : ¬ v23 := fun z => c22 u3 z u16
    have u18 : ¬ v225 := fun z => c269 z u5 u14
    have u19 : v43 := fromNegation (fun z => c369 z u11 u13 u1)
    have u20 : v135 := fromNegation (fun z => c388 z u11 u13 u1)
    have u21 : v90 := fromNegation (fun z => c484 u19 u3 u15 z)
    have u22 : ¬ v224 := fun z => c104 z u18 u7
    have u23 : ¬ v62 := fun z => c179 z u20 u2
    have u24 : v139 := fromNegation (fun z => c350 u17 u23 z u12)
    have u25 : v154 := fromNegation (fun z => c717 u24 z u13 u1)
    have u26 : ¬ v215 := fun z => c100 u4 z u22
    have u27 : v235 := fromNegation (fun z => c393 u0 u26 z u1)
    have u28 : v179 := fromNegation (fun z => c618 u21 u25 a1 z)
    exact c194 a0 u28 u27
  have c972 : (¬ v73) → (¬ v198) → v221 → False := fun a0 a1 a2 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v258 := fromNegation (fun z => c8 z)
    have u6 : v219 := fromNegation (fun z => c9 z)
    have u7 : v256 := fromNegation (fun z => c112 z u5 u1)
    have u8 : ¬ v200 := fun z => c833 z
    have u9 : v262 := fromNegation (fun z => c944 z)
    have u10 : ¬ v52 := fun z => c970 z
    have u11 : ¬ v29 := fun z => c21 u3 z u10
    have u12 : ¬ v188 := fun z => c265 z u5 u9
    have u13 : ¬ v233 := fun z => c275 z u5 u9
    have u14 : ¬ v209 := fun z => c746 z u0 u4 u13
    have u15 : ¬ v244 := fun z => c758 u6 z u4 u13
    have u16 : ¬ v187 := fun z => c89 z u12 u7
    have u17 : ¬ v232 := fun z => c105 z u13 u7
    have u18 : v43 := fromNegation (fun z => c369 z u8 u15 u1)
    have u19 : v75 := fromNegation (fun z => c374 z u8 u15 u1)
    have u20 : v103 := fromNegation (fun z => c383 z u8 u15 u1)
    have u21 : v135 := fromNegation (fun z => c388 z u8 u15 u1)
    have u22 : v90 := fromNegation (fun z => c484 u18 u3 u10 z)
    have u23 : v59 := fromNegation (fun z => c511 u18 u2 u3 z)
    have u24 : v79 := fromNegation (fun z => c566 u19 u2 z u4)
    have u25 : ¬ v80 := fun z => c579 z u6 a0 u16
    have u26 : v109 := fromNegation (fun z => c614 u20 u2 z u4)
    have u27 : ¬ v204 := fun z => c744 z u0 u4 u17
    have u28 : ¬ v100 := fun z => c39 u23 a0 z
    have u29 : ¬ v4 := fun z => c131 z u18 u2
    have u30 : ¬ v87 := fun z => c202 z u21 u2
    have u31 : v0 := fromNegation (fun z => c277 z u3 u10 u30)
    have u32 : v46 := fromNegation (fun z => c307 u29 z u14 u1)
    have u33 : ¬ v154 := fun z => c619 u22 z u28 u16
    have u34 : ¬ v110 := fun z => c632 z u6 u28 u16
    have u35 : ¬ v139 := fun z => c717 z u33 u15 u1
    have u36 : v44 := fromNegation (fun z => c31 z u32 u27)
    have u37 : ¬ v26 := fun z => c119 u31 z u24
    have u38 : v1 := fromNegation (fun z => c296 z u11 u30 u35)
    have u39 : v55 := fromNegation (fun z => c486 u18 u3 z u34)
    have u40 : v217 := fromNegation (fun z => c505 u36 u37 u25 z)
    have u41 : ¬ v238 := fun z => c757 u40 z u4 u17
    have u42 : ¬ v32 := fun z => c127 u38 z u26
    have u43 : ¬ v111 := fun z => c169 u39 z a2
    have u44 : v252 := fromNegation (fun z => c397 a1 u41 z u1)
    have u45 : v222 := fromNegation (fun z => c521 u32 u42 u43 z)
    exact c760 u45 u44 u4 u13
  have c973 : v237 → (¬ v53) → False := fun a0 a1 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v182 := fromNegation (fun z => c82 u5 z u2)
    have u9 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u10 : ¬ v126 := fun z => c221 z u5 u2
    have u11 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : ¬ v52 := fun z => c970 z
    have u15 : ¬ v233 := fun z => c275 z u6 u13
    have u16 : v86 := fromNegation (fun z => c330 u3 u14 z u10)
    have u17 : v42 := fromNegation (fun z => c367 z u0 u4 u15)
    have u18 : v96 := fromNegation (fun z => c475 u17 u3 a1 z)
    have u19 : ¬ v244 := fun z => c758 u7 z u4 u15
    have u20 : ¬ v232 := fun z => c105 z u15 u9
    have u21 : ¬ v127 := fun z => c200 u16 z u11
    have u22 : ¬ v129 := fun z => c201 u16 z u8
    have u23 : ¬ v172 := fun z => c210 u18 z u7
    have u24 : v43 := fromNegation (fun z => c369 z u12 u19 u1)
    have u25 : v135 := fromNegation (fun z => c388 z u12 u19 u1)
    have u26 : v98 := fromNegation (fun z => c485 u24 u3 a1 z)
    have u27 : ¬ v87 := fun z => c202 z u25 u2
    have u28 : ¬ v181 := fun z => c215 u26 z a0
    have u29 : v136 := fromNegation (fun z => c332 u3 u14 u27 z)
    have u30 : v138 := fromNegation (fun z => c333 u3 u14 u27 z)
    have u31 : v217 := fromNegation (fun z => c689 u29 u21 u23 z)
    have u32 : v238 := fromNegation (fun z => c704 u30 u22 u28 z)
    exact c757 u31 u32 u4 u20
  have c974 : v70 → v53 → v178 → False := fun a0 a1 a2 => by
    have u0 : ¬ v97 := fun z => c162 a1 z a2
    exact c971 a0 u0 a2
  have c975 : (¬ v198) → False := fun a0 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : v228 := fromNegation (fun z => c2 z)
    have u2 : ¬ v259 := fun z => c3 z
    have u3 : v199 := fromNegation (fun z => c4 z)
    have u4 : ¬ v22 := fun z => c5 z
    have u5 : ¬ v214 := fun z => c6 z
    have u6 : v165 := fromNegation (fun z => c7 z)
    have u7 : v258 := fromNegation (fun z => c8 z)
    have u8 : v219 := fromNegation (fun z => c9 z)
    have u9 : v182 := fromNegation (fun z => c82 u6 z u3)
    have u10 : v237 := fromNegation (fun z => c96 a0 u3 z)
    have u11 : v256 := fromNegation (fun z => c112 z u7 u2)
    have u12 : ¬ v126 := fun z => c221 z u6 u3
    have u13 : ¬ v241 := fun z => c245 u6 u3 z
    have u14 : ¬ v176 := fun z => c258 z u1 u10
    have u15 : v171 := fromNegation (fun z => c725 u6 u3 z u5)
    have u16 : ¬ v200 := fun z => c833 z
    have u17 : v262 := fromNegation (fun z => c944 z)
    have u18 : ¬ v52 := fun z => c970 z
    have u19 : v53 := fromNegation (fun z => c973 u10 z)
    have u20 : ¬ v29 := fun z => c21 u4 z u18
    have u21 : ¬ v23 := fun z => c22 u4 z u20
    have u22 : v218 := fromNegation (fun z => c103 z u8 u13)
    have u23 : ¬ v96 := fun z => c160 u19 z u15
    have u24 : ¬ v233 := fun z => c275 z u7 u17
    have u25 : v86 := fromNegation (fun z => c330 u4 u18 z u12)
    have u26 : ¬ v209 := fun z => c746 z u0 u5 u24
    have u27 : ¬ v244 := fun z => c758 u8 z u5 u24
    have u28 : v221 := fromNegation (fun z => c101 u22 z u10)
    have u29 : ¬ v232 := fun z => c105 z u24 u11
    have u30 : ¬ v129 := fun z => c201 u25 z u9
    have u31 : v43 := fromNegation (fun z => c369 z u16 u27 u2)
    have u32 : v75 := fromNegation (fun z => c374 z u16 u27 u2)
    have u33 : v103 := fromNegation (fun z => c383 z u16 u27 u2)
    have u34 : v135 := fromNegation (fun z => c388 z u16 u27 u2)
    have u35 : ¬ v204 := fun z => c744 z u0 u5 u29
    have u36 : v73 := fromNegation (fun z => c972 z a0 u28)
    have u37 : ¬ v25 := fun z => c146 z u32 u3
    have u38 : ¬ v54 := fun z => c165 z u33 u3
    have u39 : ¬ v87 := fun z => c202 z u34 u3
    have u40 : v0 := fromNegation (fun z => c277 z u4 u18 u39)
    have u41 : v104 := fromNegation (fun z => c345 u4 u38 z u35)
    have u42 : v78 := fromNegation (fun z => c354 u37 z u26 u2)
    have u43 : v106 := fromNegation (fun z => c42 u38 u42 z)
    have u44 : ¬ v24 := fun z => c117 u40 z u36
    have u45 : v70 := fromNegation (fun z => c491 u31 u44 z u14)
    have u46 : ¬ v178 := fun z => c974 u45 u19 z
    have u47 : v128 := fromNegation (fun z => c691 u34 u3 z u46)
    have u48 : ¬ v172 := fun z => c730 z u8 u46 u29
    have u49 : v69 := fromNegation (fun z => c898 z u47 u31 u30 u21 u48 u40)
    have u50 : ¬ v173 := fun z => c189 u49 z u28
    have u51 : v217 := fromNegation (fun z => c608 u41 u23 u48 z)
    have u52 : v222 := fromNegation (fun z => c637 u43 u23 u50 z)
    have u53 : ¬ v238 := fun z => c757 u51 z u5 u29
    have u54 : ¬ v252 := fun z => c760 u52 z u5 u24
    exact c397 a0 u53 u54 u2
  have c976 : v154 → (¬ v113) → v252 → False := fun a0 a1 a2 => by
    have u0 : ¬ v259 := fun z => c3 z
    have u1 : v199 := fromNegation (fun z => c4 z)
    have u2 : ¬ v22 := fun z => c5 z
    have u3 : ¬ v214 := fun z => c6 z
    have u4 : v258 := fromNegation (fun z => c8 z)
    have u5 : v219 := fromNegation (fun z => c9 z)
    have u6 : v256 := fromNegation (fun z => c112 z u4 u0)
    have u7 : ¬ v200 := fun z => c833 z
    have u8 : v262 := fromNegation (fun z => c944 z)
    have u9 : ¬ v52 := fun z => c970 z
    have u10 : v198 := fromNegation (fun z => c975 z)
    have u11 : v135 := fromNegation (fun z => c71 z a0 u7)
    have u12 : ¬ v87 := fun z => c202 z u11 u1
    have u13 : ¬ v233 := fun z => c275 z u4 u8
    have u14 : v0 := fromNegation (fun z => c277 z u2 u9 u12)
    have u15 : ¬ v244 := fun z => c758 u5 z u3 u13
    have u16 : ¬ v232 := fun z => c105 z u13 u6
    have u17 : v43 := fromNegation (fun z => c369 z u7 u15 u0)
    have u18 : v90 := fromNegation (fun z => c484 u17 u2 u9 z)
    have u19 : v59 := fromNegation (fun z => c511 u17 u1 u2 z)
    have u20 : v230 := fromNegation (fun z => c621 u18 a0 a1 z)
    have u21 : v114 := fromNegation (fun z => c622 u18 a0 z u16)
    have u22 : v83 := fromNegation (fun z => c45 u19 z u21)
    have u23 : ¬ v27 := fun z => c120 u14 z u22
    have u24 : ¬ v82 := fun z => c199 z u20 a2
    exact c499 u17 u10 u23 u24
  have c977 : (¬ v178) → False := fun a0 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v95 := fun z => c208 z u5 u2
    have u10 : ¬ v126 := fun z => c221 z u5 u2
    have u11 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u12 : ¬ v200 := fun z => c833 z
    have u13 : v262 := fromNegation (fun z => c944 z)
    have u14 : ¬ v52 := fun z => c970 z
    have u15 : v198 := fromNegation (fun z => c975 z)
    have u16 : ¬ v29 := fun z => c21 u3 z u14
    have u17 : ¬ v23 := fun z => c22 u3 z u16
    have u18 : ¬ v233 := fun z => c275 z u6 u13
    have u19 : v86 := fromNegation (fun z => c330 u3 u14 z u10)
    have u20 : v42 := fromNegation (fun z => c367 z u0 u4 u18)
    have u21 : v88 := fromNegation (fun z => c474 u20 u3 u14 z)
    have u22 : ¬ v244 := fun z => c758 u7 z u4 u18
    have u23 : ¬ v232 := fun z => c105 z u18 u8
    have u24 : ¬ v127 := fun z => c200 u19 z u11
    have u25 : ¬ v142 := fun z => c205 u21 z u7
    have u26 : v17 := fromNegation (fun z => c325 z u12 u22 u1)
    have u27 : v43 := fromNegation (fun z => c369 z u12 u22 u1)
    have u28 : v103 := fromNegation (fun z => c383 z u12 u22 u1)
    have u29 : v135 := fromNegation (fun z => c388 z u12 u22 u1)
    have u30 : v61 := fromNegation (fun z => c476 u20 u17 z u24)
    have u31 : v97 := fromNegation (fun z => c613 u28 u2 z a0)
    have u32 : v173 := fromNegation (fun z => c687 u29 u15 u24 z)
    have u33 : v128 := fromNegation (fun z => c691 u29 u2 z a0)
    have u34 : v141 := fromNegation (fun z => c692 u29 u2 z u4)
    have u35 : ¬ v172 := fun z => c730 z u7 a0 u23
    have u36 : ¬ v222 := fun z => c732 u32 z a0 u23
    have u37 : ¬ v213 := fun z => c805 z u31 u20 u32
    have u38 : ¬ v192 := fun z => c90 u0 z u37
    have u39 : ¬ v177 := fun z => c174 u30 u33 z
    have u40 : ¬ v62 := fun z => c179 z u29 u2
    have u41 : ¬ v87 := fun z => c202 z u29 u2
    have u42 : v252 := fromNegation (fun z => c394 u38 u36 z u1)
    have u43 : v35 := fromNegation (fun z => c494 u27 z u24 u35)
    have u44 : v229 := fromNegation (fun z => c727 u5 u2 u39 z)
    have u45 : ¬ v2 := fun z => c128 z u43 u33
    have u46 : v37 := fromNegation (fun z => c429 u26 u45 z u25)
    have u47 : v56 := fromNegation (fun z => c479 u46 u34 u3 z)
    have u48 : ¬ v113 := fun z => c170 u47 z u44
    have u49 : ¬ v154 := fun z => c976 z u48 u42
    have u50 : ¬ v139 := fun z => c717 z u49 u22 u1
    have u51 : v1 := fromNegation (fun z => c296 z u16 u41 u50)
    have u52 : v211 := fromNegation (fun z => c350 u17 u40 u50 z)
    have u53 : v260 := fromNegation (fun z => c756 u52 u12 u22 z)
    have u54 : ¬ v30 := fun z => c124 u51 z u31
    have u55 : ¬ v230 := fun z => c274 z u42 u53
    have u56 : v96 := fromNegation (fun z => c493 u27 u54 z u35)
    have u57 : ¬ v53 := fun z => c160 z u56 u11
    have u58 : v169 := fromNegation (fun z => c340 u3 u57 u9 z)
    have u59 : v98 := fromNegation (fun z => c485 u27 u3 u57 z)
    have u60 : ¬ v183 := fun z => c625 u59 z u48 u55
    exact c735 u58 u60 u22 u1
  have c978 : v100 → False := fun a0 => by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : ¬ v126 := fun z => c221 z u5 u2
    have u9 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u10 : ¬ v200 := fun z => c833 z
    have u11 : ¬ v52 := fun z => c970 z
    have u12 : v198 := fromNegation (fun z => c975 z)
    have u13 : v178 := fromNegation (fun z => c977 z)
    have u14 : ¬ v29 := fun z => c21 u3 z u11
    have u15 : ¬ v23 := fun z => c22 u3 z u14
    have u16 : ¬ v233 := fun z => c262 u13 z u6
    have u17 : v86 := fromNegation (fun z => c330 u3 u11 z u8)
    have u18 : v42 := fromNegation (fun z => c367 z u0 u4 u16)
    have u19 : v88 := fromNegation (fun z => c474 u18 u3 u11 z)
    have u20 : ¬ v244 := fun z => c758 u7 z u4 u16
    have u21 : ¬ v127 := fun z => c200 u17 z u9
    have u22 : ¬ v142 := fun z => c205 u19 z u7
    have u23 : v17 := fromNegation (fun z => c325 z u10 u20 u1)
    have u24 : v43 := fromNegation (fun z => c369 z u10 u20 u1)
    have u25 : v135 := fromNegation (fun z => c388 z u10 u20 u1)
    have u26 : v61 := fromNegation (fun z => c476 u18 u15 z u21)
    have u27 : v63 := fromNegation (fun z => c488 u24 u15 z u22)
    have u28 : v59 := fromNegation (fun z => c511 u24 u2 u3 z)
    have u29 : v141 := fromNegation (fun z => c692 u25 u2 z u4)
    have u30 : v73 := fromNegation (fun z => c39 u28 z a0)
    have u31 : ¬ v128 := fun z => c175 u26 z u13
    have u32 : ¬ v213 := fun z => c180 u27 u29 z
    have u33 : ¬ v87 := fun z => c202 z u25 u2
    have u34 : v0 := fromNegation (fun z => c277 z u3 u11 u33)
    have u35 : v177 := fromNegation (fun z => c688 u25 u12 u31 z)
    have u36 : v229 := fromNegation (fun z => c741 u2 u0 u32 z)
    have u37 : v184 := fromNegation (fun z => c86 u13 z u36)
    have u38 : ¬ v24 := fun z => c117 u34 z u30
    have u39 : ¬ v70 := fun z => c192 z u35 u36
    have u40 : ¬ v97 := fun z => c214 z u35 u36
    have u41 : ¬ v37 := fun z => c480 z u29 u38 u39
    have u42 : ¬ v96 := fun z => c55 z u40 u9
    have u43 : v2 := fromNegation (fun z => c429 u23 z u41 u22)
    have u44 : v53 := fromNegation (fun z => c475 u18 u3 z u42)
    have u45 : v1 := fromNegation (fun z => c12 z u43 u14)
    have u46 : ¬ v30 := fun z => c125 u45 z a0
    have u47 : ¬ v99 := fun z => c164 u44 z u37
    exact c501 u24 u12 u46 u47
  have c979 : False := by
    have u0 : ¬ v191 := fun z => c0 z
    have u1 : ¬ v259 := fun z => c3 z
    have u2 : v199 := fromNegation (fun z => c4 z)
    have u3 : ¬ v22 := fun z => c5 z
    have u4 : ¬ v214 := fun z => c6 z
    have u5 : v165 := fromNegation (fun z => c7 z)
    have u6 : v258 := fromNegation (fun z => c8 z)
    have u7 : v219 := fromNegation (fun z => c9 z)
    have u8 : v256 := fromNegation (fun z => c112 z u6 u1)
    have u9 : ¬ v126 := fun z => c221 z u5 u2
    have u10 : v171 := fromNegation (fun z => c725 u5 u2 z u4)
    have u11 : ¬ v200 := fun z => c833 z
    have u12 : v262 := fromNegation (fun z => c944 z)
    have u13 : ¬ v52 := fun z => c970 z
    have u14 : v198 := fromNegation (fun z => c975 z)
    have u15 : v178 := fromNegation (fun z => c977 z)
    have u16 : ¬ v100 := fun z => c978 z
    have u17 : ¬ v29 := fun z => c21 u3 z u13
    have u18 : ¬ v23 := fun z => c22 u3 z u17
    have u19 : ¬ v233 := fun z => c262 u15 z u6
    have u20 : ¬ v188 := fun z => c265 z u6 u12
    have u21 : v86 := fromNegation (fun z => c330 u3 u13 z u9)
    have u22 : v42 := fromNegation (fun z => c367 z u0 u4 u19)
    have u23 : v88 := fromNegation (fun z => c474 u22 u3 u13 z)
    have u24 : ¬ v244 := fun z => c758 u7 z u4 u19
    have u25 : ¬ v187 := fun z => c89 z u20 u8
    have u26 : ¬ v127 := fun z => c200 u21 z u10
    have u27 : ¬ v142 := fun z => c205 u23 z u7
    have u28 : v43 := fromNegation (fun z => c369 z u11 u24 u1)
    have u29 : v103 := fromNegation (fun z => c383 z u11 u24 u1)
    have u30 : v135 := fromNegation (fun z => c388 z u11 u24 u1)
    have u31 : v61 := fromNegation (fun z => c476 u22 u18 z u26)
    have u32 : v90 := fromNegation (fun z => c484 u28 u3 u13 z)
    have u33 : v63 := fromNegation (fun z => c488 u28 u18 z u27)
    have u34 : v109 := fromNegation (fun z => c614 u29 u2 z u4)
    have u35 : ¬ v154 := fun z => c619 u32 z u16 u25
    have u36 : ¬ v110 := fun z => c632 z u7 u16 u25
    have u37 : v141 := fromNegation (fun z => c692 u30 u2 z u4)
    have u38 : ¬ v139 := fun z => c717 z u35 u24 u1
    have u39 : ¬ v128 := fun z => c175 u31 z u15
    have u40 : ¬ v62 := fun z => c179 z u30 u2
    have u41 : ¬ v213 := fun z => c180 u33 u37 z
    have u42 : ¬ v87 := fun z => c202 z u30 u2
    have u43 : v1 := fromNegation (fun z => c296 z u17 u42 u38)
    have u44 : v211 := fromNegation (fun z => c350 u18 u40 u38 z)
    have u45 : v55 := fromNegation (fun z => c486 u28 u3 z u36)
    have u46 : v177 := fromNegation (fun z => c688 u30 u14 u39 z)
    have u47 : v229 := fromNegation (fun z => c741 u2 u0 u41 z)
    have u48 : ¬ v192 := fun z => c90 u0 z u41
    have u49 : ¬ v32 := fun z => c127 u43 z u34
    have u50 : ¬ v251 := fun z => c259 u46 u47 z
    have u51 : v111 := fromNegation (fun z => c502 u28 u14 u49 z)
    have u52 : v221 := fromNegation (fun z => c755 u44 u48 z u50)
    exact c169 u45 u51 u52
  exact c979

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1
