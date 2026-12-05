import Embed12Rules

namespace Green17Embed12

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

def pointsN9 : List Nat := [2,19,32,33,50,55,71,84,93,94,107,122]

theorem excludeN9 (f : Nat → Bool) (m : Coloring f) (fixed : Pinned f pointsN9) : False := by
  have v2 : f 4=true := fixed 2 (by decide)
  have v9 : f 18=false := fixed 9 (by decide)
  have v19 : f 38=true := fixed 19 (by decide)
  have v20 : f 40=false := fixed 20 (by decide)
  have v21 : f 42=false := fixed 21 (by decide)
  have v22 : f 44=false := fixed 22 (by decide)
  have v25 : f 50=false := fixed 25 (by decide)
  have v26 : f 52=false := fixed 26 (by decide)
  have v29 : f 58=false := fixed 29 (by decide)
  have v31 : f 62=false := fixed 31 (by decide)
  have v32 : f 64=true := fixed 32 (by decide)
  have v33 : f 66=true := fixed 33 (by decide)
  have v34 : f 68=false := fixed 34 (by decide)
  have v35 : f 70=false := fixed 35 (by decide)
  have v36 : f 72=false := fixed 36 (by decide)
  have v38 : f 76=false := fixed 38 (by decide)
  have v39 : f 78=false := fixed 39 (by decide)
  have v40 : f 80=false := fixed 40 (by decide)
  have v41 : f 82=false := fixed 41 (by decide)
  have v42 : f 84=false := fixed 42 (by decide)
  have v44 : f 88=false := fixed 44 (by decide)
  have v45 : f 90=false := fixed 45 (by decide)
  have v46 : f 92=false := fixed 46 (by decide)
  have v47 : f 94=false := fixed 47 (by decide)
  have v48 : f 96=false := fixed 48 (by decide)
  have v49 : f 98=false := fixed 49 (by decide)
  have v50 : f 100=true := fixed 50 (by decide)
  have v51 : f 102=false := fixed 51 (by decide)
  have v52 : f 104=false := fixed 52 (by decide)
  have v53 : f 106=false := fixed 53 (by decide)
  have v54 : f 108=false := fixed 54 (by decide)
  have v55 : f 110=true := fixed 55 (by decide)
  have v56 : f 112=false := fixed 56 (by decide)
  have v57 : f 114=false := fixed 57 (by decide)
  have v58 : f 116=false := fixed 58 (by decide)
  have v59 : f 118=false := fixed 59 (by decide)
  have v60 : f 120=false := fixed 60 (by decide)
  have v61 : f 122=false := fixed 61 (by decide)
  have v62 : f 124=false := fixed 62 (by decide)
  have v63 : f 126=false := fixed 63 (by decide)
  have v64 : f 128=false := fixed 64 (by decide)
  have v65 : f 130=false := fixed 65 (by decide)
  have v66 : f 132=false := fixed 66 (by decide)
  have v67 : f 134=false := fixed 67 (by decide)
  have v68 : f 136=false := fixed 68 (by decide)
  have v69 : f 138=false := fixed 69 (by decide)
  have v70 : f 140=false := fixed 70 (by decide)
  have v71 : f 142=true := fixed 71 (by decide)
  have v72 : f 144=false := fixed 72 (by decide)
  have v73 : f 146=false := fixed 73 (by decide)
  have v74 : f 148=false := fixed 74 (by decide)
  have v75 : f 150=false := fixed 75 (by decide)
  have v76 : f 152=false := fixed 76 (by decide)
  have v77 : f 154=false := fixed 77 (by decide)
  have v78 : f 156=false := fixed 78 (by decide)
  have v79 : f 158=false := fixed 79 (by decide)
  have v80 : f 160=false := fixed 80 (by decide)
  have v81 : f 162=false := fixed 81 (by decide)
  have v82 : f 164=false := fixed 82 (by decide)
  have v83 : f 166=false := fixed 83 (by decide)
  have v84 : f 168=true := fixed 84 (by decide)
  have v85 : f 170=false := fixed 85 (by decide)
  have v86 : f 172=false := fixed 86 (by decide)
  have v87 : f 174=false := fixed 87 (by decide)
  have v88 : f 176=false := fixed 88 (by decide)
  have v89 : f 178=false := fixed 89 (by decide)
  have v90 : f 180=false := fixed 90 (by decide)
  have v91 : f 182=false := fixed 91 (by decide)
  have v92 : f 184=false := fixed 92 (by decide)
  have v93 : f 186=true := fixed 93 (by decide)
  have v94 : f 188=true := fixed 94 (by decide)
  have v97 : f 194=false := fixed 97 (by decide)
  have v100 : f 200=false := fixed 100 (by decide)
  have v101 : f 202=false := fixed 101 (by decide)
  have v102 : f 204=false := fixed 102 (by decide)
  have v104 : f 208=false := fixed 104 (by decide)
  have v107 : f 214=true := fixed 107 (by decide)
  have v110 : f 220=false := fixed 110 (by decide)
  have v111 : f 222=false := fixed 111 (by decide)
  have v113 : f 226=false := fixed 113 (by decide)
  have v118 : f 236=false := fixed 118 (by decide)
  have v119 : f 238=false := fixed 119 (by decide)
  have v122 : f 244=true := fixed 122 (by decide)
  have v124 : f 248=false := fixed 124 (by decide)
  have v125 : f 250=false := fixed 125 (by decide)
  have v126 : f 252=false := fixed 126 (by decide)
  have v132 : f 264=false := fixed 132 (by decide)
  have v141 : f 57=false := forceFalse _ (fun opposite => m.free 4 53 (by decide) (by decide) v2 opposite v55)
  have v142 : f 73=false := forceFalse _ (fun opposite => m.free 4 69 (by decide) (by decide) v2 opposite v71)
  have v143 : f 95=false := forceFalse _ (fun opposite => m.free 4 91 (by decide) (by decide) v2 opposite v93)
  have v144 : f 109=false := forceFalse _ (fun opposite => m.free 4 105 (by decide) (by decide) v2 opposite v107)
  have v145 : f 51=false := forceFalse _ (fun opposite => m.free 38 13 (by decide) (by decide) v19 opposite v32)
  have v146 : f 69=false := forceFalse _ (fun opposite => m.free 38 31 (by decide) (by decide) v19 opposite v50)
  have v147 : f 103=false := forceFalse _ (fun opposite => m.free 38 65 (by decide) (by decide) v19 opposite v84)
  have v148 : f 113=false := forceFalse _ (fun opposite => m.free 38 75 (by decide) (by decide) v19 opposite v94)
  have v149 : f 141=false := forceFalse _ (fun opposite => m.free 38 103 (by decide) (by decide) v19 opposite v122)
  have v151 : f 87=false := forceFalse _ (fun opposite => m.free 64 23 (by decide) (by decide) v32 opposite v55)
  have v152 : f 125=false := forceFalse _ (fun opposite => m.free 64 61 (by decide) (by decide) v32 opposite v93)
  have v153 : f 139=false := forceFalse _ (fun opposite => m.free 64 75 (by decide) (by decide) v32 opposite v107)
  have v154 : f 83=false := forceFalse _ (fun opposite => m.free 66 17 (by decide) (by decide) v33 opposite v50)
  have v155 : f 117=false := forceFalse _ (fun opposite => m.free 66 51 (by decide) (by decide) v33 opposite v84)
  have v156 : f 127=false := forceFalse _ (fun opposite => m.free 66 61 (by decide) (by decide) v33 opposite v94)
  have v157 : f 155=false := forceFalse _ (fun opposite => m.free 66 89 (by decide) (by decide) v33 opposite v122)
  have v158 : f 105=false := forceFalse _ (fun opposite => m.free 100 5 (by decide) (by decide) v50 opposite v55)
  have v159 : f 121=false := forceFalse _ (fun opposite => m.free 100 21 (by decide) (by decide) v50 opposite v71)
  have v160 : f 143=false := forceFalse _ (fun opposite => m.free 100 43 (by decide) (by decide) v50 opposite v93)
  have v161 : f 157=false := forceFalse _ (fun opposite => m.free 100 57 (by decide) (by decide) v50 opposite v107)
  have v162 : f 149=false := forceFalse _ (fun opposite => m.free 110 39 (by decide) (by decide) v55 opposite v94)
  have v165 : f 193=false := forceFalse _ (fun opposite => m.free 142 51 (by decide) (by decide) v71 opposite v122)
  have v167 : f 187=false := forceFalse _ (fun opposite => m.free 186 1 (by decide) (by decide) v93 opposite v94)
  have v168 : f 215=false := forceFalse _ (fun opposite => m.free 186 29 (by decide) (by decide) v93 opposite v122)
  have v169 : f 201=false := forceFalse _ (fun opposite => m.free 188 13 (by decide) (by decide) v94 opposite v107)
  have v170 : f 229=false := forceFalse _ (fun opposite => m.free 214 15 (by decide) (by decide) v107 opposite v122)
  have v281 : f 29=false := by
    apply forceFalse
    intro v224
    have v225 : f 47=false := forceFalse _ (fun opposite => m.free 29 9 (by decide) (by decide) v224 v19 opposite)
    have v226 : f 99=false := forceFalse _ (fun opposite => m.free 29 35 (by decide) (by decide) v224 v32 opposite)
    have v227 : f 171=false := forceFalse _ (fun opposite => m.free 29 71 (by decide) (by decide) v224 v50 opposite)
    have v229 : f 61=true := forceTrue _ (fun opposite => no_blue f m 50 11 (by decide) (by decide) v25 opposite v36 v154 v47 v158 v58 v156 v69 v162 v80 v227 v91 v165 v102 v168 v113)
    have v230 : f 237=true := forceTrue _ (fun opposite => no_blue f m 72 11 (by decide) (by decide) v36 v154 v47 v158 v58 v156 v69 v162 v80 v227 v91 v165 v102 v168 v113 opposite v124)
    have v231 : f 67=false := forceFalse _ (fun opposite => m.free 61 3 (by decide) (by decide) v229 v32 opposite)
    have v232 : f 71=false := forceFalse _ (fun opposite => m.free 61 5 (by decide) (by decide) v229 v33 opposite)
    have v235 : f 93=false := forceFalse _ (fun opposite => m.free 29 32 (by decide) (by decide) v224 v229 opposite)
    have v240 : f 135=false := forceFalse _ (fun opposite => m.free 135 51 (by decide) (by decide) opposite v93 v230)
    have v241 : f 133=false := forceFalse _ (fun opposite => m.free 29 104 (by decide) (by decide) v224 opposite v230)
    have v242 : f 123=true := forceTrue _ (fun opposite => no_blue f m 68 5 (by decide) (by decide) v34 v142 v39 v154 v44 v235 v49 v147 v54 v148 v59 opposite v64 v241 v69 v160 v74)
    have v243 : f 97=false := forceFalse _ (fun opposite => m.free 97 13 (by decide) (by decide) opposite v55 v242)
    have v244 : f 161=false := forceFalse _ (fun opposite => m.free 123 19 (by decide) (by decide) v242 v71 opposite)
    have v245 : f 77=false := forceFalse _ (fun opposite => m.free 77 23 (by decide) (by decide) opposite v50 v242)
    have v246 : f 213=false := forceFalse _ (fun opposite => m.free 123 45 (by decide) (by decide) v242 v84 opposite)
    have v247 : f 5=false := forceFalse _ (fun opposite => m.free 5 59 (by decide) (by decide) opposite v32 v242)
    have v248 : f 185=false := forceFalse _ (fun opposite => m.free 61 62 (by decide) (by decide) v229 v242 opposite)
    have v252 : f 107=true := forceTrue _ (fun opposite => no_blue f m 42 5 (by decide) (by decide) v21 v225 v26 v141 v31 v231 v36 v245 v41 v151 v46 v243 v51 opposite v56 v155 v61)
    have v253 : f 31=true := forceTrue _ (fun opposite => no_blue f m 5 13 (by decide) (by decide) v247 v9 opposite v22 v141 v35 v154 v48 v144 v61 v240 v74 v244 v87 v167 v100 v246)
    have v255 : f 115=false := forceFalse _ (fun opposite => m.free 107 8 (by decide) (by decide) v252 opposite v242)
    have v260 : f 183=false := forceFalse _ (fun opposite => m.free 31 76 (by decide) (by decide) v253 v252 opposite)
    have v266 : f 101=false := forceFalse _ (fun opposite => m.free 31 35 (by decide) (by decide) v253 v33 opposite)
    have v267 : f 169=false := forceFalse _ (fun opposite => m.free 31 69 (by decide) (by decide) v253 v50 opposite)
    have v274 : f 129=true := forceTrue _ (fun opposite => no_blue f m 73 7 (by decide) (by decide) v142 v40 v151 v47 v266 v54 v255 v61 opposite v68 v160 v75 v161 v82 v227 v89 v248)
    have v275 : f 85=true := forceTrue _ (fun opposite => no_blue f m 71 7 (by decide) (by decide) v232 v39 opposite v46 v226 v53 v148 v60 v156 v67 v149 v74 v157 v81 v267 v88 v260)
    exact m.free 85 22 (by decide) (by decide) v275 v252 v274
  have v356 : f 101=false := by
    apply forceFalse
    intro v335
    have v340 : f 183=false := forceFalse _ (fun opposite => m.free 101 41 (by decide) (by decide) v335 v71 opposite)
    have v344 : f 161=true := forceTrue _ (fun opposite => no_blue f m 18 11 (by decide) (by decide) v9 v281 v20 v145 v31 v142 v42 v143 v53 v155 v64 v153 v75 opposite v86 v340 v97)
    have v345 : f 175=false := forceFalse _ (fun opposite => m.free 161 7 (by decide) (by decide) v344 v84 opposite)
    have v347 : f 211=false := forceFalse _ (fun opposite => m.free 161 25 (by decide) (by decide) v344 v93 opposite)
    exact no_blue f m 94 9 (by decide) (by decide) v47 v147 v56 v159 v65 v153 v74 v161 v83 v345 v92 v165 v101 v347 v110 v170 v119
  have v376 : f 153=false := by
    apply forceFalse
    intro v357
    have v359 : f 183=false := forceFalse _ (fun opposite => m.free 153 15 (by decide) (by decide) v357 v84 opposite)
    have v365 : f 161=true := forceTrue _ (fun opposite => no_blue f m 18 11 (by decide) (by decide) v9 v281 v20 v145 v31 v142 v42 v143 v53 v155 v64 v153 v75 opposite v86 v359 v97)
    have v366 : f 175=false := forceFalse _ (fun opposite => m.free 161 7 (by decide) (by decide) v365 v84 opposite)
    have v370 : f 211=false := forceFalse _ (fun opposite => m.free 161 25 (by decide) (by decide) v365 v93 opposite)
    exact no_blue f m 94 9 (by decide) (by decide) v47 v147 v56 v159 v65 v153 v74 v161 v83 v366 v92 v165 v101 v370 v110 v170 v119
  have v401 : f 159=false := by
    apply forceFalse
    intro v377
    have v380 : f 61=false := forceFalse _ (fun opposite => m.free 61 49 (by decide) (by decide) opposite v55 v377)
    have v383 : f 171=true := forceTrue _ (fun opposite => no_blue f m 50 11 (by decide) (by decide) v25 v380 v36 v154 v47 v158 v58 v156 v69 v162 v80 opposite v91 v165 v102 v168 v113)
    have v385 : f 183=false := forceFalse _ (fun opposite => m.free 159 12 (by decide) (by decide) v377 v383 opposite)
    have v388 : f 161=true := forceTrue _ (fun opposite => no_blue f m 18 11 (by decide) (by decide) v9 v281 v20 v145 v31 v142 v42 v143 v53 v155 v64 v153 v75 opposite v86 v385 v97)
    have v390 : f 175=false := forceFalse _ (fun opposite => m.free 161 7 (by decide) (by decide) v388 v84 opposite)
    have v394 : f 211=false := forceFalse _ (fun opposite => m.free 161 25 (by decide) (by decide) v388 v93 opposite)
    exact no_blue f m 94 9 (by decide) (by decide) v47 v147 v56 v159 v65 v153 v74 v161 v83 v390 v92 v165 v101 v394 v110 v170 v119
  have v411 : f 161=false := by
    apply forceFalse
    intro v402
    have v403 : f 175=false := forceFalse _ (fun opposite => m.free 161 7 (by decide) (by decide) v402 v84 opposite)
    have v405 : f 211=false := forceFalse _ (fun opposite => m.free 161 25 (by decide) (by decide) v402 v93 opposite)
    exact no_blue f m 94 9 (by decide) (by decide) v47 v147 v56 v159 v65 v153 v74 v161 v83 v403 v92 v165 v101 v405 v110 v170 v119
  have v412 : f 183=true := forceTrue _ (fun opposite => no_blue f m 18 11 (by decide) (by decide) v9 v281 v20 v145 v31 v142 v42 v143 v53 v155 v64 v153 v75 v411 v86 opposite v97)
  have v458 : f 167=false := by
    apply forceFalse
    intro v416
    have v419 : f 151=false := forceFalse _ (fun opposite => m.free 151 16 (by decide) (by decide) opposite v416 v412)
    have v427 : f 147=true := forceTrue _ (fun opposite => no_blue f m 146 1 (by decide) (by decide) v73 opposite v74 v162 v75 v419 v76 v376 v77 v157 v78 v161 v79 v401 v80 v411 v81)
    have v428 : f 163=true := forceTrue _ (fun opposite => no_blue f m 148 1 (by decide) (by decide) v74 v162 v75 v419 v76 v376 v77 v157 v78 v161 v79 v401 v80 v411 v81 opposite v82)
    have v440 : f 131=false := forceFalse _ (fun opposite => m.free 131 16 (by decide) (by decide) opposite v427 v428)
    have v441 : f 111=false := forceFalse _ (fun opposite => m.free 111 36 (by decide) (by decide) opposite v427 v412)
    have v444 : f 171=false := forceFalse _ (fun opposite => m.free 163 4 (by decide) (by decide) v428 v416 opposite)
    exact no_blue f m 96 5 (by decide) (by decide) v48 v356 v53 v441 v58 v159 v63 v440 v68 v149 v73 v419 v78 v411 v83 v444 v88
  have v498 : f 173=false := by
    apply forceFalse
    intro v459
    have v460 : f 163=false := forceFalse _ (fun opposite => m.free 163 5 (by decide) (by decide) opposite v84 v459)
    have v463 : f 111=false := forceFalse _ (fun opposite => m.free 111 31 (by decide) (by decide) opposite v71 v459)
    have v467 : f 151=true := forceTrue _ (fun opposite => no_blue f m 148 1 (by decide) (by decide) v74 v162 v75 opposite v76 v376 v77 v157 v78 v161 v79 v401 v80 v411 v81 v460 v82)
    have v468 : f 97=true := forceTrue _ (fun opposite => no_blue f m 62 7 (by decide) (by decide) v31 v146 v38 v154 v45 opposite v52 v463 v59 v152 v66 v153 v73 v376 v80 v458 v87)
    have v469 : f 133=false := forceFalse _ (fun opposite => m.free 133 9 (by decide) (by decide) opposite v71 v467)
    have v471 : f 129=false := forceFalse _ (fun opposite => m.free 129 22 (by decide) (by decide) opposite v467 v459)
    have v473 : f 119=false := forceFalse _ (fun opposite => m.free 119 32 (by decide) (by decide) opposite v467 v412)
    have v479 : f 123=false := forceFalse _ (fun opposite => m.free 97 13 (by decide) (by decide) v468 v55 opposite)
    have v481 : f 135=false := forceFalse _ (fun opposite => m.free 97 38 (by decide) (by decide) v468 opposite v459)
    have v487 : f 131=true := forceTrue _ (fun opposite => no_blue f m 117 1 (by decide) (by decide) v155 v59 v473 v60 v159 v61 v479 v62 v152 v63 v156 v64 v471 v65 opposite v66 v469)
    have v491 : f 115=true := forceTrue _ (fun opposite => no_blue f m 113 1 (by decide) (by decide) v148 v57 opposite v58 v155 v59 v473 v60 v159 v61 v479 v62 v152 v63 v156 v64 v471)
    have v492 : f 99=true := forceTrue _ (fun opposite => no_blue f m 96 3 (by decide) (by decide) v48 opposite v51 v158 v54 v463 v57 v155 v60 v479 v63 v471 v66 v481 v69 v149 v72)
    exact m.free 99 16 (by decide) (by decide) v492 v491 v487
  have v537 : f 175=false := by
    apply forceFalse
    intro v499
    have v500 : f 179=false := forceFalse _ (fun opposite => m.free 175 4 (by decide) (by decide) v499 opposite v412)
    have v505 : f 137=true := forceTrue _ (fun opposite => no_blue f m 134 3 (by decide) (by decide) v67 opposite v70 v160 v73 v162 v76 v157 v79 v411 v82 v458 v85 v498 v88 v500 v91)
    have v506 : f 147=false := forceFalse _ (fun opposite => m.free 137 5 (by decide) (by decide) v505 v71 opposite)
    have v508 : f 63=false := forceFalse _ (fun opposite => m.free 63 37 (by decide) (by decide) opposite v50 v505)
    have v510 : f 213=false := forceFalse _ (fun opposite => m.free 137 38 (by decide) (by decide) v505 v499 opposite)
    have v513 : f 239=false := forceFalse _ (fun opposite => m.free 137 51 (by decide) (by decide) v505 v94 opposite)
    have v514 : f 151=true := forceTrue _ (fun opposite => no_blue f m 146 1 (by decide) (by decide) v73 v506 v74 v162 v75 opposite v76 v376 v77 v157 v78 v161 v79 v401 v80 v411 v81)
    have v515 : f 135=true := forceTrue _ (fun opposite => no_blue f m 44 13 (by decide) (by decide) v22 v141 v35 v154 v48 v144 v61 opposite v74 v411 v87 v167 v100 v510 v113 v513 v126)
    have v516 : f 133=false := forceFalse _ (fun opposite => m.free 133 9 (by decide) (by decide) opposite v71 v514)
    have v518 : f 123=false := forceFalse _ (fun opposite => m.free 123 14 (by decide) (by decide) opposite v505 v514)
    have v519 : f 119=false := forceFalse _ (fun opposite => m.free 119 16 (by decide) (by decide) opposite v515 v514)
    have v528 : f 93=true := forceTrue _ (fun opposite => no_blue f m 58 5 (by decide) (by decide) v29 v508 v34 v142 v39 v154 v44 opposite v49 v147 v54 v148 v59 v518 v64 v516 v69)
    have v530 : f 115=true := forceTrue _ (fun opposite => no_blue f m 112 1 (by decide) (by decide) v56 v148 v57 opposite v58 v155 v59 v519 v60 v159 v61 v518 v62 v152 v63 v156 v64)
    exact m.free 93 22 (by decide) (by decide) v528 v530 v505
  have v538 : f 211=true := forceTrue _ (fun opposite => no_blue f m 94 9 (by decide) (by decide) v47 v147 v56 v159 v65 v153 v74 v161 v83 v537 v92 v165 v101 opposite v110 v170 v119)
  have v579 : f 179=false := by
    apply forceFalse
    intro v543
    have v546 : f 147=false := forceFalse _ (fun opposite => m.free 147 32 (by decide) (by decide) opposite v543 v538)
    have v547 : f 243=false := forceFalse _ (fun opposite => m.free 179 32 (by decide) (by decide) v543 v538 opposite)
    have v550 : f 151=true := forceTrue _ (fun opposite => no_blue f m 146 1 (by decide) (by decide) v73 v546 v74 v162 v75 opposite v76 v376 v77 v157 v78 v161 v79 v401 v80 v411 v81)
    have v551 : f 145=true := forceTrue _ (fun opposite => no_blue f m 138 7 (by decide) (by decide) v69 opposite v76 v401 v83 v498 v90 v167 v97 v169 v104 v168 v111 v170 v118 v547 v125)
    have v552 : f 257=true := forceTrue _ (fun opposite => no_blue f m 152 7 (by decide) (by decide) v76 v401 v83 v498 v90 v167 v97 v169 v104 v168 v111 v170 v118 v547 v125 opposite v132)
    have v555 : f 123=false := forceFalse _ (fun opposite => m.free 123 28 (by decide) (by decide) opposite v550 v543)
    have v557 : f 119=false := forceFalse _ (fun opposite => m.free 119 32 (by decide) (by decide) opposite v550 v412)
    have v563 : f 111=false := forceFalse _ (fun opposite => m.free 111 34 (by decide) (by decide) opposite v551 v543)
    have v573 : f 115=false := forceFalse _ (fun opposite => m.free 115 71 (by decide) (by decide) opposite v93 v552)
    exact no_blue f m 111 1 (by decide) (by decide) v563 v56 v148 v57 v573 v58 v155 v59 v557 v60 v159 v61 v555 v62 v152 v63 v156
  have v580 : f 137=true := forceTrue _ (fun opposite => no_blue f m 134 3 (by decide) (by decide) v67 opposite v70 v160 v73 v162 v76 v157 v79 v411 v82 v458 v85 v498 v88 v579 v91)
  have v581 : f 147=false := forceFalse _ (fun opposite => m.free 137 5 (by decide) (by decide) v580 v71 opposite)
  have v583 : f 63=false := forceFalse _ (fun opposite => m.free 63 37 (by decide) (by decide) opposite v50 v580)
  have v586 : f 151=true := forceTrue _ (fun opposite => no_blue f m 146 1 (by decide) (by decide) v73 v581 v74 v162 v75 opposite v76 v376 v77 v157 v78 v161 v79 v401 v80 v411 v81)
  have v587 : f 133=false := forceFalse _ (fun opposite => m.free 133 9 (by decide) (by decide) opposite v71 v586)
  have v588 : f 123=false := forceFalse _ (fun opposite => m.free 123 14 (by decide) (by decide) opposite v580 v586)
  have v591 : f 119=false := forceFalse _ (fun opposite => m.free 119 32 (by decide) (by decide) opposite v586 v412)
  have v595 : f 93=true := forceTrue _ (fun opposite => no_blue f m 58 5 (by decide) (by decide) v29 v583 v34 v142 v39 v154 v44 opposite v49 v147 v54 v148 v59 v588 v64 v587 v69)
  have v597 : f 115=true := forceTrue _ (fun opposite => no_blue f m 112 1 (by decide) (by decide) v56 v148 v57 opposite v58 v155 v59 v591 v60 v159 v61 v588 v62 v152 v63 v156 v64)
  exact m.free 93 22 (by decide) (by decide) v595 v597 v580

theorem bothN9 (f : Nat → Bool) (m : Coloring f) :
    (¬Pinned f pointsN9) ∧ (¬∀ i : Nat, i<139 → f (2*i+1)=decide (138-i∈pointsN9)) :=
  both pointsN9 excludeN9 f m

#print axioms excludeN9
#print axioms bothN9
end Green17Embed12
