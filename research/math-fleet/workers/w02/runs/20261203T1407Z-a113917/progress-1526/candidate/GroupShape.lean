import Mathlib.Data.Nat.Digits.Defs
namespace Shape
private inductive LookupTree
  | empty
  | node (value : ℕ) (left right : LookupTree)

private def LookupTree.contains : LookupTree → ℕ → Bool
  | .empty, _ => false
  | .node v l r, x => if x = v then true else if x < v then l.contains x else r.contains x

private def LookupTree.all (predicate : ℕ → Bool) : LookupTree → Bool
  | .empty => true
  | .node v l r => predicate v && (l.all predicate && r.all predicate)

private theorem LookupTree.node_all {P : ℕ → Bool} {v : ℕ} {l r : LookupTree}
    (hv : P v = true) (hl : l.all P = true) (hr : r.all P = true) :
    (LookupTree.node v l r).all P = true := by simp [LookupTree.all, hv, hl, hr]



private def part0 : LookupTree := .node 0 .empty .empty
private def part1 : LookupTree := .node 1 .empty .empty
private def part2 : LookupTree := .node 2 .empty .empty
private def part3 : LookupTree := .node 3 .empty .empty
private def part4 : LookupTree := .node 4 .empty .empty
private def part5 : LookupTree := .node 5 .empty .empty
private def part6 : LookupTree := .node 6 .empty .empty
private def part7 : LookupTree := .node 7 .empty .empty
private def part8 : LookupTree := .node 8 .empty .empty
private def part9 : LookupTree := .node 9 .empty .empty
private def part10 : LookupTree := .node 10 .empty .empty
private def part11 : LookupTree := .node 11 .empty .empty
private def part12 : LookupTree := .node 12 .empty .empty
private def part13 : LookupTree := .node 13 .empty .empty
private def part14 : LookupTree := .node 14 .empty .empty
private def part15 : LookupTree := .node 15 .empty .empty
private def part16 : LookupTree := .node 16 .empty .empty
private def part17 : LookupTree := .node 17 .empty .empty
private def part18 : LookupTree := .node 18 .empty .empty
private def part19 : LookupTree := .node 19 .empty .empty
private def part20 : LookupTree := .node 20 .empty .empty
private def part21 : LookupTree := .node 21 .empty .empty
private def part22 : LookupTree := .node 22 .empty .empty
private def part23 : LookupTree := .node 23 .empty .empty
private def part24 : LookupTree := .node 24 .empty .empty
private def part25 : LookupTree := .node 25 .empty .empty
private def part26 : LookupTree := .node 26 .empty .empty
private def part27 : LookupTree := .node 27 .empty .empty
private def part28 : LookupTree := .node 28 .empty .empty
private def part29 : LookupTree := .node 29 .empty .empty
private def part30 : LookupTree := .node 30 .empty .empty
private def part31 : LookupTree := .node 31 .empty .empty
private def part32 : LookupTree := .node 32 .empty .empty
private def part33 : LookupTree := .node 33 .empty .empty
private def part34 : LookupTree := .node 34 .empty .empty
private def part35 : LookupTree := .node 35 .empty .empty
private def part36 : LookupTree := .node 36 .empty .empty
private def part37 : LookupTree := .node 37 .empty .empty
private def part38 : LookupTree := .node 38 .empty .empty
private def part39 : LookupTree := .node 39 .empty .empty
private def part40 : LookupTree := .node 40 .empty .empty
private def part41 : LookupTree := .node 41 .empty .empty
private def part42 : LookupTree := .node 42 .empty .empty
private def part43 : LookupTree := .node 43 .empty .empty
private def part44 : LookupTree := .node 44 .empty .empty
private def part45 : LookupTree := .node 45 .empty .empty
private def part46 : LookupTree := .node 46 .empty .empty
private def part47 : LookupTree := .node 47 .empty .empty
private def part48 : LookupTree := .node 48 .empty .empty
private def part49 : LookupTree := .node 49 .empty .empty
private def part50 : LookupTree := .node 50 .empty .empty
private def part51 : LookupTree := .node 51 .empty .empty
private def part52 : LookupTree := .node 52 .empty .empty
private def part53 : LookupTree := .node 53 .empty .empty
private def part54 : LookupTree := .node 54 .empty .empty
private def part55 : LookupTree := .node 55 .empty .empty
private def part56 : LookupTree := .node 56 .empty .empty
private def part57 : LookupTree := .node 57 .empty .empty
private def part58 : LookupTree := .node 58 .empty .empty
private def part59 : LookupTree := .node 59 .empty .empty
private def part60 : LookupTree := .node 60 .empty .empty
private def part61 : LookupTree := .node 61 .empty .empty
private def part62 : LookupTree := .node 62 .empty .empty
private def part63 : LookupTree := .node 63 .empty .empty
private def part64 : LookupTree := .node 64 .empty .empty
private def part65 : LookupTree := .node 65 .empty .empty
private def part66 : LookupTree := .node 66 .empty .empty
private def part67 : LookupTree := .node 67 .empty .empty
private def part68 : LookupTree := .node 68 .empty .empty
private def part69 : LookupTree := .node 69 .empty .empty
private def part70 : LookupTree := .node 70 .empty .empty
private def part71 : LookupTree := .node 71 .empty .empty
private def part72 : LookupTree := .node 72 .empty .empty
private def part73 : LookupTree := .node 73 .empty .empty
private def part74 : LookupTree := .node 74 .empty .empty
private def part75 : LookupTree := .node 75 .empty .empty
private def part76 : LookupTree := .node 76 .empty .empty
private def part77 : LookupTree := .node 77 .empty .empty
private def part78 : LookupTree := .node 78 .empty .empty
private def part79 : LookupTree := .node 79 .empty .empty
private def part80 : LookupTree := .node 80 .empty .empty
private def part81 : LookupTree := .node 81 .empty .empty
private def part82 : LookupTree := .node 82 .empty .empty
private def part83 : LookupTree := .node 83 .empty .empty
private def part84 : LookupTree := .node 84 .empty .empty
private def part85 : LookupTree := .node 85 .empty .empty
private def part86 : LookupTree := .node 86 .empty .empty
private def part87 : LookupTree := .node 87 .empty .empty
private def part88 : LookupTree := .node 88 .empty .empty
private def part89 : LookupTree := .node 89 .empty .empty
private def part90 : LookupTree := .node 90 .empty .empty
private def part91 : LookupTree := .node 91 .empty .empty
private def part92 : LookupTree := .node 92 .empty .empty
private def part93 : LookupTree := .node 93 .empty .empty
private def part94 : LookupTree := .node 94 .empty .empty
private def part95 : LookupTree := .node 95 .empty .empty
private def part96 : LookupTree := .node 96 .empty .empty
private def part97 : LookupTree := .node 97 .empty .empty
private def part98 : LookupTree := .node 98 .empty .empty
private def part99 : LookupTree := .node 99 .empty .empty
private def part100 : LookupTree := .node 100 .empty .empty
private def part101 : LookupTree := .node 101 .empty .empty
private def part102 : LookupTree := .node 102 .empty .empty
private def part103 : LookupTree := .node 103 .empty .empty
private def part104 : LookupTree := .node 104 .empty .empty
private def part105 : LookupTree := .node 105 .empty .empty
private def part106 : LookupTree := .node 106 .empty .empty
private def part107 : LookupTree := .node 107 .empty .empty
private def part108 : LookupTree := .node 108 .empty .empty
private def part109 : LookupTree := .node 109 .empty .empty
private def part110 : LookupTree := .node 110 .empty .empty
private def part111 : LookupTree := .node 111 .empty .empty
private def part112 : LookupTree := .node 112 .empty .empty
private def part113 : LookupTree := .node 113 .empty .empty
private def part114 : LookupTree := .node 114 .empty .empty
private def part115 : LookupTree := .node 115 .empty .empty
private def part116 : LookupTree := .node 116 .empty .empty
private def part117 : LookupTree := .node 117 .empty .empty
private def part118 : LookupTree := .node 118 .empty .empty
private def part119 : LookupTree := .node 119 .empty .empty
private def part120 : LookupTree := .node 120 .empty .empty
private def part121 : LookupTree := .node 121 .empty .empty
private def part122 : LookupTree := .node 122 .empty .empty
private def part123 : LookupTree := .node 123 .empty .empty
private def part124 : LookupTree := .node 124 .empty .empty
private def part125 : LookupTree := .node 125 .empty .empty
private def part126 : LookupTree := .node 126 .empty .empty
private def part127 : LookupTree := .node 127 .empty .empty
private def part128 : LookupTree := .node 128 .empty .empty
private def part129 : LookupTree := .node 129 .empty .empty
private def part130 : LookupTree := .node 130 .empty .empty
private def part131 : LookupTree := .node 131 .empty .empty
private def part132 : LookupTree := .node 132 .empty .empty
private def part133 : LookupTree := .node 133 .empty .empty
private def part134 : LookupTree := .node 134 .empty .empty
private def part135 : LookupTree := .node 135 .empty .empty
private def part136 : LookupTree := .node 136 .empty .empty
private def part137 : LookupTree := .node 137 .empty .empty
private def part138 : LookupTree := .node 138 .empty .empty
private def part139 : LookupTree := .node 139 .empty .empty
private def part140 : LookupTree := .node 140 .empty .empty
private def part141 : LookupTree := .node 141 .empty .empty
private def part142 : LookupTree := .node 142 .empty .empty
private def part143 : LookupTree := .node 143 .empty .empty
private def part144 : LookupTree := .node 144 .empty .empty
private def part145 : LookupTree := .node 145 .empty .empty
private def part146 : LookupTree := .node 146 .empty .empty
private def part147 : LookupTree := .node 147 .empty .empty
private def part148 : LookupTree := .node 148 .empty .empty
private def part149 : LookupTree := .node 149 .empty .empty
private def part150 : LookupTree := .node 150 .empty .empty
private def part151 : LookupTree := .node 151 .empty .empty
private def part152 : LookupTree := .node 152 .empty .empty
private def part153 : LookupTree := .node 153 .empty .empty
private def part154 : LookupTree := .node 154 .empty .empty
private def part155 : LookupTree := .node 155 .empty .empty
private def part156 : LookupTree := .node 156 .empty .empty
private def part157 : LookupTree := .node 157 .empty .empty
private def part158 : LookupTree := .node 158 .empty .empty
private def part159 : LookupTree := .node 159 .empty .empty
private def part160 : LookupTree := .node 160 .empty .empty
private def part161 : LookupTree := .node 161 .empty .empty
private def part162 : LookupTree := .node 162 .empty .empty
private def part163 : LookupTree := .node 163 .empty .empty
private def part164 : LookupTree := .node 164 .empty .empty
private def part165 : LookupTree := .node 165 .empty .empty
private def part166 : LookupTree := .node 166 .empty .empty
private def part167 : LookupTree := .node 167 .empty .empty
private def part168 : LookupTree := .node 168 .empty .empty
private def part169 : LookupTree := .node 169 .empty .empty
private def part170 : LookupTree := .node 170 .empty .empty
private def part171 : LookupTree := .node 171 .empty .empty
private def part172 : LookupTree := .node 172 .empty .empty
private def part173 : LookupTree := .node 173 .empty .empty
private def part174 : LookupTree := .node 174 .empty .empty
private def part175 : LookupTree := .node 175 .empty .empty
private def part176 : LookupTree := .node 176 .empty .empty
private def part177 : LookupTree := .node 177 .empty .empty
private def part178 : LookupTree := .node 178 .empty .empty
private def part179 : LookupTree := .node 179 .empty .empty
private def part180 : LookupTree := .node 180 .empty .empty
private def part181 : LookupTree := .node 181 .empty .empty
private def part182 : LookupTree := .node 182 .empty .empty
private def part183 : LookupTree := .node 183 .empty .empty
private def part184 : LookupTree := .node 184 .empty .empty
private def part185 : LookupTree := .node 185 .empty .empty
private def part186 : LookupTree := .node 186 .empty .empty
private def part187 : LookupTree := .node 187 .empty .empty
private def part188 : LookupTree := .node 188 .empty .empty
private def part189 : LookupTree := .node 189 .empty .empty
private def part190 : LookupTree := .node 190 .empty .empty
private def part191 : LookupTree := .node 191 .empty .empty
private def part192 : LookupTree := .node 192 .empty .empty
private def part193 : LookupTree := .node 193 .empty .empty
private def part194 : LookupTree := .node 194 .empty .empty
private def part195 : LookupTree := .node 195 .empty .empty
private def part196 : LookupTree := .node 196 .empty .empty
private def part197 : LookupTree := .node 197 .empty .empty
private def part198 : LookupTree := .node 198 .empty .empty
private def part199 : LookupTree := .node 199 .empty .empty
private def part200 : LookupTree := .node 200 .empty .empty
private def part201 : LookupTree := .node 201 .empty .empty
private def part202 : LookupTree := .node 202 .empty .empty
private def part203 : LookupTree := .node 203 .empty .empty
private def part204 : LookupTree := .node 204 .empty .empty
private def part205 : LookupTree := .node 205 .empty .empty
private def part206 : LookupTree := .node 206 .empty .empty
private def part207 : LookupTree := .node 207 .empty .empty
private def part208 : LookupTree := .node 208 .empty .empty
private def part209 : LookupTree := .node 209 .empty .empty
private def part210 : LookupTree := .node 210 .empty .empty
private def part211 : LookupTree := .node 211 .empty .empty
private def part212 : LookupTree := .node 212 .empty .empty
private def part213 : LookupTree := .node 213 .empty .empty
private def part214 : LookupTree := .node 214 .empty .empty
private def part215 : LookupTree := .node 215 .empty .empty
private def part216 : LookupTree := .node 216 .empty .empty
private def part217 : LookupTree := .node 217 .empty .empty
private def part218 : LookupTree := .node 218 .empty .empty
private def part219 : LookupTree := .node 219 .empty .empty
private def part220 : LookupTree := .node 220 .empty .empty
private def part221 : LookupTree := .node 221 .empty .empty
private def part222 : LookupTree := .node 222 .empty .empty
private def part223 : LookupTree := .node 223 .empty .empty
private def part224 : LookupTree := .node 224 .empty .empty
private def part225 : LookupTree := .node 225 .empty .empty
private def part226 : LookupTree := .node 226 .empty .empty
private def part227 : LookupTree := .node 227 .empty .empty
private def part228 : LookupTree := .node 228 .empty .empty
private def part229 : LookupTree := .node 229 .empty .empty
private def part230 : LookupTree := .node 230 .empty .empty
private def part231 : LookupTree := .node 231 .empty .empty
private def part232 : LookupTree := .node 232 .empty .empty
private def part233 : LookupTree := .node 233 .empty .empty
private def part234 : LookupTree := .node 234 .empty .empty
private def part235 : LookupTree := .node 235 .empty .empty
private def part236 : LookupTree := .node 236 .empty .empty
private def part237 : LookupTree := .node 237 .empty .empty
private def part238 : LookupTree := .node 238 .empty .empty
private def part239 : LookupTree := .node 239 .empty .empty
private def part240 : LookupTree := .node 240 .empty .empty
private def part241 : LookupTree := .node 241 .empty .empty
private def part242 : LookupTree := .node 242 .empty .empty
private def part243 : LookupTree := .node 243 .empty .empty
private def part244 : LookupTree := .node 244 .empty .empty
private def part245 : LookupTree := .node 245 .empty .empty
private def part246 : LookupTree := .node 246 .empty .empty
private def part247 : LookupTree := .node 247 .empty .empty
private def part248 : LookupTree := .node 248 .empty .empty
private def part249 : LookupTree := .node 249 .empty .empty
private def part250 : LookupTree := .node 250 .empty .empty
private def part251 : LookupTree := .node 251 .empty .empty
private def part252 : LookupTree := .node 252 .empty .empty
private def part253 : LookupTree := .node 253 .empty .empty
private def part254 : LookupTree := .node 254 .empty .empty
private def part255 : LookupTree := .node 255 .empty .empty
private def group0 : LookupTree :=
  (.node 13917 (.node 4677 (.node 2119 (.node 921 (.node 421 (.node 191 part0 part1) (.node 692 part2 part3)) (.node 1607 (.node 1150 part4 part5) (.node 1861 part6 part7))) (.node 3379 (.node 2871 (.node 2372 part8 part9) (.node 3124 part10 part11)) (.node 4173 (.node 3643 part12 part13) (.node 4438 part14 part15)))) (.node 7322 (.node 6029 (.node 5447 (.node 4939 part16 part17) (.node 5755 part18 part19)) (.node 6800 (.node 6335 part20 part21) (.node 7063 part22 part23))) (.node 11063 (.node 9484 (.node 7607 part24 part25) (.node 10243 part26 part27)) (.node 12376 (.node 11499 part28 part29) (.node 13311 part30 part31))))) (.node 30292 (.node 21913 (.node 18512 (.node 15419 (.node 14839 part32 part33) (.node 17565 part34 part35)) (.node 20138 (.node 19185 part36 part37) (.node 20707 part38 part39))) (.node 26912 (.node 25155 (.node 23002 part40 part41) (.node 25857 part42 part43)) (.node 28787 (.node 27817 part44 part45) (.node 29431 part46 part47)))) (.node 40651 (.node 35709 (.node 33451 (.node 30976 part48 part49) (.node 34729 part50 part51)) (.node 37463 (.node 36665 part52 part53) (.node 38317 part54 part55))) (.node 43947 (.node 42317 (.node 41372 part56 part57) (.node 43279 part58 part59)) (.node 45703 (.node 44840 part60 part61) (.node 46418 part62 part63))))))

private def group1 : LookupTree :=
  (.node 252374 (.node 150928 (.node 93292 (.node 76345 (.node 67282 (.node 64088 part64 part65) (.node 69974 part66 part67)) (.node 84847 (.node 81193 part68 part69) (.node 90171 part70 part71))) (.node 120473 (.node 111445 (.node 106574 part72 part73) (.node 115819 part74 part75)) (.node 130369 (.node 124036 part76 part77) (.node 137155 part78 part79)))) (.node 198573 (.node 170401 (.node 161452 (.node 155356 part80 part81) (.node 166657 part82 part83)) (.node 180783 (.node 175561 part84 part85) (.node 184977 part86 part87))) (.node 225025 (.node 213320 (.node 205846 part88 part89) (.node 220018 part90 part91)) (.node 243412 (.node 230455 part92 part93) (.node 247190 part94 part95))))) (.node 697975 (.node 401111 (.node 270770 (.node 261745 (.node 256151 part96 part97) (.node 267514 part98 part99)) (.node 339865 (.node 276044 part100 part101) (.node 363944 part102 part103))) (.node 533137 (.node 463583 (.node 419103 part104 part105) (.node 493681 part106 part107)) (.node 639767 (.node 558946 part108 part109) (.node 668204 part110 part111)))) (.node 1046284 (.node 904946 (.node 777290 (.node 735580 part112 part113) (.node 823697 part114 part115)) (.node 977599 (.node 943391 part116 part117) (.node 1010765 part118 part119))) (.node 1255168 (.node 1108576 (.node 1073001 part120 part121) (.node 1200697 part122 part123)) (.node 1326977 (.node 1295719 part124 part125) (.node 1373063 part126 part127))))))

private def group2 : LookupTree :=
  (.node 9717760 (.node 4432155 (.node 2393227 (.node 1597255 (.node 1522150 (.node 1484270 part128 part129) (.node 1558561 part130 part131)) (.node 1659794 (.node 1625089 part132 part133) (.node 2087727 part134 part135))) (.node 3286969 (.node 2861200 (.node 2514790 part136 part137) (.node 3020302 part138 part139)) (.node 4027009 (.node 3759137 part140 part141) (.node 4266779 part142 part143)))) (.node 7215655 (.node 5826513 (.node 5031049 (.node 4833265 part144 part145) (.node 5540740 part146 part147)) (.node 6379979 (.node 6108747 part148 part149) (.node 6637875 part150 part151))) (.node 8763463 (.node 7922347 (.node 7671411 part152 part153) (.node 8251933 part154 part155)) (.node 9232603 (.node 8953360 part156 part157) (.node 9484624 part158 part159))))) (.node 39462526 (.node 23304448 (.node 15050369 (.node 12596429 (.node 9958167 part160 part161) (.node 14180751 part162 part163)) (.node 18952192 (.node 17413436 part164 part165) (.node 20048319 part166 part167))) (.node 32272228 (.node 26445220 (.node 24620959 part168 part169) (.node 28348480 part170 part171)) (.node 35914439 (.node 34219108 part172 part173) (.node 37614949 part174 part175)))) (.node 58496209 (.node 50176964 (.node 46408768 (.node 43576157 part176 part177) (.node 48521905 part178 part179)) (.node 55250955 (.node 53411344 part180 part181) (.node 56957209 part182 part183))) (.node 108254312 (.node 85235716 (.node 60122169 part184 part185) (.node 95539777 part186 part187)) (.node 143130989 (.node 119240843 part188 part189) (.node 154869760 part190 part191))))))

private def group3 : LookupTree :=
  (.node 10724966063 (.node 1026175312 (.node 331780153 (.node 239197156 (.node 214010257 (.node 198044687 part192 part193) (.node 227225476 part194 part195)) (.node 289979833 (.node 268519247 part196 part197) (.node 317089249 part198 part199))) (.node 589915403 (.node 360672169 (.node 348730101 part200 part201) (.node 506573185 part202 part203)) (.node 835184462 (.node 694073926 part204 part205) (.node 922841777 part206 part207)))) (.node 2094305281 (.node 1647084544 (.node 1314434842 (.node 1198821376 part208 part209) (.node 1427620979 part210 part211)) (.node 1886973889 (.node 1733359381 part212 part213) (.node 1993279795 part214 part215))) (.node 5618677838 (.node 3520128874 (.node 2174759563 part216 part217) (.node 4349991037 part218 part219)) (.node 7970606851 (.node 7037196544 part220 part221) (.node 9277019199 part222 part223))))) (.node 645204136516 (.node 59281049529 (.node 26019948249 (.node 12953700673 (.node 11931355991 part224 part225) (.node 19513488643 part226 part227)) (.node 43398817617 (.node 33571817629 part228 part229) (.node 49317301921 part230 part231))) (.node 149565507169 (.node 73383656233 (.node 64842038881 part232 part233) (.node 97374741278 part234 part235)) (.node 330097378581 (.node 226382795521 part236 part237) (.node 423958556641 part238 part239)))) (.node 33261794771626 (.node 2603287876112 (.node 1645563012025 (.node 1070517648049 part240 part241) (.node 2168043802624 part242 part243)) (.node 10613077612331 (.node 5452756507636 part244 part245) (.node 15652992979069 part246 part247))) (.node 1414040687498169 (.node 95153258666497 (.node 63233090287801 part248 part249) (.node 361054836082249 part250 part251)) (.node 77654605976505495 (.node 5161664229110119 part252 part253) (.node 4176803405955585464 part254 part255))))))

private def tree : LookupTree :=
  (.node 1397817 (.node 58795 group0 group1) (.node 168484225 group2 group3))

private def passes (x : ℕ) : Bool := decide (x % 2 < 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem group0_checked : group0.all passes = true :=
  (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem group1_checked : group1.all passes = true :=
  (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem group2_checked : group2.all passes = true :=
  (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem group3_checked : group3.all passes = true :=
  (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel))) (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)) (LookupTree.node_all (by decide +kernel) (by decide +kernel) (by decide +kernel)))))))

private theorem all_checked : tree.all passes = true :=
  (LookupTree.node_all (by decide +kernel) (LookupTree.node_all (by decide +kernel) group0_checked group1_checked) (LookupTree.node_all (by decide +kernel) group2_checked group3_checked))

end Shape
