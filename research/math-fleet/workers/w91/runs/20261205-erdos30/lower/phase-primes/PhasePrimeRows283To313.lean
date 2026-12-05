import CertifiedPhasePrimeRows

namespace W91.PhaseArchive

open W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

namespace P283

private abbrev Q := QuadraticAlgebra (ZMod 283) (-109) 275
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 174 275),(false,pt 94 100),(true,pt 207 189),(true,pt 274 139),(true,pt 262 218),(false,pt 74 60),(false,pt 220 173),(false,pt 170 262),(true,pt 248 236),(true,pt 101 20),(false,pt 278 274),(true,pt 260 188),(true,pt 95 75),(false,pt 105 97),(false,pt 282 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 174 275),(false,pt 94 100),(true,pt 207 189),(true,pt 274 139),(true,pt 262 218),(false,pt 74 60),(false,pt 220 173),(false,pt 170 262),(true,pt 248 236),(true,pt 101 20),(false,pt 278 274),(true,pt 260 188),(true,pt 95 75),(false,pt 105 97),(false,pt 282 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 23 238),(false,pt 261 125),(true,pt 71 183),(false,pt 63 39),(false,pt 56 104),(false,pt 57 115),(false,pt 213 134),(true,pt 256 124),(false,pt 105 193),(false,pt 48 68),(true,pt 137 96),(false,pt 197 120),(false,pt 239 0),(false,pt 238 0)]⟩,
  ⟨47,1,[(true,pt 0 1),(true,pt 23 238),(false,pt 261 125),(true,pt 71 183),(false,pt 63 39),(true,pt 267 73),(false,pt 111 29),(true,pt 197 231),(false,pt 188 47),(false,pt 21 0),(false,pt 158 0)]⟩,
  ⟨71,1,[(true,pt 0 1),(false,pt 174 275),(false,pt 94 100),(false,pt 179 211),(true,pt 49 158),(true,pt 21 66),(false,pt 228 186),(true,pt 12 264),(false,pt 132 52),(false,pt 28 20),(false,pt 200 184)]⟩]
private def blocks : List (ℕ × (ZMod 283 × ZMod 283)) :=
  [(8,118,154),(8,129,45),(8,41,116),(8,119,130),(8,55,244),(8,201,52),(8,256,212),(8,279,236),(8,121,194),(8,50,19),(8,224,74),(8,242,75),(8,279,28),(8,98,219),(8,76,266),(8,112,67),(8,225,189),(8,65,226),(8,174,135),(8,201,122),(8,27,141),(8,58,259),(8,224,112),(8,53,182),(8,62,89),(8,162,223),(8,207,120),(8,113,156),(8,222,237),(8,34,187),(8,263,214),(8,256,82),(8,17,4),(8,208,30),(8,263,50),(8,178,216),(8,179,128),(8,185,117),(8,70,129),(8,129,100),(8,43,40),(8,6,47),(8,237,220),(8,264,79),(8,250,244),(8,14,231),(8,24,145),(8,82,111),(8,177,31),(8,19,48),(8,228,270),(8,147,25),(8,175,62),(8,259,116),(8,87,259),(8,38,172),(8,78,188),(8,143,172),(8,195,132),(8,214,223),(8,176,130),(8,70,157),(8,94,15),(8,181,219),(8,217,184),(8,125,172),(8,86,85),(8,218,190),(8,155,98),(8,30,233),(8,197,156),(1,156,202)]

theorem interval : 283 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (79519 : ℕ)) := by
  letI : Fact (Nat.Prime 283) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 80088 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 283 (by decide) (ZMod.card 283)
    275 109 187 82 hc (by decide) 569 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P283

namespace P293

private abbrev Q := QuadraticAlgebra (ZMod 293) (-273) 159
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 20 159),(true,pt 278 256),(false,pt 63 203),(false,pt 131 252),(true,pt 17 66),(true,pt 263 3),(true,pt 115 163),(true,pt 246 145),(false,pt 203 279),(true,pt 73 16),(false,pt 194 262),(true,pt 276 40),(true,pt 104 124),(false,pt 138 0),(false,pt 292 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 20 159),(true,pt 278 256),(false,pt 63 203),(false,pt 131 252),(true,pt 17 66),(true,pt 263 3),(true,pt 115 163),(true,pt 246 145),(false,pt 203 279),(true,pt 73 16),(false,pt 194 262),(true,pt 276 40),(true,pt 104 124),(false,pt 138 0),(false,pt 292 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 250 103),(false,pt 139 255),(true,pt 290 257),(true,pt 160 245),(true,pt 119 6),(true,pt 56 266),(true,pt 175 282),(true,pt 130 237),(false,pt 217 28),(false,pt 67 270),(true,pt 290 234),(false,pt 188 63),(false,pt 161 197),(false,pt 160 197)]⟩,
  ⟨7,2,[(true,pt 0 1),(false,pt 20 159),(true,pt 278 256),(true,pt 251 110),(true,pt 151 119),(true,pt 255 32),(true,pt 209 43),(true,pt 158 258),(true,pt 80 290),(false,pt 134 72),(true,pt 100 250),(false,pt 100 9),(false,pt 193 29),(false,pt 157 171)]⟩,
  ⟨73,1,[(true,pt 0 1),(false,pt 20 159),(false,pt 9 219),(true,pt 127 135),(false,pt 22 14),(false,pt 9 136),(true,pt 196 211),(true,pt 21 149),(false,pt 273 0),(false,pt 107 0),(false,pt 22 0)]⟩]
private def blocks : List (ℕ × (ZMod 293 × ZMod 293)) :=
  [(8,239,48),(8,275,208),(8,217,10),(8,231,195),(8,280,285),(8,171,199),(8,103,237),(8,195,247),(8,102,96),(8,145,130),(8,211,219),(8,111,106),(8,233,279),(8,31,159),(8,119,204),(8,99,168),(8,135,93),(8,123,107),(8,189,180),(8,46,251),(8,285,172),(8,237,229),(8,229,70),(8,254,150),(8,65,61),(8,172,82),(8,9,98),(8,178,16),(8,202,154),(8,40,150),(8,101,132),(8,3,175),(8,216,273),(8,168,120),(8,145,32),(8,204,174),(8,205,174),(8,224,8),(8,29,228),(8,65,182),(8,76,9),(8,168,26),(8,222,234),(8,49,12),(8,11,225),(8,246,128),(8,37,177),(8,25,173),(8,6,160),(8,251,94),(8,4,31),(8,141,5),(8,147,123),(8,102,114),(8,230,216),(8,116,63),(8,11,90),(8,48,69),(8,17,175),(8,189,0),(8,75,270),(8,63,267),(8,65,96),(8,28,119),(8,101,283),(8,244,50),(8,119,234),(8,143,116),(8,172,126),(8,54,178),(8,76,123),(8,218,180),(8,11,125),(5,191,2)]

theorem interval : 293 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (85259 : ℕ)) := by
  letI : Fact (Nat.Prime 293) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 85848 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 293 (by decide) (ZMod.card 293)
    159 273 202 10 hc (by decide) 589 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P293

namespace P307

private abbrev Q := QuadraticAlgebra (ZMod 307) (-85) 303
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 222 303),(true,pt 137 24),(true,pt 61 306),(true,pt 272 149),(false,pt 41 234),(false,pt 6 21),(false,pt 5 23),(false,pt 189 263),(false,pt 101 184),(false,pt 128 291),(true,pt 181 61),(false,pt 144 137),(true,pt 66 6),(false,pt 68 34),(false,pt 306 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 222 303),(true,pt 137 24),(true,pt 61 306),(true,pt 272 149),(false,pt 41 234),(false,pt 6 21),(false,pt 5 23),(false,pt 189 263),(false,pt 101 184),(false,pt 128 291),(true,pt 181 61),(false,pt 144 137),(true,pt 66 6),(false,pt 68 34),(false,pt 306 0)]⟩,
  ⟨3,2,[(true,pt 0 1),(true,pt 33 238),(true,pt 199 252),(true,pt 280 98),(false,pt 88 193),(true,pt 44 221),(false,pt 170 302),(true,pt 114 205),(false,pt 229 212),(true,pt 263 93),(true,pt 192 8),(true,pt 100 205),(false,pt 303 305),(false,pt 290 0),(false,pt 289 0)]⟩,
  ⟨7,1,[(true,pt 0 1),(true,pt 33 238),(false,pt 109 41),(true,pt 1 132),(false,pt 236 257),(false,pt 73 170),(true,pt 162 163),(false,pt 76 261),(false,pt 292 201),(true,pt 99 290),(true,pt 6 254),(false,pt 117 101),(false,pt 64 22),(false,pt 103 266)]⟩,
  ⟨11,1,[(true,pt 0 1),(false,pt 222 303),(false,pt 32 2),(false,pt 70 112),(false,pt 266 195),(true,pt 177 147),(false,pt 31 293),(true,pt 121 119),(true,pt 247 217),(true,pt 140 150),(true,pt 277 187),(false,pt 295 255),(false,pt 247 256),(false,pt 178 14)]⟩,
  ⟨17,1,[(true,pt 0 1),(false,pt 222 303),(true,pt 137 24),(false,pt 202 281),(true,pt 288 257),(true,pt 206 163),(false,pt 304 176),(true,pt 14 232),(false,pt 70 267),(true,pt 146 97),(false,pt 103 205),(false,pt 298 0),(false,pt 81 0)]⟩]
private def blocks : List (ℕ × (ZMod 307 × ZMod 307)) :=
  [(8,229,21),(8,269,278),(8,232,24),(8,201,56),(8,80,26),(8,223,63),(8,255,77),(8,72,215),(8,262,176),(8,291,226),(8,246,273),(8,211,141),(8,169,101),(8,117,304),(8,179,169),(8,144,51),(8,135,245),(8,50,6),(8,181,38),(8,41,136),(8,296,45),(8,279,215),(8,16,169),(8,93,233),(8,64,63),(8,177,247),(8,144,45),(8,77,57),(8,108,20),(8,283,98),(8,86,175),(8,139,211),(8,206,259),(8,141,27),(8,0,116),(8,98,53),(8,209,241),(8,177,68),(8,51,167),(8,170,270),(8,81,275),(8,244,187),(8,263,113),(8,59,91),(8,200,116),(8,283,67),(8,298,227),(8,234,181),(8,119,262),(8,220,75),(8,161,155),(8,79,178),(8,292,19),(8,157,231),(8,22,13),(8,233,239),(8,98,138),(8,212,39),(8,174,279),(8,141,238),(8,300,178),(8,105,277),(8,306,280),(8,283,78),(8,302,60),(8,230,53),(8,239,152),(8,291,157),(8,193,260),(8,264,302),(8,114,177),(8,174,292),(8,62,236),(8,72,250),(8,191,147),(8,55,42),(8,265,230),(1,230,194)]

theorem interval : 307 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (93631 : ℕ)) := by
  letI : Fact (Nat.Prime 307) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 94248 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 307 (by decide) (ZMod.card 307)
    303 85 303 95 hc (by decide) 617 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P307

namespace P311

private abbrev Q := QuadraticAlgebra (ZMod 311) (-148) 180
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 163 180),(true,pt 62 176),(true,pt 12 92),(true,pt 26 182),(true,pt 26 308),(false,pt 277 220),(false,pt 286 236),(true,pt 198 137),(true,pt 149 213),(true,pt 35 216),(false,pt 26 28),(true,pt 102 296),(false,pt 118 120),(false,pt 12 145),(false,pt 310 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,4,[(true,pt 0 1),(false,pt 163 180),(true,pt 62 176),(true,pt 12 92),(true,pt 26 182),(true,pt 26 308),(false,pt 277 220),(false,pt 286 236),(true,pt 198 137),(true,pt 149 213),(true,pt 35 216),(false,pt 26 28),(true,pt 102 296),(false,pt 118 120),(false,pt 12 145),(false,pt 310 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 106 219),(true,pt 150 255),(true,pt 223 57),(true,pt 139 149),(false,pt 6 200),(true,pt 99 120),(true,pt 9 148),(true,pt 285 151),(true,pt 14 192),(true,pt 70 11),(false,pt 54 306),(false,pt 149 228),(false,pt 6 209),(false,pt 5 209)]⟩,
  ⟨5,1,[(true,pt 0 1),(false,pt 163 180),(false,pt 243 29),(true,pt 165 119),(false,pt 169 108),(true,pt 259 34),(true,pt 228 52),(true,pt 141 75),(false,pt 24 197),(false,pt 81 64),(true,pt 30 59),(false,pt 106 34),(false,pt 2 76),(false,pt 95 0),(false,pt 6 0)]⟩,
  ⟨13,1,[(true,pt 0 1),(true,pt 106 219),(true,pt 150 255),(false,pt 303 9),(true,pt 42 280),(false,pt 108 259),(false,pt 222 280),(false,pt 45 295),(true,pt 164 106),(false,pt 139 294),(false,pt 185 22),(false,pt 224 94),(false,pt 132 153)]⟩,
  ⟨31,1,[(true,pt 0 1),(true,pt 106 219),(false,pt 76 20),(false,pt 68 89),(false,pt 121 131),(false,pt 133 108),(true,pt 96 178),(true,pt 71 61),(false,pt 138 151),(false,pt 186 226),(false,pt 304 0),(false,pt 49 0)]⟩]
private def blocks : List (ℕ × (ZMod 311 × ZMod 311)) :=
  [(8,240,153),(8,220,272),(8,42,248),(8,256,55),(8,52,269),(8,250,161),(8,239,75),(8,168,155),(8,26,137),(8,180,67),(8,203,42),(8,256,240),(8,79,203),(8,209,183),(8,216,282),(8,76,156),(8,124,4),(8,256,99),(8,87,218),(8,289,178),(8,94,136),(8,210,283),(8,130,218),(8,267,120),(8,283,178),(8,126,79),(8,133,24),(8,26,232),(8,93,176),(8,266,213),(8,261,195),(8,99,27),(8,66,266),(8,213,248),(8,277,280),(8,225,31),(8,104,73),(8,222,34),(8,186,246),(8,66,252),(8,216,137),(8,307,6),(8,257,54),(8,232,4),(8,302,192),(8,229,215),(8,295,237),(8,116,61),(8,205,275),(8,188,307),(8,257,66),(8,185,188),(8,143,27),(8,246,62),(8,52,74),(8,3,281),(8,257,35),(8,125,231),(8,165,220),(8,228,224),(8,291,210),(8,269,231),(8,19,33),(8,210,220),(8,299,185),(8,91,131),(8,116,126),(8,80,235),(8,182,113),(8,64,248),(8,35,264),(8,127,182),(8,113,6),(8,255,77),(8,23,234),(8,153,230),(8,201,56),(8,160,21),(1,21,4)]

theorem interval : 311 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (96095 : ℕ)) := by
  letI : Fact (Nat.Prime 311) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 96720 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 311 (by decide) (ZMod.card 311)
    180 148 224 216 hc (by decide) 625 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P311

namespace P313

private abbrev Q := QuadraticAlgebra (ZMod 313) (-203) 301
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 110 301),(true,pt 288 228),(true,pt 301 49),(true,pt 27 301),(true,pt 308 9),(true,pt 242 82),(true,pt 17 18),(false,pt 247 167),(true,pt 299 7),(false,pt 265 155),(true,pt 37 52),(true,pt 276 46),(false,pt 5 0),(false,pt 25 0),(false,pt 312 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,4,[(true,pt 0 1),(false,pt 110 301),(true,pt 288 228),(true,pt 301 49),(true,pt 27 301),(true,pt 308 9),(true,pt 242 82),(true,pt 17 18),(false,pt 247 167),(true,pt 299 7),(false,pt 265 155),(true,pt 37 52),(true,pt 276 46),(false,pt 5 0),(false,pt 25 0),(false,pt 312 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 245 254),(true,pt 213 307),(true,pt 283 49),(true,pt 47 2),(true,pt 63 30),(true,pt 284 35),(true,pt 140 189),(false,pt 102 181),(false,pt 216 299),(true,pt 289 309),(false,pt 145 0),(false,pt 54 0),(false,pt 99 0),(false,pt 98 0)]⟩,
  ⟨13,1,[(true,pt 0 1),(true,pt 245 254),(true,pt 213 307),(false,pt 188 142),(true,pt 89 19),(false,pt 55 302),(true,pt 148 77),(true,pt 275 175),(true,pt 164 236),(false,pt 189 0),(false,pt 39 0),(false,pt 269 0),(false,pt 58 0)]⟩,
  ⟨157,1,[(true,pt 0 1),(false,pt 110 301),(false,pt 83 14),(true,pt 50 302),(true,pt 41 110),(true,pt 67 227),(false,pt 180 197),(false,pt 144 218),(false,pt 305 182),(false,pt 71 240)]⟩]
private def blocks : List (ℕ × (ZMod 313 × ZMod 313)) :=
  [(8,125,139),(8,309,26),(8,34,140),(8,245,160),(8,23,161),(8,31,5),(8,58,243),(8,301,227),(8,312,33),(8,49,213),(8,195,107),(8,77,122),(8,226,4),(8,29,301),(8,289,17),(8,27,178),(8,45,18),(8,157,174),(8,119,302),(8,18,124),(8,298,162),(8,43,285),(8,261,267),(8,239,97),(8,113,241),(8,52,182),(8,22,285),(8,36,156),(8,42,84),(8,289,237),(8,127,262),(8,240,25),(8,217,144),(8,171,189),(8,162,211),(8,165,145),(8,33,82),(8,25,122),(8,116,221),(8,197,239),(8,69,22),(8,168,78),(8,242,30),(8,9,189),(8,36,249),(8,255,0),(8,94,230),(8,67,292),(8,188,138),(8,73,57),(8,304,206),(8,172,101),(8,88,290),(8,156,271),(8,254,124),(8,99,68),(8,51,133),(8,176,148),(8,201,286),(8,182,18),(8,194,138),(8,182,44),(8,92,165),(8,77,281),(8,156,133),(8,49,77),(8,247,38),(8,241,38),(8,132,51),(8,31,92),(8,126,225),(8,58,69),(8,165,263),(8,172,36),(8,30,66),(8,262,148),(8,94,204),(8,169,265),(5,168,3)]

theorem interval : 313 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (97339 : ℕ)) := by
  letI : Fact (Nat.Prime 313) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 97968 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 313 (by decide) (ZMod.card 313)
    301 203 39 250 hc (by decide) 629 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P313

end W91.PhaseArchive
