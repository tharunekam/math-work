import CertifiedPhasePrimeRows

namespace W91.PhaseArchive

open W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

namespace P251

private abbrev Q := QuadraticAlgebra (ZMod 251) (-55) 37
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 224 59),(true,pt 170 125),(true,pt 119 223),(false,pt 157 5),(true,pt 72 129),(true,pt 124 145),(false,pt 47 143),(false,pt 237 238),(false,pt 188 91),(false,pt 63 6),(true,pt 118 180),(true,pt 94 101),(false,pt 232 96),(false,pt 250 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(true,pt 224 59),(true,pt 170 125),(true,pt 119 223),(false,pt 157 5),(true,pt 72 129),(true,pt 124 145),(false,pt 47 143),(false,pt 237 238),(false,pt 188 91),(false,pt 63 6),(true,pt 118 180),(true,pt 94 101),(false,pt 232 96),(false,pt 250 0)]⟩,
  ⟨3,2,[(true,pt 0 1),(false,pt 196 37),(true,pt 143 223),(false,pt 170 167),(false,pt 1 86),(true,pt 182 216),(false,pt 136 206),(false,pt 242 186),(false,pt 132 118),(false,pt 86 164),(false,pt 231 33),(true,pt 25 249),(false,pt 154 48),(false,pt 157 134),(false,pt 156 134)]⟩,
  ⟨5,3,[(true,pt 0 1),(true,pt 224 59),(false,pt 34 111),(false,pt 197 79),(false,pt 17 250),(true,pt 86 94),(false,pt 73 234),(false,pt 227 179),(true,pt 17 74),(true,pt 159 56),(true,pt 128 239),(false,pt 181 248),(false,pt 138 0),(false,pt 219 0)]⟩,
  ⟨7,1,[(true,pt 0 1),(false,pt 196 37),(false,pt 18 148),(false,pt 153 26),(true,pt 235 241),(true,pt 31 175),(false,pt 43 168),(false,pt 207 18),(true,pt 60 94),(false,pt 42 115),(true,pt 165 170),(false,pt 200 167),(false,pt 57 66),(false,pt 111 24)]⟩]
private def blocks : List (ℕ × (ZMod 251 × ZMod 251)) :=
  [(8,144,47),(8,162,97),(8,200,238),(8,142,203),(8,147,193),(8,150,216),(8,203,236),(8,47,209),(8,75,165),(8,203,170),(8,88,162),(8,106,72),(8,18,235),(8,79,94),(8,224,123),(8,71,55),(8,245,206),(8,171,71),(8,148,44),(8,194,68),(8,75,204),(8,213,232),(8,218,23),(8,67,45),(8,126,47),(8,169,235),(8,90,24),(8,87,217),(8,128,77),(8,0,203),(8,7,194),(8,91,229),(8,48,207),(8,176,19),(8,63,174),(8,107,6),(8,212,13),(8,144,236),(8,56,243),(8,77,105),(8,204,188),(8,207,228),(8,200,127),(8,17,181),(8,28,48),(8,10,177),(8,108,76),(8,177,78),(8,244,22),(8,3,153),(8,170,143),(8,110,179),(8,149,117),(8,237,215),(8,185,211),(8,157,82),(8,49,201),(8,173,182),(8,77,218),(8,130,181),(8,249,102),(8,87,126),(8,21,16),(1,16,190)]

theorem interval : 251 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (62495 : ℕ)) := by
  letI : Fact (Nat.Prime 251) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 63000 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 251 (by decide) (ZMod.card 251)
    37 55 214 175 hc (by decide) 505 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P251

namespace P257

private abbrev Q := QuadraticAlgebra (ZMod 257) (-214) 90
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 43 90),(false,pt 115 178),(false,pt 173 222),(false,pt 107 223),(false,pt 248 132),(false,pt 158 140),(true,pt 255 80),(false,pt 214 0),(false,pt 50 0),(false,pt 187 0),(false,pt 17 0),(false,pt 32 0),(false,pt 253 0),(false,pt 16 0),(false,pt 256 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,9,[(true,pt 0 1),(false,pt 43 90),(false,pt 115 178),(false,pt 173 222),(false,pt 107 223),(false,pt 248 132),(false,pt 158 140),(true,pt 255 80),(false,pt 214 0),(false,pt 50 0),(false,pt 187 0),(false,pt 17 0),(false,pt 32 0),(false,pt 253 0),(false,pt 16 0),(false,pt 256 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 43 90),(true,pt 201 201),(false,pt 232 158),(true,pt 65 222),(true,pt 55 248),(false,pt 83 132),(false,pt 27 13),(false,pt 29 235),(false,pt 65 136),(false,pt 26 255),(false,pt 77 256),(false,pt 61 193),(false,pt 206 4),(false,pt 205 4)]⟩,
  ⟨43,1,[(true,pt 0 1),(true,pt 15 176),(false,pt 162 44),(false,pt 10 115),(false,pt 34 70),(false,pt 88 122),(false,pt 116 217),(false,pt 16 52),(false,pt 107 103),(false,pt 153 252),(false,pt 69 206)]⟩]
private def blocks : List (ℕ × (ZMod 257 × ZMod 257)) :=
  [(8,230,98),(8,123,235),(8,204,141),(8,31,19),(8,72,96),(8,101,86),(8,71,89),(8,173,71),(8,202,120),(8,163,11),(8,58,12),(8,105,89),(8,144,44),(8,242,13),(8,34,65),(8,9,246),(8,143,184),(8,52,50),(8,50,78),(8,9,173),(8,128,83),(8,221,253),(8,80,39),(8,139,194),(8,38,201),(8,53,40),(8,59,73),(8,199,228),(8,233,148),(8,177,42),(8,110,249),(8,35,130),(8,220,42),(8,96,41),(8,10,229),(8,140,201),(8,223,216),(8,179,9),(8,69,133),(8,86,79),(8,34,70),(8,91,10),(8,230,68),(8,145,109),(8,196,66),(8,244,179),(8,224,168),(8,233,50),(8,9,93),(8,101,4),(8,114,53),(8,134,123),(8,116,129),(8,133,105),(8,59,222),(8,124,237),(8,50,135),(8,70,104),(8,246,97),(8,99,206),(8,151,5),(8,248,211),(8,53,142),(8,87,193),(5,254,227)]

theorem interval : 257 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (65531 : ℕ)) := by
  letI : Fact (Nat.Prime 257) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 66048 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 257 (by decide) (ZMod.card 257)
    90 214 183 149 hc (by decide) 517 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P257

namespace P263

private abbrev Q := QuadraticAlgebra (ZMod 263) (-174) 75
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 89 75),(false,pt 167 223),(false,pt 128 125),(false,pt 222 124),(true,pt 133 98),(true,pt 53 228),(true,pt 80 88),(false,pt 244 237),(false,pt 35 140),(false,pt 94 162),(true,pt 29 26),(true,pt 91 45),(false,pt 198 161),(false,pt 213 89),(false,pt 262 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,4,[(true,pt 0 1),(false,pt 89 75),(false,pt 167 223),(false,pt 128 125),(false,pt 222 124),(true,pt 133 98),(true,pt 53 228),(true,pt 80 88),(false,pt 244 237),(false,pt 35 140),(false,pt 94 162),(true,pt 29 26),(true,pt 91 45),(false,pt 198 161),(false,pt 213 89),(false,pt 262 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 89 75),(true,pt 122 60),(true,pt 11 249),(false,pt 207 190),(true,pt 5 156),(false,pt 124 225),(false,pt 31 251),(false,pt 101 62),(false,pt 160 215),(true,pt 46 94),(false,pt 46 172),(false,pt 95 176),(false,pt 181 160),(false,pt 180 160)]⟩,
  ⟨11,1,[(true,pt 0 1),(true,pt 100 191),(false,pt 80 151),(false,pt 69 13),(false,pt 77 4),(true,pt 142 218),(false,pt 246 231),(false,pt 164 40),(true,pt 56 181),(false,pt 91 150),(false,pt 146 40),(false,pt 130 180),(false,pt 136 129)]⟩,
  ⟨131,1,[(true,pt 0 1),(false,pt 89 75),(false,pt 167 223),(false,pt 128 125),(false,pt 222 124),(true,pt 133 98),(false,pt 74 237),(false,pt 153 38),(false,pt 174 0),(false,pt 31 0)]⟩]
private def blocks : List (ℕ × (ZMod 263 × ZMod 263)) :=
  [(8,151,21),(8,124,40),(8,95,150),(8,139,131),(8,240,49),(8,25,161),(8,181,246),(8,3,28),(8,202,165),(8,193,167),(8,80,52),(8,171,250),(8,12,167),(8,56,218),(8,228,219),(8,14,166),(8,187,78),(8,22,145),(8,164,238),(8,246,246),(8,170,166),(8,167,41),(8,201,163),(8,78,18),(8,136,217),(8,86,192),(8,29,101),(8,31,40),(8,26,167),(8,7,9),(8,180,79),(8,40,153),(8,49,99),(8,237,235),(8,10,122),(8,224,63),(8,253,176),(8,206,110),(8,142,136),(8,197,198),(8,259,138),(8,169,43),(8,181,128),(8,244,106),(8,35,105),(8,247,128),(8,13,60),(8,222,234),(8,69,217),(8,189,159),(8,146,245),(8,132,121),(8,198,198),(8,124,217),(8,128,33),(8,258,221),(8,159,239),(8,257,149),(8,236,7),(8,49,216),(8,134,122),(8,53,128),(8,166,251),(8,23,70),(8,122,59),(8,110,131),(1,131,153)]

theorem interval : 263 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (68639 : ℕ)) := by
  letI : Fact (Nat.Prime 263) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 69168 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 263 (by decide) (ZMod.card 263)
    75 174 29 123 hc (by decide) 529 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P263

namespace P269

private abbrev Q := QuadraticAlgebra (ZMod 269) (-123) 172
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 146 172),(false,pt 265 234),(false,pt 250 84),(true,pt 117 169),(true,pt 61 72),(false,pt 122 89),(true,pt 204 29),(false,pt 43 195),(true,pt 225 178),(false,pt 193 184),(true,pt 248 218),(false,pt 90 15),(true,pt 239 163),(false,pt 187 0),(false,pt 268 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 146 172),(false,pt 265 234),(false,pt 250 84),(true,pt 117 169),(true,pt 61 72),(false,pt 122 89),(true,pt 204 29),(false,pt 43 195),(true,pt 225 178),(false,pt 193 184),(true,pt 248 218),(false,pt 90 15),(true,pt 239 163),(false,pt 187 0),(false,pt 268 0)]⟩,
  ⟨3,3,[(true,pt 0 1),(false,pt 146 172),(true,pt 1 163),(true,pt 11 49),(true,pt 6 86),(true,pt 24 59),(false,pt 123 80),(false,pt 228 95),(false,pt 155 181),(true,pt 168 181),(true,pt 218 87),(true,pt 187 227),(false,pt 110 139),(false,pt 127 169),(false,pt 126 169)]⟩,
  ⟨5,1,[(true,pt 0 1),(true,pt 95 140),(true,pt 29 127),(false,pt 42 94),(false,pt 82 37),(false,pt 6 243),(true,pt 107 124),(false,pt 242 38),(false,pt 119 181),(false,pt 190 187),(true,pt 142 219),(false,pt 225 195),(false,pt 81 159),(false,pt 182 150)]⟩,
  ⟨67,1,[(true,pt 0 1),(false,pt 146 172),(false,pt 265 234),(false,pt 250 84),(false,pt 267 209),(true,pt 171 21),(true,pt 210 115),(true,pt 110 30),(false,pt 123 0),(false,pt 65 0),(false,pt 190 0)]⟩]
private def blocks : List (ℕ × (ZMod 269 × ZMod 269)) :=
  [(8,25,85),(8,209,34),(8,230,74),(8,232,71),(8,211,142),(8,118,138),(8,204,265),(8,92,6),(8,101,58),(8,263,211),(8,84,99),(8,264,256),(8,79,197),(8,252,177),(8,127,34),(8,174,217),(8,127,161),(8,82,3),(8,39,104),(8,194,148),(8,138,81),(8,147,97),(8,244,245),(8,73,236),(8,145,13),(8,220,5),(8,6,63),(8,67,223),(8,243,51),(8,205,65),(8,220,197),(8,263,0),(8,114,122),(8,12,105),(8,253,62),(8,132,50),(8,78,267),(8,233,222),(8,233,180),(8,202,219),(8,32,115),(8,175,120),(8,30,45),(8,251,136),(8,199,86),(8,215,165),(8,91,157),(8,161,47),(8,82,58),(8,86,149),(8,122,28),(8,34,4),(8,228,176),(8,230,81),(8,13,199),(8,60,249),(8,139,182),(8,4,143),(8,100,215),(8,20,156),(8,81,153),(8,15,190),(8,73,95),(8,137,240),(8,72,117),(8,121,99),(8,99,221),(5,76,131)]

theorem interval : 269 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (71819 : ℕ)) := by
  letI : Fact (Nat.Prime 269) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 72360 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 269 (by decide) (ZMod.card 269)
    172 123 57 26 hc (by decide) 541 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P269

namespace P271

private abbrev Q := QuadraticAlgebra (ZMod 271) (-186) 122
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 85 122),(false,pt 20 21),(false,pt 216 171),(true,pt 3 221),(true,pt 30 104),(true,pt 222 218),(true,pt 113 135),(false,pt 121 53),(true,pt 59 128),(true,pt 98 194),(true,pt 157 125),(false,pt 213 262),(false,pt 222 86),(false,pt 173 126),(false,pt 270 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,5,[(true,pt 0 1),(false,pt 85 122),(false,pt 20 21),(false,pt 216 171),(true,pt 3 221),(true,pt 30 104),(true,pt 222 218),(true,pt 113 135),(false,pt 121 53),(true,pt 59 128),(true,pt 98 194),(true,pt 157 125),(false,pt 213 262),(false,pt 222 86),(false,pt 173 126),(false,pt 270 0)]⟩,
  ⟨3,3,[(true,pt 0 1),(false,pt 85 122),(true,pt 159 143),(true,pt 2 71),(true,pt 104 98),(true,pt 33 156),(true,pt 7 99),(true,pt 184 207),(false,pt 177 13),(true,pt 90 72),(false,pt 235 157),(false,pt 5 240),(false,pt 139 131),(false,pt 243 0),(false,pt 242 0)]⟩,
  ⟨5,1,[(true,pt 0 1),(true,pt 72 64),(true,pt 234 95),(false,pt 209 264),(false,pt 150 71),(true,pt 32 122),(false,pt 52 97),(true,pt 255 133),(true,pt 204 118),(false,pt 236 6),(false,pt 220 178),(false,pt 104 176),(false,pt 171 0),(false,pt 244 0)]⟩,
  ⟨17,1,[(true,pt 0 1),(false,pt 85 122),(false,pt 20 21),(false,pt 216 171),(false,pt 188 118),(true,pt 143 144),(true,pt 186 249),(true,pt 177 177),(false,pt 12 11),(false,pt 131 121),(false,pt 141 36),(false,pt 232 244),(false,pt 72 259)]⟩]
private def blocks : List (ℕ × (ZMod 271 × ZMod 271)) :=
  [(8,76,263),(8,143,2),(8,65,86),(8,20,58),(8,146,231),(8,35,141),(8,235,270),(8,183,101),(8,160,213),(8,252,106),(8,201,128),(8,264,63),(8,47,165),(8,156,81),(8,122,21),(8,133,212),(8,211,129),(8,156,97),(8,148,145),(8,124,225),(8,219,240),(8,269,233),(8,116,39),(8,18,268),(8,123,24),(8,49,204),(8,211,253),(8,222,245),(8,146,178),(8,186,69),(8,214,210),(8,21,89),(8,243,169),(8,87,220),(8,44,138),(8,40,101),(8,166,7),(8,197,219),(8,56,148),(8,6,210),(8,79,85),(8,163,87),(8,221,52),(8,260,204),(8,259,231),(8,53,65),(8,70,67),(8,19,161),(8,199,112),(8,77,137),(8,222,146),(8,19,156),(8,157,141),(8,29,116),(8,84,196),(8,170,249),(8,167,208),(8,96,255),(8,114,128),(8,171,4),(8,222,175),(8,100,42),(8,56,46),(8,179,97),(8,238,36),(8,112,23),(8,212,269),(8,193,270),(1,270,23)]

theorem interval : 271 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (72895 : ℕ)) := by
  letI : Fact (Nat.Prime 271) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 73440 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 271 (by decide) (ZMod.card 271)
    122 186 101 109 hc (by decide) 545 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P271

namespace P277

private abbrev Q := QuadraticAlgebra (ZMod 277) (-227) 251
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 50 251),(false,pt 13 45),(true,pt 161 53),(false,pt 171 263),(true,pt 245 189),(false,pt 147 127),(true,pt 12 133),(true,pt 57 192),(true,pt 266 150),(false,pt 224 48),(true,pt 164 99),(true,pt 249 1),(true,pt 55 196),(false,pt 60 0),(false,pt 276 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 50 251),(false,pt 13 45),(true,pt 161 53),(false,pt 171 263),(true,pt 245 189),(false,pt 147 127),(true,pt 12 133),(true,pt 57 192),(true,pt 266 150),(false,pt 224 48),(true,pt 164 99),(true,pt 249 1),(true,pt 55 196),(false,pt 60 0),(false,pt 276 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 85 172),(false,pt 43 200),(false,pt 247 161),(false,pt 36 30),(true,pt 18 216),(true,pt 120 223),(true,pt 125 29),(true,pt 203 31),(true,pt 203 37),(false,pt 244 203),(true,pt 263 212),(false,pt 95 0),(false,pt 161 0),(false,pt 160 0)]⟩,
  ⟨23,1,[(true,pt 0 1),(true,pt 85 172),(false,pt 43 200),(true,pt 17 216),(false,pt 195 69),(false,pt 183 74),(false,pt 96 217),(false,pt 25 140),(true,pt 271 170),(false,pt 204 0),(false,pt 66 0),(false,pt 201 0)]⟩,
  ⟨139,1,[(true,pt 0 1),(false,pt 50 251),(false,pt 13 45),(false,pt 37 42),(true,pt 86 153),(false,pt 42 213),(true,pt 138 94),(false,pt 193 80),(false,pt 196 210),(false,pt 270 231)]⟩]
private def blocks : List (ℕ × (ZMod 277 × ZMod 277)) :=
  [(8,12,268),(8,66,70),(8,119,209),(8,162,43),(8,44,107),(8,28,13),(8,197,211),(8,85,242),(8,13,196),(8,126,16),(8,71,82),(8,254,265),(8,30,93),(8,30,64),(8,197,189),(8,269,184),(8,230,154),(8,20,41),(8,246,130),(8,158,237),(8,11,50),(8,14,266),(8,56,9),(8,234,75),(8,174,99),(8,70,21),(8,148,195),(8,93,92),(8,103,182),(8,98,191),(8,14,140),(8,27,256),(8,117,187),(8,272,217),(8,65,170),(8,127,85),(8,236,22),(8,238,105),(8,197,117),(8,15,246),(8,84,218),(8,76,148),(8,164,136),(8,146,95),(8,251,10),(8,12,222),(8,73,125),(8,195,96),(8,167,196),(8,7,157),(8,205,30),(8,258,247),(8,253,60),(8,247,147),(8,78,191),(8,105,244),(8,6,198),(8,228,103),(8,20,63),(8,62,188),(8,218,2),(8,117,25),(8,116,218),(8,152,37),(8,253,118),(8,190,174),(8,211,201),(8,183,27),(8,149,147),(5,79,74)]

theorem interval : 277 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (76171 : ℕ)) := by
  letI : Fact (Nat.Prime 277) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 76728 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 277 (by decide) (ZMod.card 277)
    251 227 272 130 hc (by decide) 557 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P277

namespace P281

private abbrev Q := QuadraticAlgebra (ZMod 281) (-259) 188
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 22 188),(false,pt 244 269),(true,pt 11 135),(true,pt 217 48),(false,pt 270 169),(true,pt 86 90),(false,pt 136 86),(false,pt 244 129),(false,pt 204 143),(true,pt 239 177),(true,pt 45 101),(true,pt 218 189),(false,pt 221 0),(false,pt 228 0),(false,pt 280 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,4,[(true,pt 0 1),(false,pt 22 188),(false,pt 244 269),(true,pt 11 135),(true,pt 217 48),(false,pt 270 169),(true,pt 86 90),(false,pt 136 86),(false,pt 244 129),(false,pt 204 143),(true,pt 239 177),(true,pt 45 101),(true,pt 218 189),(false,pt 221 0),(false,pt 228 0),(false,pt 280 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 202 241),(false,pt 134 268),(false,pt 37 188),(true,pt 176 104),(true,pt 87 218),(false,pt 190 114),(true,pt 259 79),(true,pt 76 209),(false,pt 118 99),(true,pt 216 231),(false,pt 215 205),(false,pt 201 20),(false,pt 26 64),(false,pt 25 64)]⟩,
  ⟨5,1,[(true,pt 0 1),(true,pt 202 241),(true,pt 276 219),(true,pt 237 198),(false,pt 68 1),(true,pt 103 85),(true,pt 186 45),(false,pt 185 106),(true,pt 205 23),(true,pt 160 82),(false,pt 151 0),(false,pt 40 0),(false,pt 195 0),(false,pt 90 0)]⟩,
  ⟨7,1,[(true,pt 0 1),(false,pt 22 188),(true,pt 17 236),(true,pt 255 40),(false,pt 189 17),(false,pt 210 62),(false,pt 251 128),(false,pt 263 58),(false,pt 148 61),(true,pt 146 124),(false,pt 189 0),(false,pt 34 0),(false,pt 32 0),(false,pt 181 0)]⟩,
  ⟨47,1,[(true,pt 0 1),(true,pt 202 241),(false,pt 134 268),(true,pt 202 256),(false,pt 40 58),(false,pt 19 45),(true,pt 161 24),(false,pt 96 244),(false,pt 275 178),(false,pt 204 66),(false,pt 39 46)]⟩]
private def blocks : List (ℕ × (ZMod 281 × ZMod 281)) :=
  [(8,216,209),(8,109,243),(8,235,3),(8,223,180),(8,241,58),(8,75,84),(8,26,82),(8,264,116),(8,204,18),(8,224,178),(8,0,80),(8,40,122),(8,15,50),(8,78,171),(8,52,58),(8,194,253),(8,72,40),(8,162,10),(8,184,41),(8,118,253),(8,47,47),(8,124,118),(8,85,153),(8,49,234),(8,159,95),(8,244,243),(8,150,83),(8,150,210),(8,73,214),(8,9,188),(8,182,189),(8,110,260),(8,144,61),(8,174,265),(8,101,35),(8,84,216),(8,180,17),(8,223,60),(8,181,156),(8,193,9),(8,190,247),(8,186,29),(8,194,60),(8,116,118),(8,38,65),(8,45,201),(8,119,92),(8,148,241),(8,147,162),(8,207,164),(8,139,251),(8,64,8),(8,99,98),(8,174,269),(8,103,13),(8,155,78),(8,212,152),(8,57,91),(8,275,267),(8,28,11),(8,170,107),(8,139,17),(8,228,171),(8,20,22),(8,269,99),(8,260,26),(8,276,188),(8,170,35),(8,103,132),(8,74,126),(5,84,129)]

theorem interval : 281 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (78395 : ℕ)) := by
  letI : Fact (Nat.Prime 281) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 78960 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 281 (by decide) (ZMod.card 281)
    188 259 213 107 hc (by decide) 565 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P281

end W91.PhaseArchive
