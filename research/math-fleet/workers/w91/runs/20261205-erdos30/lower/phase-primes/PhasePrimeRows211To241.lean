import CertifiedPhasePrimeRows

namespace W91.PhaseArchive

open W91.CertifiedPhasePrimeRows

set_option maxRecDepth 16000

namespace P211

private abbrev Q := QuadraticAlgebra (ZMod 211) (-130) 87
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(false,pt 81 87),(true,pt 157 96),(false,pt 151 174),(true,pt 97 28),(true,pt 81 205),(false,pt 193 50),(true,pt 56 35),(true,pt 108 142),(true,pt 197 102),(true,pt 105 205),(false,pt 15 184),(true,pt 57 138),(false,pt 27 174),(false,pt 210 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(false,pt 81 87),(true,pt 157 96),(false,pt 151 174),(true,pt 97 28),(true,pt 81 205),(false,pt 193 50),(true,pt 56 35),(true,pt 108 142),(true,pt 197 102),(true,pt 105 205),(false,pt 15 184),(true,pt 57 138),(false,pt 27 174),(false,pt 210 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(true,pt 84 54),(true,pt 103 64),(false,pt 143 75),(false,pt 58 205),(true,pt 31 38),(true,pt 63 114),(true,pt 191 84),(true,pt 35 62),(true,pt 80 12),(true,pt 82 178),(false,pt 194 78),(false,pt 197 0),(false,pt 196 0)]⟩,
  ⟨5,1,[(true,pt 0 1),(false,pt 81 87),(false,pt 154 140),(false,pt 120 185),(true,pt 141 76),(false,pt 116 31),(true,pt 103 29),(true,pt 30 153),(false,pt 139 118),(false,pt 169 136),(true,pt 173 119),(false,pt 12 7),(false,pt 104 0),(false,pt 55 0)]⟩,
  ⟨7,1,[(true,pt 0 1),(true,pt 84 54),(false,pt 180 69),(false,pt 50 167),(false,pt 11 85),(true,pt 36 141),(true,pt 195 14),(false,pt 96 146),(true,pt 19 37),(true,pt 158 168),(false,pt 25 208),(false,pt 88 0),(false,pt 148 0)]⟩,
  ⟨53,1,[(true,pt 0 1),(true,pt 84 54),(false,pt 180 69),(true,pt 23 20),(false,pt 13 61),(false,pt 51 162),(true,pt 39 3),(false,pt 140 173),(false,pt 47 204),(false,pt 59 18)]⟩]
private def blocks : List (ℕ × (ZMod 211 × ZMod 211)) :=
  [(8,210,100),(8,23,172),(8,187,74),(8,49,68),(8,103,130),(8,118,50),(8,200,138),(8,156,182),(8,62,75),(8,4,169),(8,95,94),(8,94,115),(8,61,72),(8,173,50),(8,48,147),(8,39,130),(8,34,5),(8,152,187),(8,85,110),(8,166,196),(8,54,89),(8,157,111),(8,129,30),(8,141,189),(8,190,2),(8,171,63),(8,103,145),(8,150,203),(8,62,12),(8,165,75),(8,126,159),(8,14,58),(8,172,99),(8,131,52),(8,20,126),(8,179,57),(8,164,158),(8,169,31),(8,62,106),(8,42,21),(8,63,129),(8,197,133),(8,137,119),(8,53,116),(8,179,87),(8,17,42),(8,104,201),(8,80,103),(8,170,189),(8,83,118),(8,140,143),(8,0,204),(8,182,13),(1,13,48)]

theorem interval : 211 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (44095 : ℕ)) := by
  letI : Fact (Nat.Prime 211) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 44520 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 211 (by decide) (ZMod.card 211)
    87 130 199 180 hc (by decide) 425 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P211

namespace P223

private abbrev Q := QuadraticAlgebra (ZMod 223) (-170) 187
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 99 11),(false,pt 158 52),(false,pt 134 37),(false,pt 198 103),(false,pt 50 54),(true,pt 213 67),(false,pt 76 69),(false,pt 98 98),(true,pt 176 215),(false,pt 26 9),(false,pt 63 5),(false,pt 165 176),(false,pt 21 187),(false,pt 222 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,6,[(true,pt 0 1),(true,pt 99 11),(false,pt 158 52),(false,pt 134 37),(false,pt 198 103),(false,pt 50 54),(true,pt 213 67),(false,pt 76 69),(false,pt 98 98),(true,pt 176 215),(false,pt 26 9),(false,pt 63 5),(false,pt 165 176),(false,pt 21 187),(false,pt 222 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 53 187),(false,pt 137 149),(false,pt 142 13),(false,pt 131 61),(false,pt 71 216),(false,pt 56 141),(true,pt 78 80),(true,pt 79 60),(false,pt 132 77),(false,pt 60 2),(false,pt 21 96),(false,pt 73 66),(false,pt 40 0),(false,pt 39 0)]⟩,
  ⟨7,1,[(true,pt 0 1),(true,pt 99 11),(false,pt 158 52),(true,pt 177 140),(true,pt 40 131),(true,pt 72 188),(true,pt 220 68),(false,pt 4 155),(false,pt 11 19),(false,pt 76 133),(false,pt 3 7),(false,pt 153 62),(false,pt 127 116)]⟩,
  ⟨37,1,[(true,pt 0 1),(false,pt 53 187),(true,pt 92 125),(false,pt 116 160),(true,pt 59 146),(false,pt 166 24),(false,pt 104 166),(false,pt 153 74),(false,pt 99 117),(false,pt 87 0),(false,pt 210 0)]⟩]
private def blocks : List (ℕ × (ZMod 223 × ZMod 223)) :=
  [(8,181,184),(8,219,55),(8,147,53),(8,155,157),(8,190,86),(8,0,71),(8,31,46),(8,94,119),(8,177,104),(8,172,187),(8,95,12),(8,43,218),(8,20,37),(8,199,157),(8,194,74),(8,189,49),(8,46,71),(8,96,74),(8,99,96),(8,142,120),(8,93,69),(8,54,105),(8,113,77),(8,99,127),(8,99,49),(8,200,55),(8,125,119),(8,119,55),(8,219,60),(8,212,207),(8,14,90),(8,36,153),(8,188,125),(8,0,28),(8,141,15),(8,147,160),(8,208,63),(8,27,124),(8,94,33),(8,174,42),(8,55,46),(8,157,153),(8,199,92),(8,18,79),(8,15,28),(8,41,92),(8,105,41),(8,56,107),(8,200,134),(8,37,10),(8,32,156),(8,105,182),(8,105,79),(8,104,207),(8,65,160),(8,160,207),(1,207,136)]

theorem interval : 223 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (49279 : ℕ)) := by
  letI : Fact (Nat.Prime 223) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 49728 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 223 (by decide) (ZMod.card 223)
    187 170 23 20 hc (by decide) 449 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P223

namespace P227

private abbrev Q := QuadraticAlgebra (ZMod 227) (-94) 68
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 191 217),(false,pt 68 29),(false,pt 26 69),(true,pt 39 14),(false,pt 122 119),(false,pt 123 221),(true,pt 113 207),(false,pt 139 207),(true,pt 214 214),(false,pt 173 26),(false,pt 208 30),(true,pt 77 101),(false,pt 208 74),(false,pt 226 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(true,pt 191 217),(false,pt 68 29),(false,pt 26 69),(true,pt 39 14),(false,pt 122 119),(false,pt 123 221),(true,pt 113 207),(false,pt 139 207),(true,pt 214 214),(false,pt 173 26),(false,pt 208 30),(true,pt 77 101),(false,pt 208 74),(false,pt 226 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 133 68),(false,pt 32 192),(false,pt 55 21),(false,pt 161 64),(true,pt 160 16),(true,pt 51 55),(false,pt 185 200),(false,pt 203 84),(false,pt 152 211),(true,pt 129 101),(true,pt 155 192),(false,pt 129 37),(false,pt 93 34),(false,pt 92 34)]⟩,
  ⟨19,1,[(true,pt 0 1),(false,pt 133 68),(true,pt 112 149),(false,pt 203 125),(true,pt 138 194),(false,pt 214 22),(false,pt 73 106),(true,pt 117 109),(true,pt 189 108),(false,pt 76 205),(false,pt 5 58),(false,pt 20 62)]⟩,
  ⟨113,1,[(true,pt 0 1),(true,pt 191 217),(true,pt 225 224),(false,pt 66 170),(false,pt 179 28),(true,pt 172 90),(false,pt 32 186),(false,pt 94 0),(false,pt 210 0)]⟩]
private def blocks : List (ℕ × (ZMod 227 × ZMod 227)) :=
  [(8,178,141),(8,39,60),(8,0,190),(8,131,63),(8,129,91),(8,153,163),(8,34,89),(8,107,176),(8,47,77),(8,116,75),(8,10,54),(8,95,187),(8,72,126),(8,23,11),(8,134,194),(8,94,32),(8,167,143),(8,157,224),(8,173,28),(8,115,116),(8,135,179),(8,61,102),(8,49,207),(8,5,53),(8,26,175),(8,111,42),(8,177,29),(8,129,59),(8,162,150),(8,29,45),(8,43,182),(8,58,19),(8,184,172),(8,112,139),(8,226,31),(8,142,50),(8,7,185),(8,184,168),(8,28,109),(8,197,139),(8,134,221),(8,207,121),(8,79,95),(8,211,148),(8,185,6),(8,86,98),(8,205,86),(8,142,35),(8,146,186),(8,132,119),(8,225,126),(8,39,126),(8,24,4),(8,42,97),(8,34,107),(8,31,84),(8,64,45),(1,45,222)]

theorem interval : 227 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (51071 : ℕ)) := by
  letI : Fact (Nat.Prime 227) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 51528 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 227 (by decide) (ZMod.card 227)
    68 94 63 211 hc (by decide) 457 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P227

namespace P229

private abbrev Q := QuadraticAlgebra (ZMod 229) (-29) 155
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 85 180),(false,pt 113 173),(false,pt 143 81),(true,pt 142 105),(true,pt 210 191),(false,pt 163 157),(false,pt 122 74),(true,pt 2 134),(true,pt 3 160),(false,pt 27 161),(true,pt 79 81),(true,pt 137 177),(false,pt 122 0),(false,pt 228 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,3,[(true,pt 0 1),(true,pt 85 180),(false,pt 113 173),(false,pt 143 81),(true,pt 142 105),(true,pt 210 191),(false,pt 163 157),(false,pt 122 74),(true,pt 2 134),(true,pt 3 160),(false,pt 27 161),(true,pt 79 81),(true,pt 137 177),(false,pt 122 0),(false,pt 228 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 200 155),(false,pt 47 47),(false,pt 207 107),(true,pt 192 158),(false,pt 137 223),(false,pt 92 43),(false,pt 185 13),(true,pt 138 222),(false,pt 219 167),(false,pt 147 57),(true,pt 176 209),(false,pt 140 0),(false,pt 135 0),(false,pt 134 0)]⟩,
  ⟨5,1,[(true,pt 0 1),(false,pt 200 155),(true,pt 11 4),(false,pt 115 49),(false,pt 159 79),(false,pt 12 220),(true,pt 96 22),(true,pt 168 165),(true,pt 129 161),(true,pt 14 113),(true,pt 207 45),(false,pt 154 226),(false,pt 97 13),(false,pt 157 92)]⟩,
  ⟨19,1,[(true,pt 0 1),(false,pt 200 155),(true,pt 11 4),(false,pt 115 49),(true,pt 228 38),(true,pt 139 134),(false,pt 107 68),(false,pt 97 75),(true,pt 70 169),(false,pt 115 0),(false,pt 172 0),(false,pt 43 0)]⟩,
  ⟨23,1,[(true,pt 0 1),(false,pt 200 155),(false,pt 47 47),(false,pt 207 107),(true,pt 192 158),(true,pt 174 123),(true,pt 223 32),(false,pt 110 97),(true,pt 224 152),(false,pt 63 101),(false,pt 115 41),(false,pt 200 223)]⟩]
private def blocks : List (ℕ × (ZMod 229 × ZMod 229)) :=
  [(8,51,7),(8,85,53),(8,137,135),(8,210,191),(8,16,2),(8,91,195),(8,85,182),(8,200,192),(8,114,192),(8,174,36),(8,24,12),(8,69,166),(8,214,92),(8,98,88),(8,161,206),(8,180,202),(8,21,27),(8,137,66),(8,155,54),(8,78,92),(8,113,49),(8,9,200),(8,134,126),(8,0,123),(8,108,65),(8,228,198),(8,140,91),(8,16,177),(8,38,38),(8,24,123),(8,38,18),(8,174,226),(8,202,64),(8,114,187),(8,97,119),(8,65,138),(8,54,99),(8,16,163),(8,143,133),(8,93,201),(8,225,151),(8,215,150),(8,99,190),(8,61,173),(8,223,22),(8,196,116),(8,85,34),(8,165,84),(8,91,166),(8,188,68),(8,163,190),(8,27,124),(8,79,173),(8,56,44),(8,41,137),(8,17,71),(8,124,206),(5,127,186)]

theorem interval : 229 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (51979 : ℕ)) := by
  letI : Fact (Nat.Prime 229) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 52440 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 229 (by decide) (ZMod.card 229)
    155 29 68 38 hc (by decide) 461 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P229

namespace P233

private abbrev Q := QuadraticAlgebra (ZMod 233) (-59) 18
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 103 32),(false,pt 55 93),(true,pt 221 30),(false,pt 168 102),(true,pt 204 147),(false,pt 187 180),(false,pt 184 217),(false,pt 112 118),(false,pt 4 27),(false,pt 110 57),(true,pt 207 210),(false,pt 221 0),(false,pt 144 0),(false,pt 232 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,4,[(true,pt 0 1),(true,pt 103 32),(false,pt 55 93),(true,pt 221 30),(false,pt 168 102),(true,pt 204 147),(false,pt 187 180),(false,pt 184 217),(false,pt 112 118),(false,pt 4 27),(false,pt 110 57),(true,pt 207 210),(false,pt 221 0),(false,pt 144 0),(false,pt 232 0)]⟩,
  ⟨3,2,[(true,pt 0 1),(false,pt 174 18),(false,pt 209 213),(false,pt 43 5),(true,pt 39 137),(true,pt 30 180),(false,pt 133 83),(true,pt 183 150),(false,pt 71 191),(true,pt 231 38),(true,pt 192 138),(false,pt 213 150),(false,pt 68 104),(false,pt 7 64),(false,pt 6 64)]⟩,
  ⟨13,1,[(true,pt 0 1),(false,pt 174 18),(false,pt 209 213),(false,pt 43 5),(false,pt 141 181),(false,pt 145 223),(true,pt 126 218),(false,pt 38 37),(true,pt 30 105),(false,pt 29 176),(false,pt 210 188),(false,pt 117 75),(false,pt 92 203)]⟩,
  ⟨29,1,[(true,pt 0 1),(true,pt 103 32),(true,pt 105 98),(false,pt 94 62),(true,pt 177 74),(false,pt 194 109),(true,pt 229 104),(false,pt 59 0),(false,pt 219 0),(false,pt 196 0),(false,pt 204 0)]⟩]
private def blocks : List (ℕ × (ZMod 233 × ZMod 233)) :=
  [(8,139,163),(8,35,13),(8,172,25),(8,65,117),(8,118,114),(8,52,157),(8,225,182),(8,100,4),(8,126,157),(8,145,21),(8,49,94),(8,14,144),(8,157,110),(8,78,3),(8,107,223),(8,124,191),(8,229,7),(8,96,14),(8,4,104),(8,226,70),(8,49,191),(8,33,230),(8,6,118),(8,149,177),(8,69,90),(8,155,3),(8,156,109),(8,30,165),(8,18,47),(8,77,9),(8,94,151),(8,137,42),(8,43,121),(8,124,146),(8,4,80),(8,106,140),(8,132,165),(8,210,14),(8,13,26),(8,223,89),(8,15,108),(8,20,153),(8,227,3),(8,223,72),(8,163,177),(8,205,154),(8,32,83),(8,160,201),(8,196,37),(8,225,225),(8,82,131),(8,220,223),(8,90,175),(8,85,220),(8,95,224),(8,79,136),(8,116,142),(8,106,44),(5,72,136)]

theorem interval : 233 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (53819 : ℕ)) := by
  letI : Fact (Nat.Prime 233) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 54288 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 233 (by decide) (ZMod.card 233)
    18 59 178 128 hc (by decide) 469 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P233

namespace P239

private abbrev Q := QuadraticAlgebra (ZMod 239) (-105) 119
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 172 194),(false,pt 33 118),(true,pt 27 141),(true,pt 144 200),(true,pt 41 210),(true,pt 231 158),(true,pt 84 53),(false,pt 106 210),(false,pt 128 4),(true,pt 153 95),(false,pt 236 60),(false,pt 107 230),(false,pt 76 65),(false,pt 238 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,5,[(true,pt 0 1),(true,pt 172 194),(false,pt 33 118),(true,pt 27 141),(true,pt 144 200),(true,pt 41 210),(true,pt 231 158),(true,pt 84 53),(false,pt 106 210),(false,pt 128 4),(true,pt 153 95),(false,pt 236 60),(false,pt 107 230),(false,pt 76 65),(false,pt 238 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 134 119),(false,pt 184 75),(true,pt 142 195),(false,pt 197 159),(true,pt 133 72),(false,pt 125 69),(false,pt 173 171),(true,pt 72 196),(true,pt 238 121),(false,pt 183 205),(false,pt 61 123),(false,pt 224 152),(false,pt 155 140),(false,pt 154 140)]⟩,
  ⟨5,1,[(true,pt 0 1),(false,pt 134 119),(true,pt 12 27),(true,pt 227 236),(false,pt 155 187),(false,pt 137 214),(true,pt 49 44),(false,pt 120 237),(true,pt 181 120),(false,pt 171 151),(false,pt 41 209),(false,pt 152 197),(false,pt 165 212),(false,pt 153 166)]⟩,
  ⟨7,1,[(true,pt 0 1),(true,pt 172 194),(true,pt 38 213),(true,pt 146 214),(true,pt 216 187),(true,pt 23 21),(true,pt 234 38),(true,pt 34 4),(false,pt 193 25),(false,pt 65 136),(false,pt 196 67),(false,pt 139 0),(false,pt 201 0)]⟩,
  ⟨17,1,[(true,pt 0 1),(true,pt 172 194),(false,pt 33 118),(true,pt 27 141),(false,pt 172 183),(false,pt 10 200),(true,pt 69 160),(false,pt 14 198),(false,pt 73 43),(false,pt 233 215),(false,pt 23 0),(false,pt 51 0)]⟩]
private def blocks : List (ℕ × (ZMod 239 × ZMod 239)) :=
  [(8,75,183),(8,178,208),(8,145,111),(8,230,171),(8,164,41),(8,13,213),(8,226,122),(8,129,195),(8,30,178),(8,158,13),(8,130,115),(8,114,16),(8,141,188),(8,168,39),(8,76,152),(8,132,41),(8,127,210),(8,115,190),(8,34,83),(8,19,220),(8,233,188),(8,139,197),(8,186,76),(8,196,124),(8,69,149),(8,228,135),(8,38,146),(8,51,167),(8,45,133),(8,95,60),(8,227,95),(8,48,91),(8,168,183),(8,11,30),(8,12,3),(8,170,138),(8,69,143),(8,161,160),(8,43,48),(8,99,170),(8,27,125),(8,20,7),(8,226,142),(8,193,32),(8,93,186),(8,237,3),(8,190,62),(8,125,113),(8,224,111),(8,83,156),(8,87,142),(8,16,131),(8,171,93),(8,26,114),(8,75,110),(8,40,74),(8,166,34),(8,97,88),(8,184,103),(8,176,86),(1,86,119)]

theorem interval : 239 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (56639 : ℕ)) := by
  letI : Fact (Nat.Prime 239) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 57120 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 239 (by decide) (ZMod.card 239)
    119 105 183 103 hc (by decide) 481 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P239

namespace P241

private abbrev Q := QuadraticAlgebra (ZMod 241) (-175) 173
private def pt (a b : ℕ) : Q := ⟨a,b⟩
private def top : List (Bool × Q) := [(true,pt 0 1),(true,pt 91 111),(true,pt 199 7),(false,pt 178 177),(false,pt 47 179),(false,pt 212 49),(true,pt 71 57),(false,pt 165 206),(true,pt 116 24),(true,pt 82 18),(true,pt 186 48),(false,pt 126 0),(false,pt 211 0),(false,pt 177 0),(false,pt 240 0),(false,pt 1 0)]
private def cuts : List (Cut Q) := [
  ⟨2,5,[(true,pt 0 1),(true,pt 91 111),(true,pt 199 7),(false,pt 178 177),(false,pt 47 179),(false,pt 212 49),(true,pt 71 57),(false,pt 165 206),(true,pt 116 24),(true,pt 82 18),(true,pt 186 48),(false,pt 126 0),(false,pt 211 0),(false,pt 177 0),(false,pt 240 0)]⟩,
  ⟨3,1,[(true,pt 0 1),(false,pt 66 173),(false,pt 96 14),(true,pt 34 18),(false,pt 127 159),(true,pt 1 157),(true,pt 70 64),(true,pt 96 178),(false,pt 45 223),(true,pt 166 175),(false,pt 65 0),(false,pt 128 0),(false,pt 237 0),(false,pt 16 0),(false,pt 15 0)]⟩,
  ⟨5,1,[(true,pt 0 1),(false,pt 66 173),(true,pt 201 108),(true,pt 26 168),(false,pt 48 152),(true,pt 16 139),(false,pt 70 214),(true,pt 19 157),(true,pt 34 1),(false,pt 17 0),(false,pt 48 0),(false,pt 135 0),(false,pt 150 0),(false,pt 87 0)]⟩,
  ⟨11,2,[(true,pt 0 1),(false,pt 66 173),(true,pt 201 108),(false,pt 224 15),(false,pt 197 96),(true,pt 82 100),(false,pt 118 114),(true,pt 25 76),(false,pt 97 6),(false,pt 217 162),(false,pt 131 190),(false,pt 124 160),(false,pt 142 99)]⟩]
private def blocks : List (ℕ × (ZMod 241 × ZMod 241)) :=
  [(8,145,127),(8,240,227),(8,42,196),(8,57,136),(8,230,48),(8,179,8),(8,229,205),(8,90,149),(8,66,199),(8,192,42),(8,191,54),(8,20,236),(8,21,108),(8,30,7),(8,112,182),(8,125,95),(8,105,176),(8,240,231),(8,139,27),(8,104,151),(8,196,229),(8,127,182),(8,66,123),(8,36,120),(8,21,10),(8,184,171),(8,45,176),(8,235,119),(8,174,10),(8,16,71),(8,16,135),(8,122,82),(8,151,81),(8,89,85),(8,221,218),(8,23,111),(8,123,129),(8,126,238),(8,239,133),(8,72,157),(8,138,213),(8,176,91),(8,193,151),(8,103,122),(8,55,155),(8,68,81),(8,62,155),(8,169,78),(8,78,161),(8,115,7),(8,99,180),(8,216,99),(8,69,209),(8,13,83),(8,126,8),(8,84,90),(8,141,138),(8,165,48),(8,33,208),(8,46,46),(5,236,33)]

theorem interval : 241 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (57595 : ℕ)) := by
  letI : Fact (Nat.Prime 241) := ⟨by decide⟩
  have hc := checks_of_traces (QuadraticAlgebra.omega : Q) 58080 top cuts
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact W91.CertifiedPhaseWindow.interval_of_checks 241 (by decide) (ZMod.card 241)
    173 175 174 147 hc (by decide) 485 (by decide)
    (W91.CertifiedPhaseBlocks.avoid_of_chunks _ _ _ _ _ blocks (by decide) (by decide))

end P241

end W91.PhaseArchive
