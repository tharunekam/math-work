import Std

namespace Green17Historical

abbrev Guard := List (Nat × Bool)

def Matches (f : Nat → Bool) (cube : Guard) : Prop :=
  ∀ p ∈ cube, f p.1 = p.2

inductive CaseTree where
  | leaf
  | split (v : Nat) (yes no : CaseTree)

def CaseTree.guards : CaseTree → Guard → List Guard
  | .leaf, cube => [cube]
  | .split v t e, cube => t.guards ((v, true) :: cube) ++ e.guards ((v, false) :: cube)

def CaseTree.choose (f : Nat → Bool) : CaseTree → Guard → Guard
  | .leaf, cube => cube
  | .split v t e, cube =>
    if f v then t.choose f ((v, true) :: cube) else e.choose f ((v, false) :: cube)

private theorem cons_match (f : Nat → Bool) (v : Nat) (b : Bool) (cube : Guard)
    (hv : f v = b) (hm : Matches f cube) : Matches f ((v, b) :: cube) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | h
  · exact hv
  · exact hm p h

private theorem retains (t : CaseTree) (cube out : Guard) (memberPath : out ∈ t.guards cube)
    (p : Nat × Bool) (hp : p ∈ cube) : p ∈ out := by
  induction t generalizing cube with
  | leaf =>
    obtain rfl : out = cube := by simpa [CaseTree.guards] using memberPath
    exact hp
  | split v yes no ihYes ihNo =>
    rcases List.mem_append.mp memberPath with h | h
    · exact ihYes _ h (List.mem_cons_of_mem _ hp)
    · exact ihNo _ h (List.mem_cons_of_mem _ hp)

theorem chosen (t : CaseTree) (f : Nat → Bool) (cube : Guard) (hm : Matches f cube) :
    t.choose f cube ∈ t.guards cube ∧ Matches f (t.choose f cube) := by
  induction t generalizing cube with
  | leaf => exact ⟨by simp [CaseTree.guards, CaseTree.choose], hm⟩
  | split v yes no ihYes ihNo =>
    cases hv : f v with
    | false =>
      obtain ⟨hmem, hmatch⟩ := ihNo _ (cons_match f v false cube hv hm)
      simpa only [CaseTree.choose, hv, Bool.false_eq_true, ↓reduceIte, CaseTree.guards] using
        And.intro (List.mem_append_right (yes.guards ((v, true) :: cube)) hmem) hmatch
    | true =>
      obtain ⟨hmem, hmatch⟩ := ihYes _ (cons_match f v true cube hv hm)
      simpa only [CaseTree.choose, hv, ↓reduceIte, CaseTree.guards] using
        And.intro (List.mem_append_left (no.guards ((v, false) :: cube)) hmem) hmatch

theorem only_chosen (t : CaseTree) (f : Nat → Bool) (cube out : Guard)
    (hmem : out ∈ t.guards cube) (hm : Matches f out) : out = t.choose f cube := by
  induction t generalizing cube with
  | leaf => simpa [CaseTree.guards, CaseTree.choose] using hmem
  | split v yes no ihYes ihNo =>
    rcases List.mem_append.mp hmem with h | h
    · have hv : f v = true := hm (v, true) (retains yes _ _ h (v, true) (by simp))
      simpa [CaseTree.choose, hv] using ihYes _ h
    · have hv : f v = false := hm (v, false) (retains no _ _ h (v, false) (by simp))
      simpa [CaseTree.choose, hv] using ihNo _ h

def leaves : CaseTree → Nat
  | .leaf => 1
  | .split _ yes no => leaves yes + leaves no

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def part0 : CaseTree :=
  (.split 60 .leaf (.split 45 .leaf (.split 55 .leaf (.split 40 (.split 203 .leaf (.split 207 .leaf (.split 211 (.split 194 .leaf (.split 198 .leaf (.split 186 .leaf (.split 192 .leaf (.split 196 .leaf (.split 191 .leaf (.split 187 .leaf (.split 189 (.split 206 .leaf (.split 204 (.split 178 .leaf (.split 172 .leaf (.split 176 .leaf .leaf))) (.split 201 .leaf .leaf))) .leaf)))))))) (.split 209 .leaf (.split 201 .leaf (.split 217 .leaf (.split 221 .leaf (.split 223 .leaf .leaf)))))))) (.split 105 .leaf (.split 35 .leaf .leaf))))))

private def part1 : CaseTree :=
  (.split 202 (.split 148 (.split 107 .leaf (.split 68 .leaf (.split 120 .leaf (.split 237 .leaf (.split 250 (.split 55 (.split 164 .leaf (.split 153 (.split 168 (.split 140 .leaf (.split 194 .leaf .leaf)) (.split 216 .leaf (.split 192 .leaf (.split 204 .leaf .leaf)))) (.split 186 .leaf (.split 219 .leaf .leaf)))) (.split 42 .leaf (.split 29 .leaf .leaf))) .leaf))))) (.split 144 .leaf (.split 164 .leaf (.split 168 .leaf (.split 204 .leaf (.split 192 .leaf .leaf)))))) (.split 220 .leaf (.split 214 .leaf (.split 232 .leaf (.split 250 .leaf .leaf)))))

private def part2 : CaseTree :=
  (.split 215 (.split 172 .leaf (.split 178 .leaf (.split 184 .leaf (.split 176 .leaf (.split 174 (.split 187 (.split 196 .leaf (.split 160 .leaf (.split 166 .leaf part1))) (.split 188 .leaf (.split 191 .leaf (.split 181 .leaf (.split 186 .leaf (.split 177 .leaf (.split 179 .leaf (.split 189 .leaf .leaf)))))))) (.split 181 .leaf (.split 171 .leaf (.split 183 .leaf (.split 177 .leaf (.split 173 .leaf (.split 179 .leaf .leaf))))))))))) (.split 205 .leaf (.split 220 .leaf (.split 230 .leaf (.split 225 .leaf (.split 240 .leaf (.split 250 .leaf .leaf)))))))

private def part3 : CaseTree :=
  (.split 175 (.split 200 .leaf (.split 195 .leaf (.split 215 .leaf (.split 220 .leaf (.split 205 .leaf (.split 230 .leaf (.split 225 .leaf (.split 240 (.split 100 .leaf (.split 80 .leaf (.split 140 .leaf (.split 70 .leaf (.split 120 (.split 95 .leaf (.split 125 (.split 50 .leaf part0) (.split 50 .leaf (.split 35 .leaf (.split 20 .leaf (.split 5 .leaf .leaf)))))) (.split 130 .leaf (.split 150 .leaf (.split 160 .leaf .leaf)))))))) (.split 250 .leaf (.split 260 .leaf (.split 255 .leaf .leaf))))))))))) (.split 200 .leaf (.split 195 .leaf (.split 185 .leaf part2))))

private def part4 : CaseTree :=
  (.split 56 (.split 157 (.split 129 .leaf (.split 97 .leaf (.split 81 (.split 201 .leaf (.split 121 (.split 189 .leaf (.split 187 (.split 123 .leaf (.split 135 .leaf (.split 147 (.split 174 (.split 90 (.split 93 .leaf (.split 102 .leaf .leaf)) (.split 93 .leaf .leaf)) (.split 149 .leaf .leaf)) .leaf))) (.split 163 .leaf .leaf))) (.split 217 .leaf .leaf))) (.split 201 .leaf (.split 121 .leaf .leaf))))) (.split 159 .leaf (.split 183 .leaf (.split 171 .leaf (.split 181 .leaf (.split 163 .leaf (.split 175 .leaf .leaf))))))) (.split 68 .leaf (.split 80 .leaf (.split 188 .leaf (.split 176 .leaf .leaf)))))

private def part5 : CaseTree :=
  (.split 122 (.split 107 .leaf (.split 71 .leaf (.split 98 .leaf (.split 35 .leaf (.split 17 .leaf (.split 26 (.split 83 .leaf (.split 95 .leaf (.split 101 .leaf (.split 77 (.split 155 .leaf (.split 131 .leaf (.split 161 (.split 99 .leaf (.split 139 .leaf (.split 109 (.split 43 .leaf (.split 183 .leaf (.split 85 .leaf (.split 225 .leaf .leaf)))) (.split 129 .leaf (.split 69 .leaf (.split 49 .leaf (.split 189 .leaf .leaf))))))) (.split 173 .leaf .leaf)))) .leaf)))) (.split 8 .leaf .leaf))))))) (.split 98 .leaf (.split 128 .leaf (.split 86 .leaf .leaf))))

private def part6 : CaseTree :=
  (.split 206 .leaf (.split 215 .leaf (.split 227 .leaf (.split 221 .leaf (.split 230 (.split 179 .leaf (.split 191 (.split 89 .leaf (.split 119 .leaf (.split 74 .leaf (.split 59 .leaf (.split 44 .leaf (.split 164 .leaf (.split 29 .leaf (.split 194 (.split 116 .leaf (.split 68 .leaf (.split 80 .leaf (.split 56 part5 (.split 128 .leaf (.split 176 .leaf .leaf)))))) .leaf)))))))) (.split 185 .leaf (.split 188 .leaf (.split 194 .leaf .leaf))))) (.split 239 .leaf (.split 236 .leaf (.split 242 .leaf (.split 233 .leaf .leaf)))))))))

private def part7 : CaseTree :=
  (.split 203 (.split 119 .leaf (.split 146 .leaf (.split 155 .leaf (.split 164 .leaf (.split 173 .leaf (.split 182 .leaf (.split 191 .leaf (.split 200 .leaf (.split 227 .leaf (.split 254 (.split 101 .leaf (.split 110 (.split 77 (.split 161 .leaf (.split 116 .leaf (.split 131 part4 (.split 134 .leaf (.split 125 .leaf (.split 149 .leaf (.split 122 .leaf .leaf))))))) (.split 167 .leaf (.split 107 .leaf (.split 47 .leaf (.split 32 .leaf (.split 122 .leaf (.split 2 .leaf .leaf))))))) .leaf)) .leaf)))))))))) (.split 200 .leaf (.split 212 .leaf part6)))

private def part8 : CaseTree :=
  (.split 67 .leaf (.split 93 .leaf (.split 171 .leaf (.split 41 .leaf (.split 28 .leaf (.split 80 (.split 161 .leaf (.split 167 .leaf (.split 173 .leaf (.split 203 .leaf (.split 182 (.split 148 (.split 192 (.split 159 (.split 207 .leaf (.split 201 (.split 211 .leaf (.split 217 .leaf .leaf)) (.split 199 .leaf .leaf))) (.split 166 .leaf (.split 160 .leaf .leaf))) (.split 222 .leaf (.split 224 .leaf (.split 220 .leaf .leaf)))) (.split 172 .leaf (.split 160 .leaf (.split 220 .leaf .leaf)))) (.split 176 .leaf .leaf)))))) .leaf))))))

private def part9 : CaseTree :=
  (.split 114 .leaf (.split 122 (.split 144 .leaf (.split 168 (.split 124 .leaf (.split 134 (.split 90 part8 (.split 126 .leaf (.split 138 .leaf (.split 150 .leaf (.split 198 .leaf (.split 222 .leaf .leaf)))))) (.split 164 .leaf (.split 184 .leaf (.split 224 .leaf (.split 264 .leaf (.split 254 .leaf .leaf))))))) (.split 120 .leaf (.split 138 .leaf (.split 126 .leaf (.split 150 .leaf (.split 192 .leaf (.split 198 .leaf .leaf)))))))) (.split 98 .leaf (.split 90 .leaf (.split 138 .leaf (.split 106 .leaf (.split 130 .leaf .leaf)))))))

private def part10 : CaseTree :=
  (.split 118 (.split 167 (.split 186 .leaf (.split 184 .leaf (.split 182 .leaf (.split 187 (.split 204 (.split 172 (.split 129 .leaf (.split 201 (.split 149 .leaf (.split 169 .leaf .leaf)) (.split 246 .leaf .leaf))) (.split 178 .leaf (.split 176 .leaf (.split 173 .leaf .leaf)))) (.split 189 .leaf (.split 201 .leaf .leaf))) (.split 189 .leaf (.split 193 .leaf .leaf)))))) (.split 199 .leaf (.split 143 .leaf (.split 231 .leaf (.split 215 .leaf (.split 223 .leaf .leaf)))))) (.split 121 .leaf (.split 136 .leaf (.split 127 .leaf (.split 112 .leaf (.split 148 .leaf (.split 133 .leaf .leaf)))))))

private def part11 : CaseTree :=
  (.split 90 .leaf (.split 75 .leaf (.split 60 .leaf (.split 45 .leaf (.split 30 .leaf (.split 15 (.split 225 .leaf (.split 240 .leaf (.split 255 .leaf (.split 270 (.split 100 .leaf (.split 80 (.split 142 .leaf (.split 109 .leaf (.split 153 (.split 124 .leaf part10) (.split 186 .leaf (.split 98 .leaf (.split 131 .leaf (.split 219 .leaf (.split 241 .leaf .leaf)))))))) (.split 70 .leaf (.split 95 .leaf (.split 65 .leaf (.split 55 .leaf .leaf)))))) .leaf)))) (.split 225 .leaf (.split 240 .leaf (.split 0 .leaf .leaf)))))))))

private def part12 : CaseTree :=
  (.split 190 (.split 146 .leaf (.split 162 .leaf (.split 154 .leaf (.split 186 .leaf (.split 178 .leaf (.split 194 .leaf (.split 202 .leaf (.split 226 part9 (.split 242 .leaf (.split 258 .leaf (.split 250 .leaf (.split 266 .leaf .leaf)))))))))))) (.split 185 .leaf (.split 200 (.split 115 .leaf (.split 135 .leaf (.split 120 .leaf (.split 125 .leaf (.split 150 .leaf (.split 155 (.split 105 .leaf part11) (.split 145 .leaf (.split 130 .leaf (.split 140 .leaf (.split 160 .leaf .leaf)))))))))) (.split 215 .leaf (.split 205 .leaf (.split 220 .leaf (.split 225 .leaf (.split 230 .leaf (.split 240 .leaf .leaf)))))))))

private def part13 : CaseTree :=
  (.split 134 (.split 187 .leaf (.split 193 .leaf (.split 185 .leaf (.split 189 .leaf (.split 197 (.split 181 .leaf (.split 205 .leaf (.split 217 .leaf (.split 220 (.split 175 (.split 227 .leaf (.split 239 (.split 107 .leaf (.split 114 .leaf (.split 149 (.split 44 (.split 241 (.split 168 .leaf (.split 213 .leaf .leaf)) (.split 253 .leaf (.split 247 .leaf .leaf))) (.split 212 .leaf .leaf)) .leaf))) .leaf)) (.split 169 .leaf (.split 178 .leaf .leaf))) .leaf)))) (.split 192 .leaf (.split 184 .leaf .leaf))))))) (.split 164 .leaf (.split 182 .leaf (.split 176 .leaf (.split 200 .leaf (.split 212 .leaf .leaf))))))

private def part14 : CaseTree :=
  (.split 209 (.split 198 .leaf (.split 190 .leaf (.split 194 .leaf (.split 196 .leaf (.split 202 .leaf (.split 210 (.split 146 .leaf (.split 158 .leaf (.split 166 part13 (.split 154 .leaf (.split 162 .leaf (.split 178 .leaf (.split 182 .leaf (.split 174 .leaf .leaf)))))))) (.split 188 .leaf (.split 192 .leaf (.split 200 .leaf (.split 208 .leaf (.split 204 .leaf (.split 212 .leaf .leaf)))))))))))) (.split 211 .leaf (.split 207 .leaf (.split 215 .leaf (.split 202 .leaf (.split 205 .leaf (.split 213 .leaf (.split 217 .leaf (.split 210 .leaf (.split 204 .leaf (.split 212 .leaf (.split 208 .leaf .leaf))))))))))))

private def part15 : CaseTree :=
  (.split 99 (.split 66 .leaf (.split 69 .leaf (.split 60 (.split 123 .leaf (.split 213 .leaf (.split 18 .leaf (.split 243 (.split 194 .leaf (.split 209 .leaf (.split 224 .leaf (.split 259 (.split 177 (.split 196 (.split 217 (.split 200 (.split 181 .leaf (.split 190 .leaf .leaf)) (.split 206 .leaf .leaf)) (.split 223 .leaf (.split 220 .leaf .leaf))) (.split 206 .leaf .leaf)) (.split 165 .leaf .leaf)) .leaf)))) .leaf)))) (.split 51 .leaf (.split 75 .leaf (.split 87 .leaf .leaf)))))) (.split 117 .leaf (.split 171 .leaf (.split 126 .leaf (.split 162 .leaf .leaf)))))

private def part16 : CaseTree :=
  (.split 246 (.split 144 .leaf (.split 156 .leaf (.split 150 (.split 189 .leaf (.split 195 .leaf (.split 201 .leaf (.split 207 (.split 84 .leaf (.split 96 .leaf (.split 108 .leaf (.split 132 .leaf (.split 120 (.split 159 (.split 63 .leaf part15) (.split 165 .leaf (.split 171 .leaf (.split 177 .leaf (.split 174 .leaf (.split 162 .leaf .leaf)))))) (.split 252 .leaf .leaf)))))) (.split 219 .leaf (.split 213 .leaf (.split 225 .leaf .leaf))))))) (.split 168 .leaf (.split 174 .leaf (.split 162 .leaf .leaf)))))) (.split 252 .leaf (.split 258 .leaf (.split 270 .leaf .leaf))))

private def part17 : CaseTree :=
  (.split 172 .leaf (.split 186 .leaf (.split 193 .leaf (.split 214 .leaf (.split 221 .leaf (.split 242 (.split 173 .leaf (.split 178 .leaf (.split 176 (.split 151 .leaf (.split 154 (.split 123 .leaf (.split 158 (.split 197 .leaf (.split 191 .leaf (.split 182 .leaf (.split 224 .leaf .leaf)))) (.split 130 .leaf (.split 144 .leaf .leaf)))) (.split 163 .leaf (.split 169 .leaf (.split 166 .leaf (.split 187 .leaf .leaf)))))) (.split 182 .leaf (.split 174 .leaf (.split 183 .leaf .leaf)))))) (.split 249 .leaf (.split 256 .leaf .leaf))))))))

private def part18 : CaseTree :=
  (.split 219 (.split 170 .leaf (.split 180 .leaf (.split 185 .leaf (.split 165 .leaf (.split 175 .leaf (.split 195 (.split 110 .leaf (.split 145 .leaf (.split 120 part17 (.split 130 .leaf (.split 125 .leaf (.split 140 .leaf (.split 115 .leaf (.split 155 .leaf (.split 150 .leaf (.split 135 .leaf .leaf)))))))))) (.split 205 .leaf (.split 210 .leaf (.split 220 .leaf (.split 225 .leaf (.split 230 .leaf .leaf))))))))))) (.split 217 .leaf (.split 213 .leaf (.split 221 .leaf (.split 216 .leaf (.split 223 .leaf (.split 225 .leaf (.split 214 .leaf (.split 227 .leaf (.split 222 .leaf (.split 220 .leaf (.split 224 .leaf (.split 226 .leaf .leaf)))))))))))))

private def part19 : CaseTree :=
  (.split 193 (.split 109 .leaf (.split 100 (.split 118 .leaf (.split 163 .leaf (.split 172 .leaf (.split 181 .leaf (.split 253 (.split 236 (.split 210 .leaf (.split 215 (.split 147 .leaf (.split 175 (.split 202 .leaf (.split 262 (.split 129 (.split 186 .leaf (.split 188 .leaf (.split 206 .leaf .leaf))) (.split 120 .leaf .leaf)) (.split 256 .leaf .leaf))) .leaf)) (.split 240 .leaf .leaf))) (.split 239 .leaf (.split 233 .leaf .leaf))) .leaf))))) (.split 118 .leaf (.split 163 .leaf (.split 172 .leaf (.split 181 .leaf .leaf)))))) (.split 198 .leaf (.split 202 .leaf (.split 197 .leaf (.split 201 .leaf (.split 200 .leaf .leaf))))))

private def part20 : CaseTree :=
  (.split 160 (.split 199 .leaf (.split 195 .leaf (.split 207 (.split 194 .leaf (.split 209 (.split 190 .leaf (.split 189 .leaf part19)) (.split 214 .leaf (.split 239 .leaf (.split 259 .leaf (.split 249 .leaf (.split 264 .leaf (.split 269 .leaf .leaf)))))))) (.split 211 .leaf (.split 215 .leaf (.split 227 .leaf (.split 223 .leaf (.split 239 .leaf (.split 231 .leaf (.split 243 .leaf (.split 247 .leaf .leaf))))))))))) (.split 172 .leaf (.split 184 .leaf (.split 190 .leaf (.split 178 .leaf (.split 202 .leaf (.split 208 .leaf (.split 214 .leaf (.split 220 .leaf (.split 226 .leaf .leaf))))))))))

private def part21 : CaseTree :=
  (.split 192 (.split 134 (.split 166 .leaf (.split 148 .leaf (.split 151 .leaf (.split 154 .leaf (.split 142 .leaf (.split 175 (.split 124 .leaf (.split 133 .leaf (.split 130 (.split 99 .leaf (.split 149 .leaf (.split 129 .leaf (.split 159 (.split 173 .leaf (.split 197 .leaf (.split 185 (.split 117 .leaf (.split 137 .leaf .leaf)) .leaf))) .leaf)))) (.split 127 .leaf .leaf)))) .leaf)))))) (.split 112 .leaf (.split 156 .leaf (.split 178 .leaf (.split 167 .leaf (.split 266 .leaf .leaf)))))) (.split 177 .leaf (.split 202 .leaf (.split 167 .leaf (.split 197 .leaf (.split 212 .leaf .leaf))))))

private def part22 : CaseTree :=
  (.split 215 (.split 139 .leaf (.split 147 (.split 145 .leaf (.split 163 .leaf (.split 193 (.split 90 (.split 172 .leaf part21) (.split 134 .leaf (.split 156 .leaf (.split 112 .leaf (.split 178 .leaf (.split 123 .leaf (.split 167 .leaf .leaf))))))) (.split 157 .leaf (.split 151 .leaf (.split 175 .leaf (.split 205 .leaf (.split 217 .leaf (.split 223 .leaf .leaf))))))))) (.split 163 .leaf (.split 155 .leaf (.split 171 .leaf (.split 179 .leaf (.split 195 .leaf (.split 243 .leaf (.split 259 .leaf .leaf))))))))) (.split 223 .leaf (.split 231 .leaf (.split 243 .leaf (.split 239 .leaf (.split 247 .leaf (.split 259 .leaf .leaf)))))))

private def part23 : CaseTree :=
  (.split 210 (.split 211 (.split 180 (.split 193 (.split 164 .leaf (.split 170 (.split 215 (.split 136 .leaf (.split 128 .leaf (.split 120 .leaf .leaf))) (.split 203 .leaf (.split 188 .leaf (.split 221 .leaf .leaf)))) (.split 188 .leaf (.split 203 .leaf .leaf)))) (.split 197 .leaf (.split 221 .leaf (.split 217 .leaf (.split 245 .leaf .leaf))))) (.split 188 .leaf (.split 196 .leaf (.split 208 .leaf .leaf)))) (.split 215 .leaf (.split 227 .leaf (.split 217 .leaf (.split 221 .leaf (.split 223 .leaf .leaf)))))) (.split 207 .leaf (.split 222 .leaf (.split 231 .leaf (.split 243 .leaf .leaf)))))

private def part24 : CaseTree :=
  (.split 251 (.split 183 (.split 186 (.split 154 (.split 182 .leaf (.split 177 .leaf (.split 172 .leaf (.split 197 (.split 266 (.split 155 (.split 166 .leaf (.split 171 (.split 141 (.split 136 .leaf (.split 164 .leaf .leaf)) (.split 165 .leaf .leaf)) (.split 178 .leaf .leaf))) (.split 166 .leaf (.split 188 .leaf .leaf))) (.split 273 .leaf .leaf)) .leaf)))) (.split 147 .leaf (.split 182 .leaf (.split 175 .leaf .leaf)))) (.split 216 .leaf (.split 195 .leaf (.split 225 .leaf .leaf)))) (.split 191 .leaf (.split 195 .leaf .leaf))) (.split 255 .leaf .leaf))

private def part25 : CaseTree :=
  (.split 237 (.split 217 .leaf (.split 219 .leaf (.split 220 (.split 199 .leaf (.split 194 .leaf (.split 204 .leaf (.split 209 (.split 187 .leaf (.split 193 .leaf (.split 211 .leaf (.split 205 (.split 215 .leaf (.split 227 .leaf (.split 243 .leaf part24))) (.split 253 .leaf (.split 271 .leaf .leaf)))))) (.split 214 .leaf (.split 269 .leaf .leaf)))))) (.split 221 .leaf (.split 223 .leaf (.split 227 .leaf (.split 225 .leaf (.split 228 .leaf (.split 230 .leaf .leaf))))))))) (.split 234 .leaf (.split 243 .leaf (.split 236 .leaf (.split 240 .leaf (.split 242 .leaf (.split 245 .leaf .leaf)))))))

private def part26 : CaseTree :=
  (.split 179 (.split 210 .leaf (.split 212 (.split 147 .leaf (.split 161 .leaf (.split 175 .leaf (.split 196 .leaf (.split 252 (.split 133 (.split 132 .leaf (.split 162 .leaf (.split 152 .leaf (.split 127 .leaf (.split 192 (.split 158 .leaf (.split 174 (.split 113 .leaf (.split 145 .leaf .leaf)) .leaf)) .leaf))))) (.split 140 .leaf .leaf)) .leaf))))) (.split 222 .leaf (.split 223 .leaf (.split 225 .leaf (.split 219 .leaf .leaf)))))) (.split 194 .leaf (.split 200 .leaf (.split 191 .leaf (.split 212 .leaf (.split 203 .leaf .leaf))))))

private def part27 : CaseTree :=
  (.split 208 (.split 227 (.split 185 .leaf (.split 180 .leaf (.split 195 (.split 181 (.split 197 .leaf (.split 233 part26 (.split 213 .leaf (.split 225 .leaf (.split 249 .leaf (.split 237 .leaf .leaf)))))) (.split 197 .leaf (.split 209 .leaf (.split 213 .leaf (.split 225 .leaf (.split 233 .leaf (.split 237 .leaf .leaf))))))) (.split 200 .leaf (.split 210 .leaf (.split 225 .leaf (.split 255 .leaf .leaf))))))) (.split 219 .leaf (.split 225 .leaf (.split 223 .leaf (.split 233 .leaf (.split 237 .leaf (.split 239 .leaf .leaf))))))) (.split 214 .leaf (.split 223 .leaf (.split 226 .leaf .leaf))))

private def part28 : CaseTree :=
  (.split 130 .leaf (.split 137 .leaf (.split 151 (.split 166 .leaf (.split 148 .leaf (.split 139 .leaf (.split 175 (.split 197 (.split 132 .leaf (.split 195 (.split 149 .leaf (.split 161 .leaf (.split 177 .leaf (.split 181 (.split 126 (.split 140 .leaf (.split 143 .leaf .leaf)) (.split 123 .leaf .leaf)) .leaf)))) (.split 181 .leaf .leaf))) (.split 195 .leaf (.split 203 .leaf (.split 215 .leaf (.split 213 .leaf (.split 211 .leaf .leaf)))))) (.split 184 .leaf (.split 211 .leaf .leaf)))))) (.split 144 .leaf (.split 158 .leaf .leaf)))))

private def part29 : CaseTree :=
  (.split 82 (.split 199 .leaf (.split 49 .leaf (.split 184 .leaf (.split 34 (.split 103 .leaf (.split 148 .leaf (.split 112 .leaf (.split 67 (.split 162 .leaf (.split 150 (.split 84 .leaf (.split 194 (.split 108 .leaf (.split 98 (.split 99 .leaf (.split 119 .leaf (.split 69 (.split 60 .leaf (.split 80 .leaf .leaf)) .leaf))) (.split 90 .leaf .leaf))) (.split 54 .leaf .leaf))) (.split 158 .leaf (.split 168 .leaf (.split 146 .leaf (.split 170 .leaf .leaf)))))) (.split 22 .leaf .leaf))))) .leaf)))) (.split 100 .leaf (.split 76 .leaf (.split 67 .leaf (.split 73 .leaf (.split 103 .leaf .leaf))))))

private def part30 : CaseTree :=
  (.split 121 .leaf (.split 133 .leaf (.split 109 .leaf (.split 85 .leaf (.split 145 (.split 106 .leaf (.split 142 .leaf (.split 196 (.split 88 .leaf (.split 118 (.split 79 .leaf (.split 52 .leaf (.split 70 .leaf (.split 43 part29 (.split 34 .leaf (.split 25 .leaf (.split 151 .leaf .leaf))))))) (.split 112 .leaf (.split 100 .leaf (.split 103 .leaf (.split 130 .leaf (.split 127 .leaf .leaf))))))) (.split 178 .leaf (.split 151 .leaf (.split 187 .leaf (.split 223 .leaf .leaf))))))) (.split 181 .leaf (.split 265 .leaf .leaf)))))))

private def part31 : CaseTree :=
  (.split 208 (.split 231 .leaf (.split 230 .leaf (.split 233 .leaf (.split 234 (.split 225 (.split 179 .leaf (.split 165 .leaf (.split 186 .leaf (.split 193 .leaf (.split 200 .leaf (.split 249 part28 .leaf)))))) (.split 227 .leaf (.split 223 .leaf (.split 239 .leaf (.split 245 .leaf (.split 251 .leaf (.split 249 .leaf .leaf))))))) (.split 239 .leaf (.split 242 .leaf (.split 236 .leaf .leaf))))))) (.split 211 .leaf (.split 217 .leaf (.split 220 .leaf (.split 226 (.split 157 .leaf (.split 169 .leaf (.split 175 (.split 97 .leaf part30) (.split 163 .leaf (.split 187 .leaf (.split 181 .leaf (.split 199 .leaf (.split 223 .leaf .leaf)))))))) (.split 223 .leaf .leaf))))))

private def part32 : CaseTree :=
  (.split 191 .leaf (.split 207 .leaf (.split 203 .leaf (.split 215 .leaf (.split 219 .leaf (.split 223 .leaf (.split 227 .leaf (.split 243 (.split 183 .leaf (.split 175 .leaf (.split 179 (.split 190 (.split 189 .leaf (.split 213 (.split 204 .leaf (.split 200 .leaf (.split 197 (.split 140 (.split 171 .leaf (.split 176 .leaf (.split 216 (.split 131 .leaf (.split 136 .leaf .leaf)) .leaf))) (.split 164 .leaf .leaf)) .leaf))) (.split 197 .leaf (.split 209 .leaf .leaf)))) (.split 200 .leaf (.split 245 .leaf .leaf))) .leaf))) .leaf))))))))

private def part33 : CaseTree :=
  (.split 225 (.split 227 (.split 181 .leaf (.split 171 .leaf (.split 191 (.split 187 .leaf (.split 199 .leaf (.split 205 (.split 163 .leaf (.split 173 (.split 184 .leaf (.split 204 .leaf (.split 220 .leaf (.split 224 (.split 156 .leaf (.split 164 (.split 190 .leaf (.split 178 .leaf .leaf)) .leaf)) .leaf)))) (.split 178 .leaf (.split 213 .leaf .leaf)))) (.split 217 .leaf (.split 265 .leaf .leaf))))) (.split 196 .leaf (.split 216 .leaf (.split 221 .leaf .leaf)))))) (.split 251 .leaf (.split 257 .leaf (.split 249 .leaf .leaf)))) (.split 227 .leaf (.split 230 .leaf (.split 226 .leaf .leaf))))

private def part34 : CaseTree :=
  (.split 154 (.split 182 .leaf (.split 196 .leaf (.split 273 (.split 186 .leaf (.split 191 (.split 198 (.split 173 (.split 140 .leaf (.split 145 .leaf (.split 165 (.split 112 (.split 153 (.split 61 (.split 103 .leaf (.split 88 .leaf .leaf)) (.split 97 .leaf .leaf)) (.split 188 .leaf (.split 174 .leaf .leaf))) (.split 156 .leaf .leaf)) (.split 190 .leaf .leaf)))) (.split 174 .leaf (.split 179 .leaf (.split 178 .leaf .leaf)))) (.split 204 .leaf (.split 209 .leaf .leaf))) (.split 221 .leaf (.split 251 .leaf .leaf)))) .leaf))) (.split 182 .leaf (.split 196 .leaf .leaf)))

private def part35 : CaseTree :=
  (.split 239 (.split 222 .leaf (.split 225 (.split 197 .leaf (.split 207 .leaf (.split 212 (.split 175 .leaf (.split 181 .leaf (.split 187 (.split 168 .leaf (.split 161 .leaf part34)) (.split 169 .leaf (.split 193 .leaf (.split 205 .leaf (.split 223 .leaf .leaf))))))) (.split 227 .leaf (.split 242 .leaf (.split 267 .leaf (.split 272 .leaf .leaf))))))) (.split 227 .leaf (.split 228 .leaf (.split 223 .leaf (.split 224 .leaf (.split 226 .leaf (.split 234 .leaf (.split 236 .leaf .leaf))))))))) (.split 243 .leaf (.split 236 .leaf (.split 240 .leaf (.split 234 .leaf (.split 245 .leaf (.split 242 .leaf .leaf)))))))

private def part36 : CaseTree :=
  (.split 256 (.split 205 .leaf (.split 211 .leaf (.split 214 (.split 233 (.split 187 .leaf (.split 181 .leaf (.split 199 .leaf (.split 193 .leaf (.split 217 part32 (.split 223 .leaf (.split 265 .leaf (.split 271 .leaf .leaf)))))))) (.split 237 .leaf (.split 239 .leaf (.split 243 .leaf (.split 245 .leaf (.split 236 .leaf (.split 242 .leaf .leaf))))))) (.split 217 .leaf (.split 208 .leaf (.split 223 .leaf (.split 220 .leaf (.split 226 .leaf .leaf)))))))) (.split 262 (.split 211 .leaf (.split 214 (.split 233 .leaf (.split 237 .leaf (.split 239 .leaf (.split 243 .leaf (.split 240 .leaf (.split 245 .leaf (.split 236 .leaf (.split 242 part33 .leaf)))))))) (.split 217 .leaf (.split 223 .leaf (.split 220 .leaf (.split 226 .leaf .leaf)))))) (.split 265 (.split 214 (.split 233 .leaf (.split 237 .leaf part35)) (.split 217 .leaf (.split 223 .leaf (.split 220 .leaf (.split 226 .leaf .leaf))))) (.split 268 .leaf (.split 271 .leaf .leaf)))))

private def part37 : CaseTree :=
  (.split 247 (.split 228 .leaf (.split 230 (.split 204 .leaf (.split 194 .leaf (.split 209 .leaf (.split 214 .leaf (.split 219 .leaf (.split 224 .leaf (.split 234 .leaf (.split 259 (.split 179 .leaf (.split 174 .leaf (.split 184 .leaf (.split 189 part23 .leaf)))) (.split 269 .leaf .leaf))))))))) (.split 234 .leaf (.split 231 .leaf (.split 240 .leaf (.split 236 .leaf (.split 237 .leaf (.split 239 .leaf (.split 242 .leaf (.split 243 .leaf .leaf)))))))))) (.split 250 (.split 231 .leaf (.split 233 .leaf part25)) (.split 253 (.split 231 .leaf (.split 230 .leaf (.split 234 (.split 202 .leaf (.split 205 .leaf (.split 211 .leaf (.split 217 .leaf part27)))) (.split 233 .leaf (.split 237 .leaf (.split 239 .leaf (.split 236 .leaf (.split 240 .leaf (.split 242 .leaf .leaf))))))))) (.split 259 (.split 205 .leaf (.split 214 .leaf part31)) part36))))

private def part38 : CaseTree :=
  (.split 232 (.split 180 (.split 151 .leaf (.split 125 .leaf (.split 86 .leaf (.split 73 part14 (.split 138 .leaf (.split 164 .leaf (.split 177 .leaf (.split 60 .leaf (.split 47 .leaf (.split 190 .leaf (.split 242 .leaf .leaf))))))))))) (.split 198 .leaf (.split 210 .leaf (.split 192 .leaf (.split 204 .leaf (.split 222 .leaf (.split 228 .leaf (.split 234 .leaf part16)))))))) (.split 238 part18 (.split 241 (.split 222 (.split 154 .leaf part20) (.split 219 .leaf (.split 220 .leaf (.split 227 .leaf (.split 224 (.split 199 .leaf (.split 203 .leaf (.split 211 .leaf part22))) (.split 223 .leaf (.split 225 .leaf (.split 226 .leaf (.split 228 .leaf (.split 230 .leaf (.split 231 .leaf (.split 233 .leaf .leaf)))))))))))) part37)))

private def part39 : CaseTree :=
  (.split 206 .leaf (.split 211 (.split 118 .leaf (.split 96 .leaf (.split 129 (.split 172 .leaf (.split 222 (.split 160 (.split 226 (.split 178 .leaf (.split 210 .leaf .leaf)) (.split 254 .leaf (.split 247 .leaf .leaf))) (.split 174 .leaf (.split 168 .leaf (.split 161 .leaf (.split 171 .leaf .leaf))))) (.split 197 .leaf (.split 207 .leaf (.split 242 .leaf (.split 237 .leaf .leaf)))))) (.split 140 .leaf (.split 151 .leaf .leaf))))) (.split 226 .leaf (.split 231 .leaf (.split 246 .leaf (.split 236 .leaf (.split 256 .leaf .leaf)))))))

private def part40 : CaseTree :=
  (.split 220 (.split 177 .leaf (.split 183 .leaf (.split 189 (.split 176 (.split 157 part39 (.split 152 .leaf (.split 167 .leaf (.split 172 .leaf (.split 187 .leaf (.split 197 .leaf (.split 207 .leaf (.split 222 .leaf .leaf)))))))) (.split 169 .leaf (.split 190 .leaf (.split 197 .leaf (.split 204 .leaf (.split 218 .leaf (.split 211 .leaf (.split 246 .leaf (.split 253 .leaf .leaf))))))))) (.split 201 .leaf (.split 207 .leaf (.split 213 .leaf (.split 219 .leaf (.split 231 .leaf (.split 237 .leaf (.split 243 .leaf .leaf)))))))))) (.split 224 .leaf (.split 228 .leaf (.split 236 .leaf (.split 244 .leaf (.split 248 .leaf (.split 252 .leaf (.split 256 .leaf .leaf))))))))

private def part41 : CaseTree :=
  (.split 176 (.split 214 .leaf (.split 220 .leaf (.split 218 (.split 201 .leaf (.split 196 .leaf (.split 226 .leaf (.split 236 (.split 168 (.split 130 .leaf (.split 151 (.split 97 .leaf (.split 136 (.split 198 (.split 182 .leaf (.split 190 .leaf .leaf)) (.split 219 .leaf .leaf)) .leaf)) (.split 144 .leaf (.split 207 .leaf .leaf)))) (.split 175 .leaf (.split 182 .leaf (.split 210 .leaf (.split 252 .leaf .leaf))))) (.split 256 .leaf (.split 251 .leaf .leaf)))))) (.split 215 .leaf (.split 219 .leaf (.split 226 .leaf .leaf)))))) (.split 196 .leaf (.split 161 .leaf (.split 171 .leaf (.split 201 .leaf (.split 226 .leaf (.split 236 .leaf .leaf)))))))

private def part42 : CaseTree :=
  (.split 197 (.split 181 .leaf (.split 187 (.split 226 .leaf (.split 227 (.split 171 .leaf (.split 186 .leaf (.split 191 .leaf (.split 216 (.split 168 .leaf (.split 165 .leaf (.split 166 .leaf (.split 173 (.split 222 .leaf (.split 248 .leaf (.split 242 (.split 182 .leaf (.split 184 (.split 156 .leaf (.split 164 .leaf .leaf)) (.split 188 .leaf .leaf))) .leaf))) .leaf)))) .leaf)))) (.split 240 .leaf (.split 233 .leaf (.split 239 .leaf (.split 242 .leaf .leaf)))))) (.split 199 .leaf (.split 193 .leaf (.split 223 .leaf .leaf))))) (.split 212 .leaf (.split 227 .leaf (.split 222 .leaf (.split 242 .leaf (.split 252 .leaf .leaf))))))

private def part43 : CaseTree :=
  (.split 232 (.split 213 .leaf (.split 217 .leaf (.split 225 .leaf (.split 233 (.split 181 .leaf (.split 199 (.split 157 .leaf (.split 149 .leaf (.split 173 part41 (.split 197 .leaf (.split 205 .leaf .leaf))))) (.split 187 .leaf (.split 193 .leaf (.split 205 .leaf (.split 235 .leaf (.split 247 .leaf .leaf))))))) (.split 237 .leaf (.split 249 .leaf (.split 257 .leaf (.split 253 .leaf .leaf)))))))) (.split 235 .leaf (.split 244 .leaf (.split 247 .leaf (.split 250 .leaf (.split 256 (.split 205 .leaf (.split 202 .leaf (.split 217 .leaf (.split 214 (.split 221 .leaf (.split 213 .leaf (.split 225 part42 (.split 233 .leaf (.split 253 .leaf (.split 249 .leaf .leaf)))))) (.split 220 .leaf (.split 226 .leaf (.split 223 .leaf .leaf))))))) (.split 253 .leaf .leaf)))))))

private def part44 : CaseTree :=
  (.split 116 (.split 35 .leaf (.split 29 .leaf (.split 83 .leaf (.split 23 (.split 62 .leaf (.split 44 .leaf (.split 38 (.split 147 (.split 207 .leaf (.split 191 (.split 75 .leaf (.split 43 (.split 97 (.split 162 .leaf (.split 168 .leaf (.split 157 .leaf .leaf))) (.split 93 .leaf (.split 79 .leaf .leaf))) (.split 27 .leaf .leaf))) .leaf)) (.split 139 .leaf (.split 163 .leaf (.split 211 .leaf (.split 259 .leaf .leaf))))) (.split 32 .leaf (.split 74 .leaf .leaf))))) .leaf)))) (.split 110 .leaf (.split 188 .leaf .leaf)))

private def part45 : CaseTree :=
  (.split 242 (.split 212 (.split 155 .leaf (.split 137 .leaf (.split 173 (.split 119 (.split 122 .leaf (.split 140 .leaf (.split 131 (.split 98 .leaf (.split 86 part44 (.split 110 .leaf (.split 116 .leaf .leaf)))) (.split 143 .leaf .leaf)))) (.split 122 .leaf (.split 131 .leaf (.split 140 .leaf (.split 152 .leaf (.split 143 .leaf .leaf)))))) (.split 191 .leaf (.split 218 .leaf (.split 254 .leaf .leaf)))))) (.split 220 .leaf (.split 228 .leaf (.split 232 .leaf (.split 244 .leaf (.split 240 .leaf (.split 256 .leaf .leaf))))))) (.split 227 .leaf (.split 239 .leaf (.split 233 .leaf (.split 254 .leaf (.split 260 .leaf (.split 251 .leaf .leaf)))))))

private def part46 : CaseTree :=
  (.split 151 (.split 113 .leaf (.split 123 (.split 178 (.split 226 (.split 134 (.split 169 .leaf (.split 141 (.split 165 (.split 198 .leaf (.split 187 .leaf .leaf)) (.split 181 .leaf .leaf)) (.split 211 .leaf (.split 246 .leaf .leaf)))) (.split 169 .leaf (.split 141 .leaf (.split 211 .leaf .leaf)))) (.split 244 .leaf (.split 246 .leaf (.split 222 .leaf (.split 248 .leaf .leaf))))) (.split 168 .leaf (.split 188 .leaf (.split 208 .leaf (.split 198 .leaf .leaf))))) (.split 133 .leaf .leaf))) (.split 159 .leaf (.split 191 .leaf (.split 207 .leaf .leaf))))

private def part47 : CaseTree :=
  (.split 235 (.split 216 (.split 206 .leaf (.split 218 .leaf (.split 215 .leaf (.split 227 (.split 182 (.split 193 .leaf (.split 201 (.split 143 .leaf part46) (.split 211 .leaf (.split 207 .leaf (.split 213 .leaf (.split 217 .leaf .leaf)))))) (.split 173 .leaf (.split 188 .leaf (.split 194 .leaf (.split 185 .leaf (.split 191 .leaf .leaf)))))) (.split 224 .leaf (.split 230 .leaf .leaf)))))) (.split 224 .leaf (.split 228 .leaf (.split 248 .leaf (.split 244 .leaf (.split 256 .leaf (.split 260 .leaf .leaf))))))) (.split 244 .leaf (.split 246 .leaf (.split 237 .leaf .leaf))))

private def part48 : CaseTree :=
  (.split 218 .leaf (.split 228 (.split 199 (.split 145 .leaf (.split 155 .leaf (.split 185 .leaf (.split 190 (.split 110 .leaf (.split 135 .leaf (.split 125 (.split 68 .leaf (.split 85 (.split 126 .leaf (.split 156 (.split 158 (.split 182 .leaf (.split 176 .leaf .leaf)) (.split 193 .leaf .leaf)) (.split 138 .leaf (.split 132 .leaf .leaf)))) (.split 34 .leaf .leaf))) (.split 115 .leaf .leaf)))) .leaf)))) (.split 193 .leaf (.split 211 .leaf .leaf))) (.split 248 .leaf (.split 240 .leaf (.split 230 .leaf (.split 234 .leaf .leaf))))))

private def part49 : CaseTree :=
  (.split 250 (.split 213 .leaf (.split 217 .leaf (.split 221 .leaf (.split 233 (.split 197 (.split 214 (.split 220 .leaf (.split 219 part48 (.split 228 .leaf (.split 223 .leaf (.split 218 .leaf (.split 226 .leaf (.split 230 .leaf .leaf))))))) (.split 220 .leaf (.split 219 .leaf (.split 228 .leaf (.split 218 .leaf (.split 226 .leaf (.split 223 .leaf .leaf))))))) (.split 207 .leaf (.split 202 .leaf (.split 212 .leaf (.split 237 .leaf (.split 257 .leaf .leaf)))))) (.split 237 .leaf (.split 253 .leaf (.split 257 .leaf .leaf))))))) (.split 253 .leaf (.split 256 .leaf (.split 259 .leaf .leaf))))

private def part50 : CaseTree :=
  (.split 240 .leaf (.split 244 .leaf (.split 252 .leaf (.split 256 (.split 226 (.split 207 .leaf (.split 204 .leaf (.split 210 (.split 188 (.split 217 (.split 183 (.split 187 (.split 112 (.split 209 .leaf (.split 219 (.split 165 .leaf (.split 158 .leaf .leaf)) .leaf)) (.split 255 .leaf .leaf)) (.split 180 .leaf (.split 215 .leaf .leaf))) (.split 189 .leaf (.split 219 .leaf (.split 255 .leaf .leaf)))) (.split 227 .leaf .leaf)) (.split 192 .leaf .leaf)) (.split 219 .leaf .leaf)))) (.split 230 .leaf .leaf)) (.split 260 .leaf .leaf)))))

private def part51 : CaseTree :=
  (.split 182 (.split 201 .leaf (.split 196 .leaf (.split 211 (.split 171 .leaf (.split 185 .leaf (.split 178 .leaf (.split 199 .leaf (.split 206 (.split 135 .leaf (.split 126 (.split 189 .leaf (.split 197 .leaf (.split 200 (.split 183 (.split 157 (.split 169 .leaf (.split 208 .leaf (.split 205 .leaf .leaf))) (.split 169 .leaf .leaf)) (.split 179 .leaf .leaf)) .leaf))) (.split 189 .leaf .leaf))) .leaf))))) (.split 206 .leaf (.split 221 .leaf (.split 226 .leaf (.split 231 .leaf .leaf))))))) (.split 177 .leaf (.split 187 .leaf (.split 197 .leaf (.split 202 .leaf (.split 217 .leaf .leaf))))))

private def part52 : CaseTree :=
  (.split 202 (.split 193 (.split 176 (.split 180 (.split 118 .leaf (.split 88 (.split 110 .leaf (.split 86 .leaf (.split 78 .leaf (.split 182 (.split 175 .leaf (.split 186 (.split 147 (.split 122 .leaf (.split 90 .leaf (.split 130 .leaf .leaf))) (.split 163 .leaf .leaf)) .leaf)) .leaf)))) (.split 148 .leaf (.split 168 .leaf .leaf)))) (.split 166 .leaf (.split 201 .leaf (.split 194 .leaf (.split 222 .leaf .leaf))))) (.split 162 .leaf (.split 169 .leaf (.split 225 .leaf .leaf)))) (.split 178 .leaf (.split 203 .leaf .leaf))) (.split 217 .leaf (.split 222 .leaf (.split 237 .leaf .leaf))))

private def part53 : CaseTree :=
  (.split 195 .leaf (.split 200 .leaf (.split 210 .leaf (.split 220 .leaf (.split 215 (.split 177 .leaf (.split 183 (.split 216 .leaf (.split 228 .leaf (.split 234 .leaf (.split 252 .leaf (.split 231 (.split 196 .leaf (.split 192 .leaf (.split 212 (.split 178 (.split 157 .leaf (.split 181 (.split 194 (.split 156 .leaf (.split 174 .leaf .leaf)) (.split 186 .leaf .leaf)) .leaf)) (.split 185 .leaf (.split 248 .leaf .leaf))) (.split 236 .leaf .leaf)))) .leaf))))) (.split 201 .leaf (.split 231 .leaf .leaf)))) (.split 230 .leaf .leaf))))))

private def part54 : CaseTree :=
  (.split 255 (.split 229 .leaf (.split 244 (.split 221 (.split 224 .leaf (.split 227 .leaf (.split 236 .leaf (.split 242 .leaf (.split 239 .leaf (.split 254 (.split 228 .leaf (.split 231 (.split 206 .leaf (.split 212 .leaf (.split 214 part52 (.split 216 .leaf (.split 222 .leaf (.split 220 .leaf .leaf)))))) (.split 237 .leaf (.split 240 .leaf .leaf)))) (.split 260 .leaf .leaf))))))) (.split 217 .leaf (.split 225 .leaf (.split 237 .leaf .leaf)))) (.split 250 .leaf (.split 256 .leaf (.split 259 .leaf .leaf))))) (.split 259 (.split 213 .leaf (.split 221 .leaf (.split 217 .leaf (.split 225 .leaf (.split 229 .leaf (.split 233 (.split 244 .leaf (.split 242 (.split 205 .leaf (.split 211 (.split 190 .leaf part53) (.split 220 .leaf (.split 214 .leaf (.split 223 .leaf (.split 232 .leaf (.split 235 .leaf .leaf))))))) (.split 248 .leaf (.split 250 .leaf (.split 239 .leaf (.split 252 .leaf .leaf)))))) (.split 237 .leaf .leaf))))))) .leaf))

private def part55 : CaseTree :=
  (.split 253 (.split 236 .leaf (.split 235 .leaf (.split 239 (.split 196 .leaf (.split 201 .leaf (.split 206 (.split 216 .leaf (.split 212 .leaf (.split 224 .leaf part50))) (.split 216 .leaf (.split 211 .leaf (.split 226 .leaf (.split 221 .leaf (.split 256 .leaf .leaf)))))))) (.split 237 .leaf (.split 240 .leaf (.split 242 .leaf (.split 244 .leaf (.split 246 .leaf (.split 250 .leaf .leaf))))))))) (.split 257 (.split 229 .leaf (.split 232 .leaf (.split 235 (.split 240 .leaf (.split 237 .leaf (.split 244 .leaf (.split 242 .leaf (.split 248 .leaf (.split 252 .leaf (.split 250 (.split 216 .leaf (.split 224 (.split 207 .leaf (.split 210 .leaf (.split 219 (.split 172 .leaf part51) (.split 231 .leaf (.split 228 .leaf (.split 234 .leaf .leaf)))))) (.split 228 .leaf (.split 260 .leaf .leaf)))) .leaf))))))) (.split 244 .leaf (.split 250 .leaf .leaf))))) part54))

private def part56 : CaseTree :=
  (.split 247 (.split 213 .leaf (.split 221 (.split 178 .leaf (.split 171 .leaf (.split 192 .leaf (.split 185 (.split 224 .leaf part45) (.split 199 .leaf (.split 206 .leaf (.split 220 .leaf (.split 227 .leaf (.split 255 .leaf .leaf))))))))) (.split 225 .leaf (.split 217 .leaf (.split 229 .leaf (.split 233 .leaf (.split 237 .leaf (.split 249 .leaf (.split 257 .leaf (.split 253 .leaf .leaf)))))))))) (.split 249 (.split 232 .leaf (.split 229 (.split 236 .leaf (.split 231 .leaf (.split 233 .leaf (.split 234 .leaf (.split 242 .leaf part47))))) (.split 235 .leaf (.split 244 .leaf (.split 250 .leaf (.split 256 .leaf (.split 253 .leaf (.split 259 .leaf .leaf)))))))) (.split 251 (.split 229 .leaf (.split 232 .leaf (.split 235 .leaf part49))) part55)))

private def part57 : CaseTree :=
  (.split 197 (.split 230 .leaf (.split 254 .leaf (.split 242 .leaf (.split 227 .leaf (.split 260 .leaf (.split 245 (.split 122 .leaf (.split 140 .leaf (.split 194 (.split 183 .leaf (.split 199 (.split 150 .leaf (.split 160 .leaf (.split 250 (.split 165 .leaf (.split 155 (.split 171 (.split 146 .leaf (.split 147 (.split 137 (.split 156 .leaf (.split 226 .leaf .leaf)) (.split 193 .leaf .leaf)) .leaf)) (.split 147 .leaf .leaf)) .leaf)) .leaf))) (.split 207 .leaf .leaf))) (.split 185 .leaf .leaf)))) .leaf)))))) (.split 202 .leaf (.split 207 .leaf (.split 227 .leaf (.split 242 .leaf .leaf)))))

private def part58 : CaseTree :=
  (.split 212 .leaf (.split 224 .leaf (.split 220 .leaf (.split 216 .leaf (.split 232 .leaf (.split 228 .leaf (.split 248 .leaf (.split 252 .leaf (.split 256 (.split 218 (.split 188 (.split 235 part57 (.split 227 .leaf (.split 229 .leaf (.split 225 .leaf (.split 226 .leaf (.split 231 .leaf (.split 230 .leaf .leaf))))))) (.split 196 .leaf (.split 192 .leaf (.split 200 .leaf (.split 204 .leaf .leaf))))) (.split 230 .leaf (.split 226 .leaf (.split 222 .leaf (.split 242 .leaf (.split 238 .leaf .leaf)))))) (.split 260 .leaf .leaf))))))))))

private def part59 : CaseTree :=
  (.split 88 (.split 202 .leaf (.split 207 .leaf (.split 206 .leaf (.split 205 .leaf (.split 211 .leaf (.split 212 (.split 174 (.split 195 .leaf (.split 199 (.split 190 (.split 241 .leaf (.split 232 .leaf (.split 238 (.split 161 .leaf (.split 179 .leaf .leaf)) .leaf))) (.split 200 .leaf (.split 255 .leaf .leaf))) (.split 200 .leaf (.split 209 .leaf .leaf)))) (.split 195 .leaf (.split 160 .leaf (.split 209 .leaf .leaf)))) (.split 209 .leaf (.split 215 .leaf .leaf)))))))) (.split 128 .leaf (.split 58 .leaf (.split 78 .leaf (.split 138 .leaf .leaf)))))

private def part60 : CaseTree :=
  (.split 221 (.split 208 .leaf (.split 198 .leaf (.split 193 .leaf (.split 203 .leaf (.split 218 .leaf (.split 223 .leaf (.split 228 (.split 153 .leaf (.split 123 .leaf (.split 143 .leaf (.split 113 .leaf (.split 133 (.split 158 .leaf (.split 148 .leaf (.split 168 .leaf (.split 163 .leaf (.split 188 .leaf (.split 173 (.split 108 .leaf (.split 98 .leaf part59)) .leaf)))))) (.split 163 .leaf (.split 173 .leaf .leaf))))))) (.split 238 .leaf (.split 253 .leaf .leaf))))))))) (.split 225 .leaf (.split 229 .leaf (.split 237 .leaf (.split 241 .leaf (.split 245 .leaf (.split 249 .leaf (.split 257 .leaf (.split 253 .leaf .leaf)))))))))

private def part61 : CaseTree :=
  (.split 116 .leaf (.split 136 (.split 188 (.split 133 .leaf (.split 140 .leaf (.split 154 (.split 39 (.split 110 .leaf (.split 80 .leaf (.split 170 .leaf (.split 200 (.split 60 (.split 115 (.split 85 .leaf (.split 46 .leaf .leaf)) (.split 105 .leaf (.split 135 .leaf .leaf))) (.split 50 .leaf .leaf)) .leaf)))) (.split 22 .leaf (.split 5 .leaf .leaf))) (.split 224 .leaf .leaf)))) (.split 200 .leaf (.split 202 .leaf (.split 208 .leaf .leaf)))) (.split 126 .leaf (.split 146 .leaf (.split 176 .leaf (.split 166 .leaf .leaf))))))

private def part62 : CaseTree :=
  (.split 201 (.split 218 (.split 180 .leaf (.split 186 .leaf (.split 198 .leaf (.split 204 .leaf (.split 216 .leaf (.split 222 .leaf (.split 234 .leaf (.split 252 (.split 156 .leaf (.split 168 .leaf (.split 162 .leaf (.split 174 (.split 132 .leaf (.split 141 .leaf (.split 159 part61 (.split 195 .leaf (.split 249 .leaf .leaf))))) .leaf)))) .leaf)))))))) (.split 214 .leaf (.split 222 .leaf (.split 226 .leaf (.split 234 .leaf (.split 242 .leaf (.split 254 .leaf (.split 250 .leaf .leaf)))))))) (.split 211 .leaf (.split 216 .leaf (.split 221 .leaf (.split 226 .leaf (.split 236 .leaf (.split 241 .leaf .leaf)))))))

private def part63 : CaseTree :=
  (.split 116 .leaf (.split 140 .leaf (.split 124 (.split 200 .leaf (.split 184 .leaf (.split 208 (.split 176 (.split 195 (.split 165 .leaf (.split 207 .leaf (.split 242 (.split 158 (.split 129 .leaf (.split 210 .leaf (.split 219 (.split 120 (.split 111 .leaf (.split 155 .leaf .leaf)) (.split 130 .leaf .leaf)) .leaf))) (.split 198 .leaf (.split 222 .leaf .leaf))) (.split 249 .leaf .leaf)))) (.split 210 .leaf (.split 225 .leaf .leaf))) (.split 194 .leaf .leaf)) (.split 224 .leaf (.split 232 .leaf .leaf))))) (.split 132 .leaf .leaf))))

private def part64 : CaseTree :=
  (.split 228 .leaf (.split 234 (.split 196 .leaf (.split 201 .leaf (.split 211 (.split 213 (.split 172 .leaf (.split 156 .leaf (.split 164 .leaf (.split 180 .leaf (.split 204 .leaf (.split 252 part63 (.split 260 .leaf .leaf))))))) (.split 217 .leaf (.split 225 .leaf (.split 233 .leaf (.split 229 .leaf (.split 245 .leaf (.split 249 .leaf (.split 253 .leaf .leaf)))))))) (.split 206 .leaf (.split 216 .leaf (.split 226 .leaf (.split 236 .leaf (.split 251 .leaf .leaf)))))))) (.split 249 .leaf (.split 252 .leaf (.split 255 .leaf .leaf)))))

private def part65 : CaseTree :=
  (.split 232 (.split 183 .leaf (.split 201 .leaf (.split 213 .leaf (.split 219 .leaf (.split 249 (.split 209 (.split 198 (.split 165 (.split 180 .leaf (.split 173 (.split 199 (.split 171 .leaf (.split 163 (.split 156 (.split 175 .leaf (.split 185 .leaf .leaf)) (.split 196 .leaf .leaf)) (.split 179 .leaf .leaf))) (.split 179 .leaf .leaf)) (.split 194 .leaf .leaf))) (.split 171 .leaf (.split 153 .leaf .leaf))) (.split 210 .leaf (.split 216 .leaf .leaf))) (.split 211 .leaf (.split 217 .leaf .leaf))) .leaf))))) (.split 234 .leaf .leaf))

private def part66 : CaseTree :=
  (.split 218 (.split 237 .leaf (.split 233 .leaf (.split 241 (.split 224 .leaf (.split 227 .leaf (.split 239 .leaf (.split 236 .leaf (.split 242 .leaf (.split 251 .leaf (.split 257 .leaf (.split 254 .leaf (.split 260 (.split 221 .leaf (.split 225 .leaf (.split 231 .leaf (.split 228 .leaf part65)))) .leaf))))))))) (.split 232 .leaf (.split 239 .leaf (.split 234 .leaf (.split 236 .leaf (.split 238 .leaf (.split 247 .leaf (.split 242 .leaf .leaf)))))))))) (.split 210 .leaf (.split 214 .leaf (.split 222 .leaf (.split 230 .leaf (.split 234 .leaf (.split 238 .leaf (.split 242 .leaf (.split 250 .leaf (.split 254 .leaf .leaf))))))))))

private def part67 : CaseTree :=
  (.split 258 (.split 245 (.split 229 .leaf (.split 235 (.split 216 .leaf part40) (.split 244 .leaf (.split 247 .leaf (.split 256 .leaf (.split 250 .leaf (.split 253 .leaf (.split 259 .leaf .leaf)))))))) (.split 243 (.split 229 .leaf part43) part56)) (.split 259 (.split 246 (.split 213 part58 part60) (.split 244 (.split 228 .leaf (.split 231 .leaf (.split 237 (.split 206 .leaf part62) (.split 234 .leaf (.split 249 .leaf (.split 255 .leaf (.split 252 .leaf .leaf))))))) (.split 248 (.split 231 .leaf part64) (.split 252 part66 (.split 250 .leaf (.split 254 .leaf (.split 256 .leaf (.split 260 .leaf .leaf)))))))) (.split 260 .leaf .leaf)))

private def part68 : CaseTree :=
  (.split 261 (.split 248 (.split 229 (.split 165 (.split 190 .leaf (.split 170 .leaf part3)) (.split 170 part7 (.split 175 .leaf (.split 195 .leaf part12)))) part38) (.split 246 .leaf (.split 250 .leaf (.split 252 .leaf (.split 254 .leaf (.split 256 .leaf (.split 258 .leaf (.split 260 .leaf (.split 262 .leaf (.split 264 .leaf (.split 266 .leaf (.split 268 .leaf (.split 270 .leaf (.split 272 .leaf (.split 274 .leaf .leaf))))))))))))))) (.split 262 .leaf (.split 263 .leaf (.split 264 .leaf (.split 265 .leaf (.split 266 .leaf (.split 267 .leaf (.split 268 .leaf (.split 269 .leaf (.split 270 .leaf (.split 271 .leaf (.split 272 .leaf (.split 273 .leaf (.split 274 .leaf (.split 275 part67 .leaf)))))))))))))))

/-- W02's exact signed-trie decomposition, with both sides present at every historical split. -/
def historicalTree : CaseTree :=
  part68

theorem exact_terminal_count : leaves historicalTree = 2191 := by decide +kernel

theorem exactly_one_matching_terminal (f : Nat → Bool) :
    ∃ cube, cube ∈ historicalTree.guards [] ∧ Matches f cube ∧
      ∀ other ∈ historicalTree.guards [], Matches f other → other = cube := by
  have hempty : Matches f [] := by intro l hl; simp at hl
  obtain ⟨hmem, hsat⟩ := chosen historicalTree f [] hempty
  exact ⟨historicalTree.choose f [], hmem, hsat, fun other hmatch h => only_chosen historicalTree f [] other hmatch h⟩

end Green17Historical

#print axioms Green17Historical.exact_terminal_count
#print axioms Green17Historical.exactly_one_matching_terminal
