import Init

/-! Size-independent finite certificates for the original four-color projective
contour recursion. A cut joins the two translation-neighbor states at their
shared rotation edge. The cardinal estimates follow from signed integer
weights, so they also apply with arbitrary unsolved cut subtrees. -/

set_option maxHeartbeats 10000000
set_option maxRecDepth 12000

namespace CayleyGrowth.UnboundedContour

private def mainTable : Array Int := #[0,0,6,6,6,0,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,4,6,6,4,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,4,6,6,6,6,6,6,6,6,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,4,4,4,6,5,5,5,5,6,5,5,5,5,6,6,6,6,6,6,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,5,5,6,5,4,5,5,6,5,4,5,5,6,5,4,5,5,6,5,6,6,6,6,6,6,(-2),1,1,1,6,1,2,2,2,6,1,2,2,2,6,1,2,2,2,6,6,6,6,6,6,6,2,2,2,6,6,5,5,5,6,6,5,5,5,6,6,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,2,5,5,5,6,2,5,5,5,6,2,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
private def terminalTable : Array Int := #[0,0,6,6,6,0,0,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,6,4,6,6,4,6,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,4,6,6,6,6,6,6,6,6,4,4,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,4,4,4,6,5,5,5,5,6,5,5,5,5,6,6,6,6,6,6,5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,4,5,5,6,5,4,5,5,6,5,4,5,5,6,5,4,5,5,6,5,6,6,6,6,6,6,(-2),1,1,1,6,1,2,2,2,6,1,2,2,2,6,1,2,2,2,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6]
def potential (terminal : Bool) (z : Nat) : Int :=
  if terminal then terminalTable[z]! else mainTable[z]!

private def state (a b u v : Nat) := ((a*4+b)*5+u)*5+v
private def flag (a b : Nat) := if a==2 && b != 1 then 4 else a
private def decode (u : Nat) := if u==4 then 2 else u
private def dart (a b u v : Nat) : Bool :=
  let sees := fun c => b==c || decode u==c || decode v==c
  if a==0 then !(sees 2 || sees 3)
  else if a==1 then sees 0 && sees 2 && !(sees 3) && !(u==4 && v==4)
  else if a==2 then sees 1 && !(sees 0)
  else !(sees 0 || sees 1)

def weight (a : Nat) : Int := if a==1 then 4 else if a==2 then -3 else if a==3 then 1 else 0

structure Step where
  legal : Bool
  allTerminal : Bool
  left : Nat
  right : Nat
  cost : Int

def branch (z t : Nat) : Step :=
  let a:=z/100
  let b:=z/25%4
  let u:=z/5%5
  let v:=z%5
  let c:=t/64
  let d:=t/16%4
  let e:=t/4%4
  let f:=t%4
  ⟨dart a b u (flag f e) && dart b a v (flag c d),
   a != 3 && b != 3 && c != 3 && d != 3 && e != 3 && f != 3,
   state c d (flag b a) (flag e f),state e f (flag d c) (flag a b),weight a+weight b⟩

private theorem andParts {p q : Bool} (h : (p && q) = true) : p = true ∧ q = true := by
  cases p <;> cases q <;> simp_all

private def oneStep (z t : Nat) : Bool :=
  let r:=branch z t
  (!r.legal || decide (potential false z ≤ r.cost+potential false r.left+potential false r.right)) &&
  (!r.legal || !r.allTerminal || decide (potential true z ≤ r.cost+potential true r.left+potential true r.right))

def cutTest (z k : Nat) : Bool :=
  let a:=z/100
  let b:=z/25%4
  let u:=z/5%5
  let v:=z%5
  let x:=k/5
  let y:=k%5
  let good:=dart a b u x && dart b a v y
  let term:=a != 3 && b != 3 && u != 3 && v != 3 && x != 3 && y != 3
  let w:=weight a+weight b
  let gap:=fun mode => potential mode z + max (potential mode (state a b x y))
    (potential mode (state b a y x)) - w
  (!good || decide (gap false ≤ 10)) && (!good || !term || decide (gap true ≤ 8))

private def row (z : Nat) : Bool :=
  (List.range 256).all (oneStep z) && (List.range 25).all (cutTest z)
private theorem row_0 : row 0 = true := by decide
private theorem row_1 : row 1 = true := by decide
private theorem row_2 : row 2 = true := by decide
private theorem row_3 : row 3 = true := by decide
private theorem row_4 : row 4 = true := by decide
private theorem row_5 : row 5 = true := by decide
private theorem row_6 : row 6 = true := by decide
private theorem row_7 : row 7 = true := by decide
private theorem row_8 : row 8 = true := by decide
private theorem row_9 : row 9 = true := by decide
private theorem row_10 : row 10 = true := by decide
private theorem row_11 : row 11 = true := by decide
private theorem row_12 : row 12 = true := by decide
private theorem row_13 : row 13 = true := by decide
private theorem row_14 : row 14 = true := by decide
private theorem row_15 : row 15 = true := by decide
private theorem row_16 : row 16 = true := by decide
private theorem row_17 : row 17 = true := by decide
private theorem row_18 : row 18 = true := by decide
private theorem row_19 : row 19 = true := by decide
private theorem row_20 : row 20 = true := by decide
private theorem row_21 : row 21 = true := by decide
private theorem row_22 : row 22 = true := by decide
private theorem row_23 : row 23 = true := by decide
private theorem row_24 : row 24 = true := by decide
private theorem row_25 : row 25 = true := by decide
private theorem row_26 : row 26 = true := by decide
private theorem row_27 : row 27 = true := by decide
private theorem row_28 : row 28 = true := by decide
private theorem row_29 : row 29 = true := by decide
private theorem row_30 : row 30 = true := by decide
private theorem row_31 : row 31 = true := by decide
private theorem row_32 : row 32 = true := by decide
private theorem row_33 : row 33 = true := by decide
private theorem row_34 : row 34 = true := by decide
private theorem row_35 : row 35 = true := by decide
private theorem row_36 : row 36 = true := by decide
private theorem row_37 : row 37 = true := by decide
private theorem row_38 : row 38 = true := by decide
private theorem row_39 : row 39 = true := by decide
private theorem row_40 : row 40 = true := by decide
private theorem row_41 : row 41 = true := by decide
private theorem row_42 : row 42 = true := by decide
private theorem row_43 : row 43 = true := by decide
private theorem row_44 : row 44 = true := by decide
private theorem row_45 : row 45 = true := by decide
private theorem row_46 : row 46 = true := by decide
private theorem row_47 : row 47 = true := by decide
private theorem row_48 : row 48 = true := by decide
private theorem row_49 : row 49 = true := by decide
private theorem row_50 : row 50 = true := by decide
private theorem row_51 : row 51 = true := by decide
private theorem row_52 : row 52 = true := by decide
private theorem row_53 : row 53 = true := by decide
private theorem row_54 : row 54 = true := by decide
private theorem row_55 : row 55 = true := by decide
private theorem row_56 : row 56 = true := by decide
private theorem row_57 : row 57 = true := by decide
private theorem row_58 : row 58 = true := by decide
private theorem row_59 : row 59 = true := by decide
private theorem row_60 : row 60 = true := by decide
private theorem row_61 : row 61 = true := by decide
private theorem row_62 : row 62 = true := by decide
private theorem row_63 : row 63 = true := by decide
private theorem row_64 : row 64 = true := by decide
private theorem row_65 : row 65 = true := by decide
private theorem row_66 : row 66 = true := by decide
private theorem row_67 : row 67 = true := by decide
private theorem row_68 : row 68 = true := by decide
private theorem row_69 : row 69 = true := by decide
private theorem row_70 : row 70 = true := by decide
private theorem row_71 : row 71 = true := by decide
private theorem row_72 : row 72 = true := by decide
private theorem row_73 : row 73 = true := by decide
private theorem row_74 : row 74 = true := by decide
private theorem row_75 : row 75 = true := by decide
private theorem row_76 : row 76 = true := by decide
private theorem row_77 : row 77 = true := by decide
private theorem row_78 : row 78 = true := by decide
private theorem row_79 : row 79 = true := by decide
private theorem row_80 : row 80 = true := by decide
private theorem row_81 : row 81 = true := by decide
private theorem row_82 : row 82 = true := by decide
private theorem row_83 : row 83 = true := by decide
private theorem row_84 : row 84 = true := by decide
private theorem row_85 : row 85 = true := by decide
private theorem row_86 : row 86 = true := by decide
private theorem row_87 : row 87 = true := by decide
private theorem row_88 : row 88 = true := by decide
private theorem row_89 : row 89 = true := by decide
private theorem row_90 : row 90 = true := by decide
private theorem row_91 : row 91 = true := by decide
private theorem row_92 : row 92 = true := by decide
private theorem row_93 : row 93 = true := by decide
private theorem row_94 : row 94 = true := by decide
private theorem row_95 : row 95 = true := by decide
private theorem row_96 : row 96 = true := by decide
private theorem row_97 : row 97 = true := by decide
private theorem row_98 : row 98 = true := by decide
private theorem row_99 : row 99 = true := by decide
private theorem row_100 : row 100 = true := by decide
private theorem row_101 : row 101 = true := by decide
private theorem row_102 : row 102 = true := by decide
private theorem row_103 : row 103 = true := by decide
private theorem row_104 : row 104 = true := by decide
private theorem row_105 : row 105 = true := by decide
private theorem row_106 : row 106 = true := by decide
private theorem row_107 : row 107 = true := by decide
private theorem row_108 : row 108 = true := by decide
private theorem row_109 : row 109 = true := by decide
private theorem row_110 : row 110 = true := by decide
private theorem row_111 : row 111 = true := by decide
private theorem row_112 : row 112 = true := by decide
private theorem row_113 : row 113 = true := by decide
private theorem row_114 : row 114 = true := by decide
private theorem row_115 : row 115 = true := by decide
private theorem row_116 : row 116 = true := by decide
private theorem row_117 : row 117 = true := by decide
private theorem row_118 : row 118 = true := by decide
private theorem row_119 : row 119 = true := by decide
private theorem row_120 : row 120 = true := by decide
private theorem row_121 : row 121 = true := by decide
private theorem row_122 : row 122 = true := by decide
private theorem row_123 : row 123 = true := by decide
private theorem row_124 : row 124 = true := by decide
private theorem row_125 : row 125 = true := by decide
private theorem row_126 : row 126 = true := by decide
private theorem row_127 : row 127 = true := by decide
private theorem row_128 : row 128 = true := by decide
private theorem row_129 : row 129 = true := by decide
private theorem row_130 : row 130 = true := by decide
private theorem row_131 : row 131 = true := by decide
private theorem row_132 : row 132 = true := by decide
private theorem row_133 : row 133 = true := by decide
private theorem row_134 : row 134 = true := by decide
private theorem row_135 : row 135 = true := by decide
private theorem row_136 : row 136 = true := by decide
private theorem row_137 : row 137 = true := by decide
private theorem row_138 : row 138 = true := by decide
private theorem row_139 : row 139 = true := by decide
private theorem row_140 : row 140 = true := by decide
private theorem row_141 : row 141 = true := by decide
private theorem row_142 : row 142 = true := by decide
private theorem row_143 : row 143 = true := by decide
private theorem row_144 : row 144 = true := by decide
private theorem row_145 : row 145 = true := by decide
private theorem row_146 : row 146 = true := by decide
private theorem row_147 : row 147 = true := by decide
private theorem row_148 : row 148 = true := by decide
private theorem row_149 : row 149 = true := by decide
private theorem row_150 : row 150 = true := by decide
private theorem row_151 : row 151 = true := by decide
private theorem row_152 : row 152 = true := by decide
private theorem row_153 : row 153 = true := by decide
private theorem row_154 : row 154 = true := by decide
private theorem row_155 : row 155 = true := by decide
private theorem row_156 : row 156 = true := by decide
private theorem row_157 : row 157 = true := by decide
private theorem row_158 : row 158 = true := by decide
private theorem row_159 : row 159 = true := by decide
private theorem row_160 : row 160 = true := by decide
private theorem row_161 : row 161 = true := by decide
private theorem row_162 : row 162 = true := by decide
private theorem row_163 : row 163 = true := by decide
private theorem row_164 : row 164 = true := by decide
private theorem row_165 : row 165 = true := by decide
private theorem row_166 : row 166 = true := by decide
private theorem row_167 : row 167 = true := by decide
private theorem row_168 : row 168 = true := by decide
private theorem row_169 : row 169 = true := by decide
private theorem row_170 : row 170 = true := by decide
private theorem row_171 : row 171 = true := by decide
private theorem row_172 : row 172 = true := by decide
private theorem row_173 : row 173 = true := by decide
private theorem row_174 : row 174 = true := by decide
private theorem row_175 : row 175 = true := by decide
private theorem row_176 : row 176 = true := by decide
private theorem row_177 : row 177 = true := by decide
private theorem row_178 : row 178 = true := by decide
private theorem row_179 : row 179 = true := by decide
private theorem row_180 : row 180 = true := by decide
private theorem row_181 : row 181 = true := by decide
private theorem row_182 : row 182 = true := by decide
private theorem row_183 : row 183 = true := by decide
private theorem row_184 : row 184 = true := by decide
private theorem row_185 : row 185 = true := by decide
private theorem row_186 : row 186 = true := by decide
private theorem row_187 : row 187 = true := by decide
private theorem row_188 : row 188 = true := by decide
private theorem row_189 : row 189 = true := by decide
private theorem row_190 : row 190 = true := by decide
private theorem row_191 : row 191 = true := by decide
private theorem row_192 : row 192 = true := by decide
private theorem row_193 : row 193 = true := by decide
private theorem row_194 : row 194 = true := by decide
private theorem row_195 : row 195 = true := by decide
private theorem row_196 : row 196 = true := by decide
private theorem row_197 : row 197 = true := by decide
private theorem row_198 : row 198 = true := by decide
private theorem row_199 : row 199 = true := by decide
private theorem row_200 : row 200 = true := by decide
private theorem row_201 : row 201 = true := by decide
private theorem row_202 : row 202 = true := by decide
private theorem row_203 : row 203 = true := by decide
private theorem row_204 : row 204 = true := by decide
private theorem row_205 : row 205 = true := by decide
private theorem row_206 : row 206 = true := by decide
private theorem row_207 : row 207 = true := by decide
private theorem row_208 : row 208 = true := by decide
private theorem row_209 : row 209 = true := by decide
private theorem row_210 : row 210 = true := by decide
private theorem row_211 : row 211 = true := by decide
private theorem row_212 : row 212 = true := by decide
private theorem row_213 : row 213 = true := by decide
private theorem row_214 : row 214 = true := by decide
private theorem row_215 : row 215 = true := by decide
private theorem row_216 : row 216 = true := by decide
private theorem row_217 : row 217 = true := by decide
private theorem row_218 : row 218 = true := by decide
private theorem row_219 : row 219 = true := by decide
private theorem row_220 : row 220 = true := by decide
private theorem row_221 : row 221 = true := by decide
private theorem row_222 : row 222 = true := by decide
private theorem row_223 : row 223 = true := by decide
private theorem row_224 : row 224 = true := by decide
private theorem row_225 : row 225 = true := by decide
private theorem row_226 : row 226 = true := by decide
private theorem row_227 : row 227 = true := by decide
private theorem row_228 : row 228 = true := by decide
private theorem row_229 : row 229 = true := by decide
private theorem row_230 : row 230 = true := by decide
private theorem row_231 : row 231 = true := by decide
private theorem row_232 : row 232 = true := by decide
private theorem row_233 : row 233 = true := by decide
private theorem row_234 : row 234 = true := by decide
private theorem row_235 : row 235 = true := by decide
private theorem row_236 : row 236 = true := by decide
private theorem row_237 : row 237 = true := by decide
private theorem row_238 : row 238 = true := by decide
private theorem row_239 : row 239 = true := by decide
private theorem row_240 : row 240 = true := by decide
private theorem row_241 : row 241 = true := by decide
private theorem row_242 : row 242 = true := by decide
private theorem row_243 : row 243 = true := by decide
private theorem row_244 : row 244 = true := by decide
private theorem row_245 : row 245 = true := by decide
private theorem row_246 : row 246 = true := by decide
private theorem row_247 : row 247 = true := by decide
private theorem row_248 : row 248 = true := by decide
private theorem row_249 : row 249 = true := by decide
private theorem row_250 : row 250 = true := by decide
private theorem row_251 : row 251 = true := by decide
private theorem row_252 : row 252 = true := by decide
private theorem row_253 : row 253 = true := by decide
private theorem row_254 : row 254 = true := by decide
private theorem row_255 : row 255 = true := by decide
private theorem row_256 : row 256 = true := by decide
private theorem row_257 : row 257 = true := by decide
private theorem row_258 : row 258 = true := by decide
private theorem row_259 : row 259 = true := by decide
private theorem row_260 : row 260 = true := by decide
private theorem row_261 : row 261 = true := by decide
private theorem row_262 : row 262 = true := by decide
private theorem row_263 : row 263 = true := by decide
private theorem row_264 : row 264 = true := by decide
private theorem row_265 : row 265 = true := by decide
private theorem row_266 : row 266 = true := by decide
private theorem row_267 : row 267 = true := by decide
private theorem row_268 : row 268 = true := by decide
private theorem row_269 : row 269 = true := by decide
private theorem row_270 : row 270 = true := by decide
private theorem row_271 : row 271 = true := by decide
private theorem row_272 : row 272 = true := by decide
private theorem row_273 : row 273 = true := by decide
private theorem row_274 : row 274 = true := by decide
private theorem row_275 : row 275 = true := by decide
private theorem row_276 : row 276 = true := by decide
private theorem row_277 : row 277 = true := by decide
private theorem row_278 : row 278 = true := by decide
private theorem row_279 : row 279 = true := by decide
private theorem row_280 : row 280 = true := by decide
private theorem row_281 : row 281 = true := by decide
private theorem row_282 : row 282 = true := by decide
private theorem row_283 : row 283 = true := by decide
private theorem row_284 : row 284 = true := by decide
private theorem row_285 : row 285 = true := by decide
private theorem row_286 : row 286 = true := by decide
private theorem row_287 : row 287 = true := by decide
private theorem row_288 : row 288 = true := by decide
private theorem row_289 : row 289 = true := by decide
private theorem row_290 : row 290 = true := by decide
private theorem row_291 : row 291 = true := by decide
private theorem row_292 : row 292 = true := by decide
private theorem row_293 : row 293 = true := by decide
private theorem row_294 : row 294 = true := by decide
private theorem row_295 : row 295 = true := by decide
private theorem row_296 : row 296 = true := by decide
private theorem row_297 : row 297 = true := by decide
private theorem row_298 : row 298 = true := by decide
private theorem row_299 : row 299 = true := by decide
private theorem row_300 : row 300 = true := by decide
private theorem row_301 : row 301 = true := by decide
private theorem row_302 : row 302 = true := by decide
private theorem row_303 : row 303 = true := by decide
private theorem row_304 : row 304 = true := by decide
private theorem row_305 : row 305 = true := by decide
private theorem row_306 : row 306 = true := by decide
private theorem row_307 : row 307 = true := by decide
private theorem row_308 : row 308 = true := by decide
private theorem row_309 : row 309 = true := by decide
private theorem row_310 : row 310 = true := by decide
private theorem row_311 : row 311 = true := by decide
private theorem row_312 : row 312 = true := by decide
private theorem row_313 : row 313 = true := by decide
private theorem row_314 : row 314 = true := by decide
private theorem row_315 : row 315 = true := by decide
private theorem row_316 : row 316 = true := by decide
private theorem row_317 : row 317 = true := by decide
private theorem row_318 : row 318 = true := by decide
private theorem row_319 : row 319 = true := by decide
private theorem row_320 : row 320 = true := by decide
private theorem row_321 : row 321 = true := by decide
private theorem row_322 : row 322 = true := by decide
private theorem row_323 : row 323 = true := by decide
private theorem row_324 : row 324 = true := by decide
private theorem row_325 : row 325 = true := by decide
private theorem row_326 : row 326 = true := by decide
private theorem row_327 : row 327 = true := by decide
private theorem row_328 : row 328 = true := by decide
private theorem row_329 : row 329 = true := by decide
private theorem row_330 : row 330 = true := by decide
private theorem row_331 : row 331 = true := by decide
private theorem row_332 : row 332 = true := by decide
private theorem row_333 : row 333 = true := by decide
private theorem row_334 : row 334 = true := by decide
private theorem row_335 : row 335 = true := by decide
private theorem row_336 : row 336 = true := by decide
private theorem row_337 : row 337 = true := by decide
private theorem row_338 : row 338 = true := by decide
private theorem row_339 : row 339 = true := by decide
private theorem row_340 : row 340 = true := by decide
private theorem row_341 : row 341 = true := by decide
private theorem row_342 : row 342 = true := by decide
private theorem row_343 : row 343 = true := by decide
private theorem row_344 : row 344 = true := by decide
private theorem row_345 : row 345 = true := by decide
private theorem row_346 : row 346 = true := by decide
private theorem row_347 : row 347 = true := by decide
private theorem row_348 : row 348 = true := by decide
private theorem row_349 : row 349 = true := by decide
private theorem row_350 : row 350 = true := by decide
private theorem row_351 : row 351 = true := by decide
private theorem row_352 : row 352 = true := by decide
private theorem row_353 : row 353 = true := by decide
private theorem row_354 : row 354 = true := by decide
private theorem row_355 : row 355 = true := by decide
private theorem row_356 : row 356 = true := by decide
private theorem row_357 : row 357 = true := by decide
private theorem row_358 : row 358 = true := by decide
private theorem row_359 : row 359 = true := by decide
private theorem row_360 : row 360 = true := by decide
private theorem row_361 : row 361 = true := by decide
private theorem row_362 : row 362 = true := by decide
private theorem row_363 : row 363 = true := by decide
private theorem row_364 : row 364 = true := by decide
private theorem row_365 : row 365 = true := by decide
private theorem row_366 : row 366 = true := by decide
private theorem row_367 : row 367 = true := by decide
private theorem row_368 : row 368 = true := by decide
private theorem row_369 : row 369 = true := by decide
private theorem row_370 : row 370 = true := by decide
private theorem row_371 : row 371 = true := by decide
private theorem row_372 : row 372 = true := by decide
private theorem row_373 : row 373 = true := by decide
private theorem row_374 : row 374 = true := by decide
private theorem row_375 : row 375 = true := by decide
private theorem row_376 : row 376 = true := by decide
private theorem row_377 : row 377 = true := by decide
private theorem row_378 : row 378 = true := by decide
private theorem row_379 : row 379 = true := by decide
private theorem row_380 : row 380 = true := by decide
private theorem row_381 : row 381 = true := by decide
private theorem row_382 : row 382 = true := by decide
private theorem row_383 : row 383 = true := by decide
private theorem row_384 : row 384 = true := by decide
private theorem row_385 : row 385 = true := by decide
private theorem row_386 : row 386 = true := by decide
private theorem row_387 : row 387 = true := by decide
private theorem row_388 : row 388 = true := by decide
private theorem row_389 : row 389 = true := by decide
private theorem row_390 : row 390 = true := by decide
private theorem row_391 : row 391 = true := by decide
private theorem row_392 : row 392 = true := by decide
private theorem row_393 : row 393 = true := by decide
private theorem row_394 : row 394 = true := by decide
private theorem row_395 : row 395 = true := by decide
private theorem row_396 : row 396 = true := by decide
private theorem row_397 : row 397 = true := by decide
private theorem row_398 : row 398 = true := by decide
private theorem row_399 : row 399 = true := by decide
private theorem first_0 (z : Nat) (hz : z < 0) : row z = true := by omega
private theorem first_1 (z : Nat) (hz : z < 1) : row z = true := by
  by_cases h : z = 0
  · subst z
    exact row_0
  · exact first_0 z (by omega)
private theorem first_2 (z : Nat) (hz : z < 2) : row z = true := by
  by_cases h : z = 1
  · subst z
    exact row_1
  · exact first_1 z (by omega)
private theorem first_3 (z : Nat) (hz : z < 3) : row z = true := by
  by_cases h : z = 2
  · subst z
    exact row_2
  · exact first_2 z (by omega)
private theorem first_4 (z : Nat) (hz : z < 4) : row z = true := by
  by_cases h : z = 3
  · subst z
    exact row_3
  · exact first_3 z (by omega)
private theorem first_5 (z : Nat) (hz : z < 5) : row z = true := by
  by_cases h : z = 4
  · subst z
    exact row_4
  · exact first_4 z (by omega)
private theorem first_6 (z : Nat) (hz : z < 6) : row z = true := by
  by_cases h : z = 5
  · subst z
    exact row_5
  · exact first_5 z (by omega)
private theorem first_7 (z : Nat) (hz : z < 7) : row z = true := by
  by_cases h : z = 6
  · subst z
    exact row_6
  · exact first_6 z (by omega)
private theorem first_8 (z : Nat) (hz : z < 8) : row z = true := by
  by_cases h : z = 7
  · subst z
    exact row_7
  · exact first_7 z (by omega)
private theorem first_9 (z : Nat) (hz : z < 9) : row z = true := by
  by_cases h : z = 8
  · subst z
    exact row_8
  · exact first_8 z (by omega)
private theorem first_10 (z : Nat) (hz : z < 10) : row z = true := by
  by_cases h : z = 9
  · subst z
    exact row_9
  · exact first_9 z (by omega)
private theorem first_11 (z : Nat) (hz : z < 11) : row z = true := by
  by_cases h : z = 10
  · subst z
    exact row_10
  · exact first_10 z (by omega)
private theorem first_12 (z : Nat) (hz : z < 12) : row z = true := by
  by_cases h : z = 11
  · subst z
    exact row_11
  · exact first_11 z (by omega)
private theorem first_13 (z : Nat) (hz : z < 13) : row z = true := by
  by_cases h : z = 12
  · subst z
    exact row_12
  · exact first_12 z (by omega)
private theorem first_14 (z : Nat) (hz : z < 14) : row z = true := by
  by_cases h : z = 13
  · subst z
    exact row_13
  · exact first_13 z (by omega)
private theorem first_15 (z : Nat) (hz : z < 15) : row z = true := by
  by_cases h : z = 14
  · subst z
    exact row_14
  · exact first_14 z (by omega)
private theorem first_16 (z : Nat) (hz : z < 16) : row z = true := by
  by_cases h : z = 15
  · subst z
    exact row_15
  · exact first_15 z (by omega)
private theorem first_17 (z : Nat) (hz : z < 17) : row z = true := by
  by_cases h : z = 16
  · subst z
    exact row_16
  · exact first_16 z (by omega)
private theorem first_18 (z : Nat) (hz : z < 18) : row z = true := by
  by_cases h : z = 17
  · subst z
    exact row_17
  · exact first_17 z (by omega)
private theorem first_19 (z : Nat) (hz : z < 19) : row z = true := by
  by_cases h : z = 18
  · subst z
    exact row_18
  · exact first_18 z (by omega)
private theorem first_20 (z : Nat) (hz : z < 20) : row z = true := by
  by_cases h : z = 19
  · subst z
    exact row_19
  · exact first_19 z (by omega)
private theorem first_21 (z : Nat) (hz : z < 21) : row z = true := by
  by_cases h : z = 20
  · subst z
    exact row_20
  · exact first_20 z (by omega)
private theorem first_22 (z : Nat) (hz : z < 22) : row z = true := by
  by_cases h : z = 21
  · subst z
    exact row_21
  · exact first_21 z (by omega)
private theorem first_23 (z : Nat) (hz : z < 23) : row z = true := by
  by_cases h : z = 22
  · subst z
    exact row_22
  · exact first_22 z (by omega)
private theorem first_24 (z : Nat) (hz : z < 24) : row z = true := by
  by_cases h : z = 23
  · subst z
    exact row_23
  · exact first_23 z (by omega)
private theorem first_25 (z : Nat) (hz : z < 25) : row z = true := by
  by_cases h : z = 24
  · subst z
    exact row_24
  · exact first_24 z (by omega)
private theorem first_26 (z : Nat) (hz : z < 26) : row z = true := by
  by_cases h : z = 25
  · subst z
    exact row_25
  · exact first_25 z (by omega)
private theorem first_27 (z : Nat) (hz : z < 27) : row z = true := by
  by_cases h : z = 26
  · subst z
    exact row_26
  · exact first_26 z (by omega)
private theorem first_28 (z : Nat) (hz : z < 28) : row z = true := by
  by_cases h : z = 27
  · subst z
    exact row_27
  · exact first_27 z (by omega)
private theorem first_29 (z : Nat) (hz : z < 29) : row z = true := by
  by_cases h : z = 28
  · subst z
    exact row_28
  · exact first_28 z (by omega)
private theorem first_30 (z : Nat) (hz : z < 30) : row z = true := by
  by_cases h : z = 29
  · subst z
    exact row_29
  · exact first_29 z (by omega)
private theorem first_31 (z : Nat) (hz : z < 31) : row z = true := by
  by_cases h : z = 30
  · subst z
    exact row_30
  · exact first_30 z (by omega)
private theorem first_32 (z : Nat) (hz : z < 32) : row z = true := by
  by_cases h : z = 31
  · subst z
    exact row_31
  · exact first_31 z (by omega)
private theorem first_33 (z : Nat) (hz : z < 33) : row z = true := by
  by_cases h : z = 32
  · subst z
    exact row_32
  · exact first_32 z (by omega)
private theorem first_34 (z : Nat) (hz : z < 34) : row z = true := by
  by_cases h : z = 33
  · subst z
    exact row_33
  · exact first_33 z (by omega)
private theorem first_35 (z : Nat) (hz : z < 35) : row z = true := by
  by_cases h : z = 34
  · subst z
    exact row_34
  · exact first_34 z (by omega)
private theorem first_36 (z : Nat) (hz : z < 36) : row z = true := by
  by_cases h : z = 35
  · subst z
    exact row_35
  · exact first_35 z (by omega)
private theorem first_37 (z : Nat) (hz : z < 37) : row z = true := by
  by_cases h : z = 36
  · subst z
    exact row_36
  · exact first_36 z (by omega)
private theorem first_38 (z : Nat) (hz : z < 38) : row z = true := by
  by_cases h : z = 37
  · subst z
    exact row_37
  · exact first_37 z (by omega)
private theorem first_39 (z : Nat) (hz : z < 39) : row z = true := by
  by_cases h : z = 38
  · subst z
    exact row_38
  · exact first_38 z (by omega)
private theorem first_40 (z : Nat) (hz : z < 40) : row z = true := by
  by_cases h : z = 39
  · subst z
    exact row_39
  · exact first_39 z (by omega)
private theorem first_41 (z : Nat) (hz : z < 41) : row z = true := by
  by_cases h : z = 40
  · subst z
    exact row_40
  · exact first_40 z (by omega)
private theorem first_42 (z : Nat) (hz : z < 42) : row z = true := by
  by_cases h : z = 41
  · subst z
    exact row_41
  · exact first_41 z (by omega)
private theorem first_43 (z : Nat) (hz : z < 43) : row z = true := by
  by_cases h : z = 42
  · subst z
    exact row_42
  · exact first_42 z (by omega)
private theorem first_44 (z : Nat) (hz : z < 44) : row z = true := by
  by_cases h : z = 43
  · subst z
    exact row_43
  · exact first_43 z (by omega)
private theorem first_45 (z : Nat) (hz : z < 45) : row z = true := by
  by_cases h : z = 44
  · subst z
    exact row_44
  · exact first_44 z (by omega)
private theorem first_46 (z : Nat) (hz : z < 46) : row z = true := by
  by_cases h : z = 45
  · subst z
    exact row_45
  · exact first_45 z (by omega)
private theorem first_47 (z : Nat) (hz : z < 47) : row z = true := by
  by_cases h : z = 46
  · subst z
    exact row_46
  · exact first_46 z (by omega)
private theorem first_48 (z : Nat) (hz : z < 48) : row z = true := by
  by_cases h : z = 47
  · subst z
    exact row_47
  · exact first_47 z (by omega)
private theorem first_49 (z : Nat) (hz : z < 49) : row z = true := by
  by_cases h : z = 48
  · subst z
    exact row_48
  · exact first_48 z (by omega)
private theorem first_50 (z : Nat) (hz : z < 50) : row z = true := by
  by_cases h : z = 49
  · subst z
    exact row_49
  · exact first_49 z (by omega)
private theorem first_51 (z : Nat) (hz : z < 51) : row z = true := by
  by_cases h : z = 50
  · subst z
    exact row_50
  · exact first_50 z (by omega)
private theorem first_52 (z : Nat) (hz : z < 52) : row z = true := by
  by_cases h : z = 51
  · subst z
    exact row_51
  · exact first_51 z (by omega)
private theorem first_53 (z : Nat) (hz : z < 53) : row z = true := by
  by_cases h : z = 52
  · subst z
    exact row_52
  · exact first_52 z (by omega)
private theorem first_54 (z : Nat) (hz : z < 54) : row z = true := by
  by_cases h : z = 53
  · subst z
    exact row_53
  · exact first_53 z (by omega)
private theorem first_55 (z : Nat) (hz : z < 55) : row z = true := by
  by_cases h : z = 54
  · subst z
    exact row_54
  · exact first_54 z (by omega)
private theorem first_56 (z : Nat) (hz : z < 56) : row z = true := by
  by_cases h : z = 55
  · subst z
    exact row_55
  · exact first_55 z (by omega)
private theorem first_57 (z : Nat) (hz : z < 57) : row z = true := by
  by_cases h : z = 56
  · subst z
    exact row_56
  · exact first_56 z (by omega)
private theorem first_58 (z : Nat) (hz : z < 58) : row z = true := by
  by_cases h : z = 57
  · subst z
    exact row_57
  · exact first_57 z (by omega)
private theorem first_59 (z : Nat) (hz : z < 59) : row z = true := by
  by_cases h : z = 58
  · subst z
    exact row_58
  · exact first_58 z (by omega)
private theorem first_60 (z : Nat) (hz : z < 60) : row z = true := by
  by_cases h : z = 59
  · subst z
    exact row_59
  · exact first_59 z (by omega)
private theorem first_61 (z : Nat) (hz : z < 61) : row z = true := by
  by_cases h : z = 60
  · subst z
    exact row_60
  · exact first_60 z (by omega)
private theorem first_62 (z : Nat) (hz : z < 62) : row z = true := by
  by_cases h : z = 61
  · subst z
    exact row_61
  · exact first_61 z (by omega)
private theorem first_63 (z : Nat) (hz : z < 63) : row z = true := by
  by_cases h : z = 62
  · subst z
    exact row_62
  · exact first_62 z (by omega)
private theorem first_64 (z : Nat) (hz : z < 64) : row z = true := by
  by_cases h : z = 63
  · subst z
    exact row_63
  · exact first_63 z (by omega)
private theorem first_65 (z : Nat) (hz : z < 65) : row z = true := by
  by_cases h : z = 64
  · subst z
    exact row_64
  · exact first_64 z (by omega)
private theorem first_66 (z : Nat) (hz : z < 66) : row z = true := by
  by_cases h : z = 65
  · subst z
    exact row_65
  · exact first_65 z (by omega)
private theorem first_67 (z : Nat) (hz : z < 67) : row z = true := by
  by_cases h : z = 66
  · subst z
    exact row_66
  · exact first_66 z (by omega)
private theorem first_68 (z : Nat) (hz : z < 68) : row z = true := by
  by_cases h : z = 67
  · subst z
    exact row_67
  · exact first_67 z (by omega)
private theorem first_69 (z : Nat) (hz : z < 69) : row z = true := by
  by_cases h : z = 68
  · subst z
    exact row_68
  · exact first_68 z (by omega)
private theorem first_70 (z : Nat) (hz : z < 70) : row z = true := by
  by_cases h : z = 69
  · subst z
    exact row_69
  · exact first_69 z (by omega)
private theorem first_71 (z : Nat) (hz : z < 71) : row z = true := by
  by_cases h : z = 70
  · subst z
    exact row_70
  · exact first_70 z (by omega)
private theorem first_72 (z : Nat) (hz : z < 72) : row z = true := by
  by_cases h : z = 71
  · subst z
    exact row_71
  · exact first_71 z (by omega)
private theorem first_73 (z : Nat) (hz : z < 73) : row z = true := by
  by_cases h : z = 72
  · subst z
    exact row_72
  · exact first_72 z (by omega)
private theorem first_74 (z : Nat) (hz : z < 74) : row z = true := by
  by_cases h : z = 73
  · subst z
    exact row_73
  · exact first_73 z (by omega)
private theorem first_75 (z : Nat) (hz : z < 75) : row z = true := by
  by_cases h : z = 74
  · subst z
    exact row_74
  · exact first_74 z (by omega)
private theorem first_76 (z : Nat) (hz : z < 76) : row z = true := by
  by_cases h : z = 75
  · subst z
    exact row_75
  · exact first_75 z (by omega)
private theorem first_77 (z : Nat) (hz : z < 77) : row z = true := by
  by_cases h : z = 76
  · subst z
    exact row_76
  · exact first_76 z (by omega)
private theorem first_78 (z : Nat) (hz : z < 78) : row z = true := by
  by_cases h : z = 77
  · subst z
    exact row_77
  · exact first_77 z (by omega)
private theorem first_79 (z : Nat) (hz : z < 79) : row z = true := by
  by_cases h : z = 78
  · subst z
    exact row_78
  · exact first_78 z (by omega)
private theorem first_80 (z : Nat) (hz : z < 80) : row z = true := by
  by_cases h : z = 79
  · subst z
    exact row_79
  · exact first_79 z (by omega)
private theorem first_81 (z : Nat) (hz : z < 81) : row z = true := by
  by_cases h : z = 80
  · subst z
    exact row_80
  · exact first_80 z (by omega)
private theorem first_82 (z : Nat) (hz : z < 82) : row z = true := by
  by_cases h : z = 81
  · subst z
    exact row_81
  · exact first_81 z (by omega)
private theorem first_83 (z : Nat) (hz : z < 83) : row z = true := by
  by_cases h : z = 82
  · subst z
    exact row_82
  · exact first_82 z (by omega)
private theorem first_84 (z : Nat) (hz : z < 84) : row z = true := by
  by_cases h : z = 83
  · subst z
    exact row_83
  · exact first_83 z (by omega)
private theorem first_85 (z : Nat) (hz : z < 85) : row z = true := by
  by_cases h : z = 84
  · subst z
    exact row_84
  · exact first_84 z (by omega)
private theorem first_86 (z : Nat) (hz : z < 86) : row z = true := by
  by_cases h : z = 85
  · subst z
    exact row_85
  · exact first_85 z (by omega)
private theorem first_87 (z : Nat) (hz : z < 87) : row z = true := by
  by_cases h : z = 86
  · subst z
    exact row_86
  · exact first_86 z (by omega)
private theorem first_88 (z : Nat) (hz : z < 88) : row z = true := by
  by_cases h : z = 87
  · subst z
    exact row_87
  · exact first_87 z (by omega)
private theorem first_89 (z : Nat) (hz : z < 89) : row z = true := by
  by_cases h : z = 88
  · subst z
    exact row_88
  · exact first_88 z (by omega)
private theorem first_90 (z : Nat) (hz : z < 90) : row z = true := by
  by_cases h : z = 89
  · subst z
    exact row_89
  · exact first_89 z (by omega)
private theorem first_91 (z : Nat) (hz : z < 91) : row z = true := by
  by_cases h : z = 90
  · subst z
    exact row_90
  · exact first_90 z (by omega)
private theorem first_92 (z : Nat) (hz : z < 92) : row z = true := by
  by_cases h : z = 91
  · subst z
    exact row_91
  · exact first_91 z (by omega)
private theorem first_93 (z : Nat) (hz : z < 93) : row z = true := by
  by_cases h : z = 92
  · subst z
    exact row_92
  · exact first_92 z (by omega)
private theorem first_94 (z : Nat) (hz : z < 94) : row z = true := by
  by_cases h : z = 93
  · subst z
    exact row_93
  · exact first_93 z (by omega)
private theorem first_95 (z : Nat) (hz : z < 95) : row z = true := by
  by_cases h : z = 94
  · subst z
    exact row_94
  · exact first_94 z (by omega)
private theorem first_96 (z : Nat) (hz : z < 96) : row z = true := by
  by_cases h : z = 95
  · subst z
    exact row_95
  · exact first_95 z (by omega)
private theorem first_97 (z : Nat) (hz : z < 97) : row z = true := by
  by_cases h : z = 96
  · subst z
    exact row_96
  · exact first_96 z (by omega)
private theorem first_98 (z : Nat) (hz : z < 98) : row z = true := by
  by_cases h : z = 97
  · subst z
    exact row_97
  · exact first_97 z (by omega)
private theorem first_99 (z : Nat) (hz : z < 99) : row z = true := by
  by_cases h : z = 98
  · subst z
    exact row_98
  · exact first_98 z (by omega)
private theorem first_100 (z : Nat) (hz : z < 100) : row z = true := by
  by_cases h : z = 99
  · subst z
    exact row_99
  · exact first_99 z (by omega)
private theorem first_101 (z : Nat) (hz : z < 101) : row z = true := by
  by_cases h : z = 100
  · subst z
    exact row_100
  · exact first_100 z (by omega)
private theorem first_102 (z : Nat) (hz : z < 102) : row z = true := by
  by_cases h : z = 101
  · subst z
    exact row_101
  · exact first_101 z (by omega)
private theorem first_103 (z : Nat) (hz : z < 103) : row z = true := by
  by_cases h : z = 102
  · subst z
    exact row_102
  · exact first_102 z (by omega)
private theorem first_104 (z : Nat) (hz : z < 104) : row z = true := by
  by_cases h : z = 103
  · subst z
    exact row_103
  · exact first_103 z (by omega)
private theorem first_105 (z : Nat) (hz : z < 105) : row z = true := by
  by_cases h : z = 104
  · subst z
    exact row_104
  · exact first_104 z (by omega)
private theorem first_106 (z : Nat) (hz : z < 106) : row z = true := by
  by_cases h : z = 105
  · subst z
    exact row_105
  · exact first_105 z (by omega)
private theorem first_107 (z : Nat) (hz : z < 107) : row z = true := by
  by_cases h : z = 106
  · subst z
    exact row_106
  · exact first_106 z (by omega)
private theorem first_108 (z : Nat) (hz : z < 108) : row z = true := by
  by_cases h : z = 107
  · subst z
    exact row_107
  · exact first_107 z (by omega)
private theorem first_109 (z : Nat) (hz : z < 109) : row z = true := by
  by_cases h : z = 108
  · subst z
    exact row_108
  · exact first_108 z (by omega)
private theorem first_110 (z : Nat) (hz : z < 110) : row z = true := by
  by_cases h : z = 109
  · subst z
    exact row_109
  · exact first_109 z (by omega)
private theorem first_111 (z : Nat) (hz : z < 111) : row z = true := by
  by_cases h : z = 110
  · subst z
    exact row_110
  · exact first_110 z (by omega)
private theorem first_112 (z : Nat) (hz : z < 112) : row z = true := by
  by_cases h : z = 111
  · subst z
    exact row_111
  · exact first_111 z (by omega)
private theorem first_113 (z : Nat) (hz : z < 113) : row z = true := by
  by_cases h : z = 112
  · subst z
    exact row_112
  · exact first_112 z (by omega)
private theorem first_114 (z : Nat) (hz : z < 114) : row z = true := by
  by_cases h : z = 113
  · subst z
    exact row_113
  · exact first_113 z (by omega)
private theorem first_115 (z : Nat) (hz : z < 115) : row z = true := by
  by_cases h : z = 114
  · subst z
    exact row_114
  · exact first_114 z (by omega)
private theorem first_116 (z : Nat) (hz : z < 116) : row z = true := by
  by_cases h : z = 115
  · subst z
    exact row_115
  · exact first_115 z (by omega)
private theorem first_117 (z : Nat) (hz : z < 117) : row z = true := by
  by_cases h : z = 116
  · subst z
    exact row_116
  · exact first_116 z (by omega)
private theorem first_118 (z : Nat) (hz : z < 118) : row z = true := by
  by_cases h : z = 117
  · subst z
    exact row_117
  · exact first_117 z (by omega)
private theorem first_119 (z : Nat) (hz : z < 119) : row z = true := by
  by_cases h : z = 118
  · subst z
    exact row_118
  · exact first_118 z (by omega)
private theorem first_120 (z : Nat) (hz : z < 120) : row z = true := by
  by_cases h : z = 119
  · subst z
    exact row_119
  · exact first_119 z (by omega)
private theorem first_121 (z : Nat) (hz : z < 121) : row z = true := by
  by_cases h : z = 120
  · subst z
    exact row_120
  · exact first_120 z (by omega)
private theorem first_122 (z : Nat) (hz : z < 122) : row z = true := by
  by_cases h : z = 121
  · subst z
    exact row_121
  · exact first_121 z (by omega)
private theorem first_123 (z : Nat) (hz : z < 123) : row z = true := by
  by_cases h : z = 122
  · subst z
    exact row_122
  · exact first_122 z (by omega)
private theorem first_124 (z : Nat) (hz : z < 124) : row z = true := by
  by_cases h : z = 123
  · subst z
    exact row_123
  · exact first_123 z (by omega)
private theorem first_125 (z : Nat) (hz : z < 125) : row z = true := by
  by_cases h : z = 124
  · subst z
    exact row_124
  · exact first_124 z (by omega)
private theorem first_126 (z : Nat) (hz : z < 126) : row z = true := by
  by_cases h : z = 125
  · subst z
    exact row_125
  · exact first_125 z (by omega)
private theorem first_127 (z : Nat) (hz : z < 127) : row z = true := by
  by_cases h : z = 126
  · subst z
    exact row_126
  · exact first_126 z (by omega)
private theorem first_128 (z : Nat) (hz : z < 128) : row z = true := by
  by_cases h : z = 127
  · subst z
    exact row_127
  · exact first_127 z (by omega)
private theorem first_129 (z : Nat) (hz : z < 129) : row z = true := by
  by_cases h : z = 128
  · subst z
    exact row_128
  · exact first_128 z (by omega)
private theorem first_130 (z : Nat) (hz : z < 130) : row z = true := by
  by_cases h : z = 129
  · subst z
    exact row_129
  · exact first_129 z (by omega)
private theorem first_131 (z : Nat) (hz : z < 131) : row z = true := by
  by_cases h : z = 130
  · subst z
    exact row_130
  · exact first_130 z (by omega)
private theorem first_132 (z : Nat) (hz : z < 132) : row z = true := by
  by_cases h : z = 131
  · subst z
    exact row_131
  · exact first_131 z (by omega)
private theorem first_133 (z : Nat) (hz : z < 133) : row z = true := by
  by_cases h : z = 132
  · subst z
    exact row_132
  · exact first_132 z (by omega)
private theorem first_134 (z : Nat) (hz : z < 134) : row z = true := by
  by_cases h : z = 133
  · subst z
    exact row_133
  · exact first_133 z (by omega)
private theorem first_135 (z : Nat) (hz : z < 135) : row z = true := by
  by_cases h : z = 134
  · subst z
    exact row_134
  · exact first_134 z (by omega)
private theorem first_136 (z : Nat) (hz : z < 136) : row z = true := by
  by_cases h : z = 135
  · subst z
    exact row_135
  · exact first_135 z (by omega)
private theorem first_137 (z : Nat) (hz : z < 137) : row z = true := by
  by_cases h : z = 136
  · subst z
    exact row_136
  · exact first_136 z (by omega)
private theorem first_138 (z : Nat) (hz : z < 138) : row z = true := by
  by_cases h : z = 137
  · subst z
    exact row_137
  · exact first_137 z (by omega)
private theorem first_139 (z : Nat) (hz : z < 139) : row z = true := by
  by_cases h : z = 138
  · subst z
    exact row_138
  · exact first_138 z (by omega)
private theorem first_140 (z : Nat) (hz : z < 140) : row z = true := by
  by_cases h : z = 139
  · subst z
    exact row_139
  · exact first_139 z (by omega)
private theorem first_141 (z : Nat) (hz : z < 141) : row z = true := by
  by_cases h : z = 140
  · subst z
    exact row_140
  · exact first_140 z (by omega)
private theorem first_142 (z : Nat) (hz : z < 142) : row z = true := by
  by_cases h : z = 141
  · subst z
    exact row_141
  · exact first_141 z (by omega)
private theorem first_143 (z : Nat) (hz : z < 143) : row z = true := by
  by_cases h : z = 142
  · subst z
    exact row_142
  · exact first_142 z (by omega)
private theorem first_144 (z : Nat) (hz : z < 144) : row z = true := by
  by_cases h : z = 143
  · subst z
    exact row_143
  · exact first_143 z (by omega)
private theorem first_145 (z : Nat) (hz : z < 145) : row z = true := by
  by_cases h : z = 144
  · subst z
    exact row_144
  · exact first_144 z (by omega)
private theorem first_146 (z : Nat) (hz : z < 146) : row z = true := by
  by_cases h : z = 145
  · subst z
    exact row_145
  · exact first_145 z (by omega)
private theorem first_147 (z : Nat) (hz : z < 147) : row z = true := by
  by_cases h : z = 146
  · subst z
    exact row_146
  · exact first_146 z (by omega)
private theorem first_148 (z : Nat) (hz : z < 148) : row z = true := by
  by_cases h : z = 147
  · subst z
    exact row_147
  · exact first_147 z (by omega)
private theorem first_149 (z : Nat) (hz : z < 149) : row z = true := by
  by_cases h : z = 148
  · subst z
    exact row_148
  · exact first_148 z (by omega)
private theorem first_150 (z : Nat) (hz : z < 150) : row z = true := by
  by_cases h : z = 149
  · subst z
    exact row_149
  · exact first_149 z (by omega)
private theorem first_151 (z : Nat) (hz : z < 151) : row z = true := by
  by_cases h : z = 150
  · subst z
    exact row_150
  · exact first_150 z (by omega)
private theorem first_152 (z : Nat) (hz : z < 152) : row z = true := by
  by_cases h : z = 151
  · subst z
    exact row_151
  · exact first_151 z (by omega)
private theorem first_153 (z : Nat) (hz : z < 153) : row z = true := by
  by_cases h : z = 152
  · subst z
    exact row_152
  · exact first_152 z (by omega)
private theorem first_154 (z : Nat) (hz : z < 154) : row z = true := by
  by_cases h : z = 153
  · subst z
    exact row_153
  · exact first_153 z (by omega)
private theorem first_155 (z : Nat) (hz : z < 155) : row z = true := by
  by_cases h : z = 154
  · subst z
    exact row_154
  · exact first_154 z (by omega)
private theorem first_156 (z : Nat) (hz : z < 156) : row z = true := by
  by_cases h : z = 155
  · subst z
    exact row_155
  · exact first_155 z (by omega)
private theorem first_157 (z : Nat) (hz : z < 157) : row z = true := by
  by_cases h : z = 156
  · subst z
    exact row_156
  · exact first_156 z (by omega)
private theorem first_158 (z : Nat) (hz : z < 158) : row z = true := by
  by_cases h : z = 157
  · subst z
    exact row_157
  · exact first_157 z (by omega)
private theorem first_159 (z : Nat) (hz : z < 159) : row z = true := by
  by_cases h : z = 158
  · subst z
    exact row_158
  · exact first_158 z (by omega)
private theorem first_160 (z : Nat) (hz : z < 160) : row z = true := by
  by_cases h : z = 159
  · subst z
    exact row_159
  · exact first_159 z (by omega)
private theorem first_161 (z : Nat) (hz : z < 161) : row z = true := by
  by_cases h : z = 160
  · subst z
    exact row_160
  · exact first_160 z (by omega)
private theorem first_162 (z : Nat) (hz : z < 162) : row z = true := by
  by_cases h : z = 161
  · subst z
    exact row_161
  · exact first_161 z (by omega)
private theorem first_163 (z : Nat) (hz : z < 163) : row z = true := by
  by_cases h : z = 162
  · subst z
    exact row_162
  · exact first_162 z (by omega)
private theorem first_164 (z : Nat) (hz : z < 164) : row z = true := by
  by_cases h : z = 163
  · subst z
    exact row_163
  · exact first_163 z (by omega)
private theorem first_165 (z : Nat) (hz : z < 165) : row z = true := by
  by_cases h : z = 164
  · subst z
    exact row_164
  · exact first_164 z (by omega)
private theorem first_166 (z : Nat) (hz : z < 166) : row z = true := by
  by_cases h : z = 165
  · subst z
    exact row_165
  · exact first_165 z (by omega)
private theorem first_167 (z : Nat) (hz : z < 167) : row z = true := by
  by_cases h : z = 166
  · subst z
    exact row_166
  · exact first_166 z (by omega)
private theorem first_168 (z : Nat) (hz : z < 168) : row z = true := by
  by_cases h : z = 167
  · subst z
    exact row_167
  · exact first_167 z (by omega)
private theorem first_169 (z : Nat) (hz : z < 169) : row z = true := by
  by_cases h : z = 168
  · subst z
    exact row_168
  · exact first_168 z (by omega)
private theorem first_170 (z : Nat) (hz : z < 170) : row z = true := by
  by_cases h : z = 169
  · subst z
    exact row_169
  · exact first_169 z (by omega)
private theorem first_171 (z : Nat) (hz : z < 171) : row z = true := by
  by_cases h : z = 170
  · subst z
    exact row_170
  · exact first_170 z (by omega)
private theorem first_172 (z : Nat) (hz : z < 172) : row z = true := by
  by_cases h : z = 171
  · subst z
    exact row_171
  · exact first_171 z (by omega)
private theorem first_173 (z : Nat) (hz : z < 173) : row z = true := by
  by_cases h : z = 172
  · subst z
    exact row_172
  · exact first_172 z (by omega)
private theorem first_174 (z : Nat) (hz : z < 174) : row z = true := by
  by_cases h : z = 173
  · subst z
    exact row_173
  · exact first_173 z (by omega)
private theorem first_175 (z : Nat) (hz : z < 175) : row z = true := by
  by_cases h : z = 174
  · subst z
    exact row_174
  · exact first_174 z (by omega)
private theorem first_176 (z : Nat) (hz : z < 176) : row z = true := by
  by_cases h : z = 175
  · subst z
    exact row_175
  · exact first_175 z (by omega)
private theorem first_177 (z : Nat) (hz : z < 177) : row z = true := by
  by_cases h : z = 176
  · subst z
    exact row_176
  · exact first_176 z (by omega)
private theorem first_178 (z : Nat) (hz : z < 178) : row z = true := by
  by_cases h : z = 177
  · subst z
    exact row_177
  · exact first_177 z (by omega)
private theorem first_179 (z : Nat) (hz : z < 179) : row z = true := by
  by_cases h : z = 178
  · subst z
    exact row_178
  · exact first_178 z (by omega)
private theorem first_180 (z : Nat) (hz : z < 180) : row z = true := by
  by_cases h : z = 179
  · subst z
    exact row_179
  · exact first_179 z (by omega)
private theorem first_181 (z : Nat) (hz : z < 181) : row z = true := by
  by_cases h : z = 180
  · subst z
    exact row_180
  · exact first_180 z (by omega)
private theorem first_182 (z : Nat) (hz : z < 182) : row z = true := by
  by_cases h : z = 181
  · subst z
    exact row_181
  · exact first_181 z (by omega)
private theorem first_183 (z : Nat) (hz : z < 183) : row z = true := by
  by_cases h : z = 182
  · subst z
    exact row_182
  · exact first_182 z (by omega)
private theorem first_184 (z : Nat) (hz : z < 184) : row z = true := by
  by_cases h : z = 183
  · subst z
    exact row_183
  · exact first_183 z (by omega)
private theorem first_185 (z : Nat) (hz : z < 185) : row z = true := by
  by_cases h : z = 184
  · subst z
    exact row_184
  · exact first_184 z (by omega)
private theorem first_186 (z : Nat) (hz : z < 186) : row z = true := by
  by_cases h : z = 185
  · subst z
    exact row_185
  · exact first_185 z (by omega)
private theorem first_187 (z : Nat) (hz : z < 187) : row z = true := by
  by_cases h : z = 186
  · subst z
    exact row_186
  · exact first_186 z (by omega)
private theorem first_188 (z : Nat) (hz : z < 188) : row z = true := by
  by_cases h : z = 187
  · subst z
    exact row_187
  · exact first_187 z (by omega)
private theorem first_189 (z : Nat) (hz : z < 189) : row z = true := by
  by_cases h : z = 188
  · subst z
    exact row_188
  · exact first_188 z (by omega)
private theorem first_190 (z : Nat) (hz : z < 190) : row z = true := by
  by_cases h : z = 189
  · subst z
    exact row_189
  · exact first_189 z (by omega)
private theorem first_191 (z : Nat) (hz : z < 191) : row z = true := by
  by_cases h : z = 190
  · subst z
    exact row_190
  · exact first_190 z (by omega)
private theorem first_192 (z : Nat) (hz : z < 192) : row z = true := by
  by_cases h : z = 191
  · subst z
    exact row_191
  · exact first_191 z (by omega)
private theorem first_193 (z : Nat) (hz : z < 193) : row z = true := by
  by_cases h : z = 192
  · subst z
    exact row_192
  · exact first_192 z (by omega)
private theorem first_194 (z : Nat) (hz : z < 194) : row z = true := by
  by_cases h : z = 193
  · subst z
    exact row_193
  · exact first_193 z (by omega)
private theorem first_195 (z : Nat) (hz : z < 195) : row z = true := by
  by_cases h : z = 194
  · subst z
    exact row_194
  · exact first_194 z (by omega)
private theorem first_196 (z : Nat) (hz : z < 196) : row z = true := by
  by_cases h : z = 195
  · subst z
    exact row_195
  · exact first_195 z (by omega)
private theorem first_197 (z : Nat) (hz : z < 197) : row z = true := by
  by_cases h : z = 196
  · subst z
    exact row_196
  · exact first_196 z (by omega)
private theorem first_198 (z : Nat) (hz : z < 198) : row z = true := by
  by_cases h : z = 197
  · subst z
    exact row_197
  · exact first_197 z (by omega)
private theorem first_199 (z : Nat) (hz : z < 199) : row z = true := by
  by_cases h : z = 198
  · subst z
    exact row_198
  · exact first_198 z (by omega)
private theorem first_200 (z : Nat) (hz : z < 200) : row z = true := by
  by_cases h : z = 199
  · subst z
    exact row_199
  · exact first_199 z (by omega)
private theorem first_201 (z : Nat) (hz : z < 201) : row z = true := by
  by_cases h : z = 200
  · subst z
    exact row_200
  · exact first_200 z (by omega)
private theorem first_202 (z : Nat) (hz : z < 202) : row z = true := by
  by_cases h : z = 201
  · subst z
    exact row_201
  · exact first_201 z (by omega)
private theorem first_203 (z : Nat) (hz : z < 203) : row z = true := by
  by_cases h : z = 202
  · subst z
    exact row_202
  · exact first_202 z (by omega)
private theorem first_204 (z : Nat) (hz : z < 204) : row z = true := by
  by_cases h : z = 203
  · subst z
    exact row_203
  · exact first_203 z (by omega)
private theorem first_205 (z : Nat) (hz : z < 205) : row z = true := by
  by_cases h : z = 204
  · subst z
    exact row_204
  · exact first_204 z (by omega)
private theorem first_206 (z : Nat) (hz : z < 206) : row z = true := by
  by_cases h : z = 205
  · subst z
    exact row_205
  · exact first_205 z (by omega)
private theorem first_207 (z : Nat) (hz : z < 207) : row z = true := by
  by_cases h : z = 206
  · subst z
    exact row_206
  · exact first_206 z (by omega)
private theorem first_208 (z : Nat) (hz : z < 208) : row z = true := by
  by_cases h : z = 207
  · subst z
    exact row_207
  · exact first_207 z (by omega)
private theorem first_209 (z : Nat) (hz : z < 209) : row z = true := by
  by_cases h : z = 208
  · subst z
    exact row_208
  · exact first_208 z (by omega)
private theorem first_210 (z : Nat) (hz : z < 210) : row z = true := by
  by_cases h : z = 209
  · subst z
    exact row_209
  · exact first_209 z (by omega)
private theorem first_211 (z : Nat) (hz : z < 211) : row z = true := by
  by_cases h : z = 210
  · subst z
    exact row_210
  · exact first_210 z (by omega)
private theorem first_212 (z : Nat) (hz : z < 212) : row z = true := by
  by_cases h : z = 211
  · subst z
    exact row_211
  · exact first_211 z (by omega)
private theorem first_213 (z : Nat) (hz : z < 213) : row z = true := by
  by_cases h : z = 212
  · subst z
    exact row_212
  · exact first_212 z (by omega)
private theorem first_214 (z : Nat) (hz : z < 214) : row z = true := by
  by_cases h : z = 213
  · subst z
    exact row_213
  · exact first_213 z (by omega)
private theorem first_215 (z : Nat) (hz : z < 215) : row z = true := by
  by_cases h : z = 214
  · subst z
    exact row_214
  · exact first_214 z (by omega)
private theorem first_216 (z : Nat) (hz : z < 216) : row z = true := by
  by_cases h : z = 215
  · subst z
    exact row_215
  · exact first_215 z (by omega)
private theorem first_217 (z : Nat) (hz : z < 217) : row z = true := by
  by_cases h : z = 216
  · subst z
    exact row_216
  · exact first_216 z (by omega)
private theorem first_218 (z : Nat) (hz : z < 218) : row z = true := by
  by_cases h : z = 217
  · subst z
    exact row_217
  · exact first_217 z (by omega)
private theorem first_219 (z : Nat) (hz : z < 219) : row z = true := by
  by_cases h : z = 218
  · subst z
    exact row_218
  · exact first_218 z (by omega)
private theorem first_220 (z : Nat) (hz : z < 220) : row z = true := by
  by_cases h : z = 219
  · subst z
    exact row_219
  · exact first_219 z (by omega)
private theorem first_221 (z : Nat) (hz : z < 221) : row z = true := by
  by_cases h : z = 220
  · subst z
    exact row_220
  · exact first_220 z (by omega)
private theorem first_222 (z : Nat) (hz : z < 222) : row z = true := by
  by_cases h : z = 221
  · subst z
    exact row_221
  · exact first_221 z (by omega)
private theorem first_223 (z : Nat) (hz : z < 223) : row z = true := by
  by_cases h : z = 222
  · subst z
    exact row_222
  · exact first_222 z (by omega)
private theorem first_224 (z : Nat) (hz : z < 224) : row z = true := by
  by_cases h : z = 223
  · subst z
    exact row_223
  · exact first_223 z (by omega)
private theorem first_225 (z : Nat) (hz : z < 225) : row z = true := by
  by_cases h : z = 224
  · subst z
    exact row_224
  · exact first_224 z (by omega)
private theorem first_226 (z : Nat) (hz : z < 226) : row z = true := by
  by_cases h : z = 225
  · subst z
    exact row_225
  · exact first_225 z (by omega)
private theorem first_227 (z : Nat) (hz : z < 227) : row z = true := by
  by_cases h : z = 226
  · subst z
    exact row_226
  · exact first_226 z (by omega)
private theorem first_228 (z : Nat) (hz : z < 228) : row z = true := by
  by_cases h : z = 227
  · subst z
    exact row_227
  · exact first_227 z (by omega)
private theorem first_229 (z : Nat) (hz : z < 229) : row z = true := by
  by_cases h : z = 228
  · subst z
    exact row_228
  · exact first_228 z (by omega)
private theorem first_230 (z : Nat) (hz : z < 230) : row z = true := by
  by_cases h : z = 229
  · subst z
    exact row_229
  · exact first_229 z (by omega)
private theorem first_231 (z : Nat) (hz : z < 231) : row z = true := by
  by_cases h : z = 230
  · subst z
    exact row_230
  · exact first_230 z (by omega)
private theorem first_232 (z : Nat) (hz : z < 232) : row z = true := by
  by_cases h : z = 231
  · subst z
    exact row_231
  · exact first_231 z (by omega)
private theorem first_233 (z : Nat) (hz : z < 233) : row z = true := by
  by_cases h : z = 232
  · subst z
    exact row_232
  · exact first_232 z (by omega)
private theorem first_234 (z : Nat) (hz : z < 234) : row z = true := by
  by_cases h : z = 233
  · subst z
    exact row_233
  · exact first_233 z (by omega)
private theorem first_235 (z : Nat) (hz : z < 235) : row z = true := by
  by_cases h : z = 234
  · subst z
    exact row_234
  · exact first_234 z (by omega)
private theorem first_236 (z : Nat) (hz : z < 236) : row z = true := by
  by_cases h : z = 235
  · subst z
    exact row_235
  · exact first_235 z (by omega)
private theorem first_237 (z : Nat) (hz : z < 237) : row z = true := by
  by_cases h : z = 236
  · subst z
    exact row_236
  · exact first_236 z (by omega)
private theorem first_238 (z : Nat) (hz : z < 238) : row z = true := by
  by_cases h : z = 237
  · subst z
    exact row_237
  · exact first_237 z (by omega)
private theorem first_239 (z : Nat) (hz : z < 239) : row z = true := by
  by_cases h : z = 238
  · subst z
    exact row_238
  · exact first_238 z (by omega)
private theorem first_240 (z : Nat) (hz : z < 240) : row z = true := by
  by_cases h : z = 239
  · subst z
    exact row_239
  · exact first_239 z (by omega)
private theorem first_241 (z : Nat) (hz : z < 241) : row z = true := by
  by_cases h : z = 240
  · subst z
    exact row_240
  · exact first_240 z (by omega)
private theorem first_242 (z : Nat) (hz : z < 242) : row z = true := by
  by_cases h : z = 241
  · subst z
    exact row_241
  · exact first_241 z (by omega)
private theorem first_243 (z : Nat) (hz : z < 243) : row z = true := by
  by_cases h : z = 242
  · subst z
    exact row_242
  · exact first_242 z (by omega)
private theorem first_244 (z : Nat) (hz : z < 244) : row z = true := by
  by_cases h : z = 243
  · subst z
    exact row_243
  · exact first_243 z (by omega)
private theorem first_245 (z : Nat) (hz : z < 245) : row z = true := by
  by_cases h : z = 244
  · subst z
    exact row_244
  · exact first_244 z (by omega)
private theorem first_246 (z : Nat) (hz : z < 246) : row z = true := by
  by_cases h : z = 245
  · subst z
    exact row_245
  · exact first_245 z (by omega)
private theorem first_247 (z : Nat) (hz : z < 247) : row z = true := by
  by_cases h : z = 246
  · subst z
    exact row_246
  · exact first_246 z (by omega)
private theorem first_248 (z : Nat) (hz : z < 248) : row z = true := by
  by_cases h : z = 247
  · subst z
    exact row_247
  · exact first_247 z (by omega)
private theorem first_249 (z : Nat) (hz : z < 249) : row z = true := by
  by_cases h : z = 248
  · subst z
    exact row_248
  · exact first_248 z (by omega)
private theorem first_250 (z : Nat) (hz : z < 250) : row z = true := by
  by_cases h : z = 249
  · subst z
    exact row_249
  · exact first_249 z (by omega)
private theorem first_251 (z : Nat) (hz : z < 251) : row z = true := by
  by_cases h : z = 250
  · subst z
    exact row_250
  · exact first_250 z (by omega)
private theorem first_252 (z : Nat) (hz : z < 252) : row z = true := by
  by_cases h : z = 251
  · subst z
    exact row_251
  · exact first_251 z (by omega)
private theorem first_253 (z : Nat) (hz : z < 253) : row z = true := by
  by_cases h : z = 252
  · subst z
    exact row_252
  · exact first_252 z (by omega)
private theorem first_254 (z : Nat) (hz : z < 254) : row z = true := by
  by_cases h : z = 253
  · subst z
    exact row_253
  · exact first_253 z (by omega)
private theorem first_255 (z : Nat) (hz : z < 255) : row z = true := by
  by_cases h : z = 254
  · subst z
    exact row_254
  · exact first_254 z (by omega)
private theorem first_256 (z : Nat) (hz : z < 256) : row z = true := by
  by_cases h : z = 255
  · subst z
    exact row_255
  · exact first_255 z (by omega)
private theorem first_257 (z : Nat) (hz : z < 257) : row z = true := by
  by_cases h : z = 256
  · subst z
    exact row_256
  · exact first_256 z (by omega)
private theorem first_258 (z : Nat) (hz : z < 258) : row z = true := by
  by_cases h : z = 257
  · subst z
    exact row_257
  · exact first_257 z (by omega)
private theorem first_259 (z : Nat) (hz : z < 259) : row z = true := by
  by_cases h : z = 258
  · subst z
    exact row_258
  · exact first_258 z (by omega)
private theorem first_260 (z : Nat) (hz : z < 260) : row z = true := by
  by_cases h : z = 259
  · subst z
    exact row_259
  · exact first_259 z (by omega)
private theorem first_261 (z : Nat) (hz : z < 261) : row z = true := by
  by_cases h : z = 260
  · subst z
    exact row_260
  · exact first_260 z (by omega)
private theorem first_262 (z : Nat) (hz : z < 262) : row z = true := by
  by_cases h : z = 261
  · subst z
    exact row_261
  · exact first_261 z (by omega)
private theorem first_263 (z : Nat) (hz : z < 263) : row z = true := by
  by_cases h : z = 262
  · subst z
    exact row_262
  · exact first_262 z (by omega)
private theorem first_264 (z : Nat) (hz : z < 264) : row z = true := by
  by_cases h : z = 263
  · subst z
    exact row_263
  · exact first_263 z (by omega)
private theorem first_265 (z : Nat) (hz : z < 265) : row z = true := by
  by_cases h : z = 264
  · subst z
    exact row_264
  · exact first_264 z (by omega)
private theorem first_266 (z : Nat) (hz : z < 266) : row z = true := by
  by_cases h : z = 265
  · subst z
    exact row_265
  · exact first_265 z (by omega)
private theorem first_267 (z : Nat) (hz : z < 267) : row z = true := by
  by_cases h : z = 266
  · subst z
    exact row_266
  · exact first_266 z (by omega)
private theorem first_268 (z : Nat) (hz : z < 268) : row z = true := by
  by_cases h : z = 267
  · subst z
    exact row_267
  · exact first_267 z (by omega)
private theorem first_269 (z : Nat) (hz : z < 269) : row z = true := by
  by_cases h : z = 268
  · subst z
    exact row_268
  · exact first_268 z (by omega)
private theorem first_270 (z : Nat) (hz : z < 270) : row z = true := by
  by_cases h : z = 269
  · subst z
    exact row_269
  · exact first_269 z (by omega)
private theorem first_271 (z : Nat) (hz : z < 271) : row z = true := by
  by_cases h : z = 270
  · subst z
    exact row_270
  · exact first_270 z (by omega)
private theorem first_272 (z : Nat) (hz : z < 272) : row z = true := by
  by_cases h : z = 271
  · subst z
    exact row_271
  · exact first_271 z (by omega)
private theorem first_273 (z : Nat) (hz : z < 273) : row z = true := by
  by_cases h : z = 272
  · subst z
    exact row_272
  · exact first_272 z (by omega)
private theorem first_274 (z : Nat) (hz : z < 274) : row z = true := by
  by_cases h : z = 273
  · subst z
    exact row_273
  · exact first_273 z (by omega)
private theorem first_275 (z : Nat) (hz : z < 275) : row z = true := by
  by_cases h : z = 274
  · subst z
    exact row_274
  · exact first_274 z (by omega)
private theorem first_276 (z : Nat) (hz : z < 276) : row z = true := by
  by_cases h : z = 275
  · subst z
    exact row_275
  · exact first_275 z (by omega)
private theorem first_277 (z : Nat) (hz : z < 277) : row z = true := by
  by_cases h : z = 276
  · subst z
    exact row_276
  · exact first_276 z (by omega)
private theorem first_278 (z : Nat) (hz : z < 278) : row z = true := by
  by_cases h : z = 277
  · subst z
    exact row_277
  · exact first_277 z (by omega)
private theorem first_279 (z : Nat) (hz : z < 279) : row z = true := by
  by_cases h : z = 278
  · subst z
    exact row_278
  · exact first_278 z (by omega)
private theorem first_280 (z : Nat) (hz : z < 280) : row z = true := by
  by_cases h : z = 279
  · subst z
    exact row_279
  · exact first_279 z (by omega)
private theorem first_281 (z : Nat) (hz : z < 281) : row z = true := by
  by_cases h : z = 280
  · subst z
    exact row_280
  · exact first_280 z (by omega)
private theorem first_282 (z : Nat) (hz : z < 282) : row z = true := by
  by_cases h : z = 281
  · subst z
    exact row_281
  · exact first_281 z (by omega)
private theorem first_283 (z : Nat) (hz : z < 283) : row z = true := by
  by_cases h : z = 282
  · subst z
    exact row_282
  · exact first_282 z (by omega)
private theorem first_284 (z : Nat) (hz : z < 284) : row z = true := by
  by_cases h : z = 283
  · subst z
    exact row_283
  · exact first_283 z (by omega)
private theorem first_285 (z : Nat) (hz : z < 285) : row z = true := by
  by_cases h : z = 284
  · subst z
    exact row_284
  · exact first_284 z (by omega)
private theorem first_286 (z : Nat) (hz : z < 286) : row z = true := by
  by_cases h : z = 285
  · subst z
    exact row_285
  · exact first_285 z (by omega)
private theorem first_287 (z : Nat) (hz : z < 287) : row z = true := by
  by_cases h : z = 286
  · subst z
    exact row_286
  · exact first_286 z (by omega)
private theorem first_288 (z : Nat) (hz : z < 288) : row z = true := by
  by_cases h : z = 287
  · subst z
    exact row_287
  · exact first_287 z (by omega)
private theorem first_289 (z : Nat) (hz : z < 289) : row z = true := by
  by_cases h : z = 288
  · subst z
    exact row_288
  · exact first_288 z (by omega)
private theorem first_290 (z : Nat) (hz : z < 290) : row z = true := by
  by_cases h : z = 289
  · subst z
    exact row_289
  · exact first_289 z (by omega)
private theorem first_291 (z : Nat) (hz : z < 291) : row z = true := by
  by_cases h : z = 290
  · subst z
    exact row_290
  · exact first_290 z (by omega)
private theorem first_292 (z : Nat) (hz : z < 292) : row z = true := by
  by_cases h : z = 291
  · subst z
    exact row_291
  · exact first_291 z (by omega)
private theorem first_293 (z : Nat) (hz : z < 293) : row z = true := by
  by_cases h : z = 292
  · subst z
    exact row_292
  · exact first_292 z (by omega)
private theorem first_294 (z : Nat) (hz : z < 294) : row z = true := by
  by_cases h : z = 293
  · subst z
    exact row_293
  · exact first_293 z (by omega)
private theorem first_295 (z : Nat) (hz : z < 295) : row z = true := by
  by_cases h : z = 294
  · subst z
    exact row_294
  · exact first_294 z (by omega)
private theorem first_296 (z : Nat) (hz : z < 296) : row z = true := by
  by_cases h : z = 295
  · subst z
    exact row_295
  · exact first_295 z (by omega)
private theorem first_297 (z : Nat) (hz : z < 297) : row z = true := by
  by_cases h : z = 296
  · subst z
    exact row_296
  · exact first_296 z (by omega)
private theorem first_298 (z : Nat) (hz : z < 298) : row z = true := by
  by_cases h : z = 297
  · subst z
    exact row_297
  · exact first_297 z (by omega)
private theorem first_299 (z : Nat) (hz : z < 299) : row z = true := by
  by_cases h : z = 298
  · subst z
    exact row_298
  · exact first_298 z (by omega)
private theorem first_300 (z : Nat) (hz : z < 300) : row z = true := by
  by_cases h : z = 299
  · subst z
    exact row_299
  · exact first_299 z (by omega)
private theorem first_301 (z : Nat) (hz : z < 301) : row z = true := by
  by_cases h : z = 300
  · subst z
    exact row_300
  · exact first_300 z (by omega)
private theorem first_302 (z : Nat) (hz : z < 302) : row z = true := by
  by_cases h : z = 301
  · subst z
    exact row_301
  · exact first_301 z (by omega)
private theorem first_303 (z : Nat) (hz : z < 303) : row z = true := by
  by_cases h : z = 302
  · subst z
    exact row_302
  · exact first_302 z (by omega)
private theorem first_304 (z : Nat) (hz : z < 304) : row z = true := by
  by_cases h : z = 303
  · subst z
    exact row_303
  · exact first_303 z (by omega)
private theorem first_305 (z : Nat) (hz : z < 305) : row z = true := by
  by_cases h : z = 304
  · subst z
    exact row_304
  · exact first_304 z (by omega)
private theorem first_306 (z : Nat) (hz : z < 306) : row z = true := by
  by_cases h : z = 305
  · subst z
    exact row_305
  · exact first_305 z (by omega)
private theorem first_307 (z : Nat) (hz : z < 307) : row z = true := by
  by_cases h : z = 306
  · subst z
    exact row_306
  · exact first_306 z (by omega)
private theorem first_308 (z : Nat) (hz : z < 308) : row z = true := by
  by_cases h : z = 307
  · subst z
    exact row_307
  · exact first_307 z (by omega)
private theorem first_309 (z : Nat) (hz : z < 309) : row z = true := by
  by_cases h : z = 308
  · subst z
    exact row_308
  · exact first_308 z (by omega)
private theorem first_310 (z : Nat) (hz : z < 310) : row z = true := by
  by_cases h : z = 309
  · subst z
    exact row_309
  · exact first_309 z (by omega)
private theorem first_311 (z : Nat) (hz : z < 311) : row z = true := by
  by_cases h : z = 310
  · subst z
    exact row_310
  · exact first_310 z (by omega)
private theorem first_312 (z : Nat) (hz : z < 312) : row z = true := by
  by_cases h : z = 311
  · subst z
    exact row_311
  · exact first_311 z (by omega)
private theorem first_313 (z : Nat) (hz : z < 313) : row z = true := by
  by_cases h : z = 312
  · subst z
    exact row_312
  · exact first_312 z (by omega)
private theorem first_314 (z : Nat) (hz : z < 314) : row z = true := by
  by_cases h : z = 313
  · subst z
    exact row_313
  · exact first_313 z (by omega)
private theorem first_315 (z : Nat) (hz : z < 315) : row z = true := by
  by_cases h : z = 314
  · subst z
    exact row_314
  · exact first_314 z (by omega)
private theorem first_316 (z : Nat) (hz : z < 316) : row z = true := by
  by_cases h : z = 315
  · subst z
    exact row_315
  · exact first_315 z (by omega)
private theorem first_317 (z : Nat) (hz : z < 317) : row z = true := by
  by_cases h : z = 316
  · subst z
    exact row_316
  · exact first_316 z (by omega)
private theorem first_318 (z : Nat) (hz : z < 318) : row z = true := by
  by_cases h : z = 317
  · subst z
    exact row_317
  · exact first_317 z (by omega)
private theorem first_319 (z : Nat) (hz : z < 319) : row z = true := by
  by_cases h : z = 318
  · subst z
    exact row_318
  · exact first_318 z (by omega)
private theorem first_320 (z : Nat) (hz : z < 320) : row z = true := by
  by_cases h : z = 319
  · subst z
    exact row_319
  · exact first_319 z (by omega)
private theorem first_321 (z : Nat) (hz : z < 321) : row z = true := by
  by_cases h : z = 320
  · subst z
    exact row_320
  · exact first_320 z (by omega)
private theorem first_322 (z : Nat) (hz : z < 322) : row z = true := by
  by_cases h : z = 321
  · subst z
    exact row_321
  · exact first_321 z (by omega)
private theorem first_323 (z : Nat) (hz : z < 323) : row z = true := by
  by_cases h : z = 322
  · subst z
    exact row_322
  · exact first_322 z (by omega)
private theorem first_324 (z : Nat) (hz : z < 324) : row z = true := by
  by_cases h : z = 323
  · subst z
    exact row_323
  · exact first_323 z (by omega)
private theorem first_325 (z : Nat) (hz : z < 325) : row z = true := by
  by_cases h : z = 324
  · subst z
    exact row_324
  · exact first_324 z (by omega)
private theorem first_326 (z : Nat) (hz : z < 326) : row z = true := by
  by_cases h : z = 325
  · subst z
    exact row_325
  · exact first_325 z (by omega)
private theorem first_327 (z : Nat) (hz : z < 327) : row z = true := by
  by_cases h : z = 326
  · subst z
    exact row_326
  · exact first_326 z (by omega)
private theorem first_328 (z : Nat) (hz : z < 328) : row z = true := by
  by_cases h : z = 327
  · subst z
    exact row_327
  · exact first_327 z (by omega)
private theorem first_329 (z : Nat) (hz : z < 329) : row z = true := by
  by_cases h : z = 328
  · subst z
    exact row_328
  · exact first_328 z (by omega)
private theorem first_330 (z : Nat) (hz : z < 330) : row z = true := by
  by_cases h : z = 329
  · subst z
    exact row_329
  · exact first_329 z (by omega)
private theorem first_331 (z : Nat) (hz : z < 331) : row z = true := by
  by_cases h : z = 330
  · subst z
    exact row_330
  · exact first_330 z (by omega)
private theorem first_332 (z : Nat) (hz : z < 332) : row z = true := by
  by_cases h : z = 331
  · subst z
    exact row_331
  · exact first_331 z (by omega)
private theorem first_333 (z : Nat) (hz : z < 333) : row z = true := by
  by_cases h : z = 332
  · subst z
    exact row_332
  · exact first_332 z (by omega)
private theorem first_334 (z : Nat) (hz : z < 334) : row z = true := by
  by_cases h : z = 333
  · subst z
    exact row_333
  · exact first_333 z (by omega)
private theorem first_335 (z : Nat) (hz : z < 335) : row z = true := by
  by_cases h : z = 334
  · subst z
    exact row_334
  · exact first_334 z (by omega)
private theorem first_336 (z : Nat) (hz : z < 336) : row z = true := by
  by_cases h : z = 335
  · subst z
    exact row_335
  · exact first_335 z (by omega)
private theorem first_337 (z : Nat) (hz : z < 337) : row z = true := by
  by_cases h : z = 336
  · subst z
    exact row_336
  · exact first_336 z (by omega)
private theorem first_338 (z : Nat) (hz : z < 338) : row z = true := by
  by_cases h : z = 337
  · subst z
    exact row_337
  · exact first_337 z (by omega)
private theorem first_339 (z : Nat) (hz : z < 339) : row z = true := by
  by_cases h : z = 338
  · subst z
    exact row_338
  · exact first_338 z (by omega)
private theorem first_340 (z : Nat) (hz : z < 340) : row z = true := by
  by_cases h : z = 339
  · subst z
    exact row_339
  · exact first_339 z (by omega)
private theorem first_341 (z : Nat) (hz : z < 341) : row z = true := by
  by_cases h : z = 340
  · subst z
    exact row_340
  · exact first_340 z (by omega)
private theorem first_342 (z : Nat) (hz : z < 342) : row z = true := by
  by_cases h : z = 341
  · subst z
    exact row_341
  · exact first_341 z (by omega)
private theorem first_343 (z : Nat) (hz : z < 343) : row z = true := by
  by_cases h : z = 342
  · subst z
    exact row_342
  · exact first_342 z (by omega)
private theorem first_344 (z : Nat) (hz : z < 344) : row z = true := by
  by_cases h : z = 343
  · subst z
    exact row_343
  · exact first_343 z (by omega)
private theorem first_345 (z : Nat) (hz : z < 345) : row z = true := by
  by_cases h : z = 344
  · subst z
    exact row_344
  · exact first_344 z (by omega)
private theorem first_346 (z : Nat) (hz : z < 346) : row z = true := by
  by_cases h : z = 345
  · subst z
    exact row_345
  · exact first_345 z (by omega)
private theorem first_347 (z : Nat) (hz : z < 347) : row z = true := by
  by_cases h : z = 346
  · subst z
    exact row_346
  · exact first_346 z (by omega)
private theorem first_348 (z : Nat) (hz : z < 348) : row z = true := by
  by_cases h : z = 347
  · subst z
    exact row_347
  · exact first_347 z (by omega)
private theorem first_349 (z : Nat) (hz : z < 349) : row z = true := by
  by_cases h : z = 348
  · subst z
    exact row_348
  · exact first_348 z (by omega)
private theorem first_350 (z : Nat) (hz : z < 350) : row z = true := by
  by_cases h : z = 349
  · subst z
    exact row_349
  · exact first_349 z (by omega)
private theorem first_351 (z : Nat) (hz : z < 351) : row z = true := by
  by_cases h : z = 350
  · subst z
    exact row_350
  · exact first_350 z (by omega)
private theorem first_352 (z : Nat) (hz : z < 352) : row z = true := by
  by_cases h : z = 351
  · subst z
    exact row_351
  · exact first_351 z (by omega)
private theorem first_353 (z : Nat) (hz : z < 353) : row z = true := by
  by_cases h : z = 352
  · subst z
    exact row_352
  · exact first_352 z (by omega)
private theorem first_354 (z : Nat) (hz : z < 354) : row z = true := by
  by_cases h : z = 353
  · subst z
    exact row_353
  · exact first_353 z (by omega)
private theorem first_355 (z : Nat) (hz : z < 355) : row z = true := by
  by_cases h : z = 354
  · subst z
    exact row_354
  · exact first_354 z (by omega)
private theorem first_356 (z : Nat) (hz : z < 356) : row z = true := by
  by_cases h : z = 355
  · subst z
    exact row_355
  · exact first_355 z (by omega)
private theorem first_357 (z : Nat) (hz : z < 357) : row z = true := by
  by_cases h : z = 356
  · subst z
    exact row_356
  · exact first_356 z (by omega)
private theorem first_358 (z : Nat) (hz : z < 358) : row z = true := by
  by_cases h : z = 357
  · subst z
    exact row_357
  · exact first_357 z (by omega)
private theorem first_359 (z : Nat) (hz : z < 359) : row z = true := by
  by_cases h : z = 358
  · subst z
    exact row_358
  · exact first_358 z (by omega)
private theorem first_360 (z : Nat) (hz : z < 360) : row z = true := by
  by_cases h : z = 359
  · subst z
    exact row_359
  · exact first_359 z (by omega)
private theorem first_361 (z : Nat) (hz : z < 361) : row z = true := by
  by_cases h : z = 360
  · subst z
    exact row_360
  · exact first_360 z (by omega)
private theorem first_362 (z : Nat) (hz : z < 362) : row z = true := by
  by_cases h : z = 361
  · subst z
    exact row_361
  · exact first_361 z (by omega)
private theorem first_363 (z : Nat) (hz : z < 363) : row z = true := by
  by_cases h : z = 362
  · subst z
    exact row_362
  · exact first_362 z (by omega)
private theorem first_364 (z : Nat) (hz : z < 364) : row z = true := by
  by_cases h : z = 363
  · subst z
    exact row_363
  · exact first_363 z (by omega)
private theorem first_365 (z : Nat) (hz : z < 365) : row z = true := by
  by_cases h : z = 364
  · subst z
    exact row_364
  · exact first_364 z (by omega)
private theorem first_366 (z : Nat) (hz : z < 366) : row z = true := by
  by_cases h : z = 365
  · subst z
    exact row_365
  · exact first_365 z (by omega)
private theorem first_367 (z : Nat) (hz : z < 367) : row z = true := by
  by_cases h : z = 366
  · subst z
    exact row_366
  · exact first_366 z (by omega)
private theorem first_368 (z : Nat) (hz : z < 368) : row z = true := by
  by_cases h : z = 367
  · subst z
    exact row_367
  · exact first_367 z (by omega)
private theorem first_369 (z : Nat) (hz : z < 369) : row z = true := by
  by_cases h : z = 368
  · subst z
    exact row_368
  · exact first_368 z (by omega)
private theorem first_370 (z : Nat) (hz : z < 370) : row z = true := by
  by_cases h : z = 369
  · subst z
    exact row_369
  · exact first_369 z (by omega)
private theorem first_371 (z : Nat) (hz : z < 371) : row z = true := by
  by_cases h : z = 370
  · subst z
    exact row_370
  · exact first_370 z (by omega)
private theorem first_372 (z : Nat) (hz : z < 372) : row z = true := by
  by_cases h : z = 371
  · subst z
    exact row_371
  · exact first_371 z (by omega)
private theorem first_373 (z : Nat) (hz : z < 373) : row z = true := by
  by_cases h : z = 372
  · subst z
    exact row_372
  · exact first_372 z (by omega)
private theorem first_374 (z : Nat) (hz : z < 374) : row z = true := by
  by_cases h : z = 373
  · subst z
    exact row_373
  · exact first_373 z (by omega)
private theorem first_375 (z : Nat) (hz : z < 375) : row z = true := by
  by_cases h : z = 374
  · subst z
    exact row_374
  · exact first_374 z (by omega)
private theorem first_376 (z : Nat) (hz : z < 376) : row z = true := by
  by_cases h : z = 375
  · subst z
    exact row_375
  · exact first_375 z (by omega)
private theorem first_377 (z : Nat) (hz : z < 377) : row z = true := by
  by_cases h : z = 376
  · subst z
    exact row_376
  · exact first_376 z (by omega)
private theorem first_378 (z : Nat) (hz : z < 378) : row z = true := by
  by_cases h : z = 377
  · subst z
    exact row_377
  · exact first_377 z (by omega)
private theorem first_379 (z : Nat) (hz : z < 379) : row z = true := by
  by_cases h : z = 378
  · subst z
    exact row_378
  · exact first_378 z (by omega)
private theorem first_380 (z : Nat) (hz : z < 380) : row z = true := by
  by_cases h : z = 379
  · subst z
    exact row_379
  · exact first_379 z (by omega)
private theorem first_381 (z : Nat) (hz : z < 381) : row z = true := by
  by_cases h : z = 380
  · subst z
    exact row_380
  · exact first_380 z (by omega)
private theorem first_382 (z : Nat) (hz : z < 382) : row z = true := by
  by_cases h : z = 381
  · subst z
    exact row_381
  · exact first_381 z (by omega)
private theorem first_383 (z : Nat) (hz : z < 383) : row z = true := by
  by_cases h : z = 382
  · subst z
    exact row_382
  · exact first_382 z (by omega)
private theorem first_384 (z : Nat) (hz : z < 384) : row z = true := by
  by_cases h : z = 383
  · subst z
    exact row_383
  · exact first_383 z (by omega)
private theorem first_385 (z : Nat) (hz : z < 385) : row z = true := by
  by_cases h : z = 384
  · subst z
    exact row_384
  · exact first_384 z (by omega)
private theorem first_386 (z : Nat) (hz : z < 386) : row z = true := by
  by_cases h : z = 385
  · subst z
    exact row_385
  · exact first_385 z (by omega)
private theorem first_387 (z : Nat) (hz : z < 387) : row z = true := by
  by_cases h : z = 386
  · subst z
    exact row_386
  · exact first_386 z (by omega)
private theorem first_388 (z : Nat) (hz : z < 388) : row z = true := by
  by_cases h : z = 387
  · subst z
    exact row_387
  · exact first_387 z (by omega)
private theorem first_389 (z : Nat) (hz : z < 389) : row z = true := by
  by_cases h : z = 388
  · subst z
    exact row_388
  · exact first_388 z (by omega)
private theorem first_390 (z : Nat) (hz : z < 390) : row z = true := by
  by_cases h : z = 389
  · subst z
    exact row_389
  · exact first_389 z (by omega)
private theorem first_391 (z : Nat) (hz : z < 391) : row z = true := by
  by_cases h : z = 390
  · subst z
    exact row_390
  · exact first_390 z (by omega)
private theorem first_392 (z : Nat) (hz : z < 392) : row z = true := by
  by_cases h : z = 391
  · subst z
    exact row_391
  · exact first_391 z (by omega)
private theorem first_393 (z : Nat) (hz : z < 393) : row z = true := by
  by_cases h : z = 392
  · subst z
    exact row_392
  · exact first_392 z (by omega)
private theorem first_394 (z : Nat) (hz : z < 394) : row z = true := by
  by_cases h : z = 393
  · subst z
    exact row_393
  · exact first_393 z (by omega)
private theorem first_395 (z : Nat) (hz : z < 395) : row z = true := by
  by_cases h : z = 394
  · subst z
    exact row_394
  · exact first_394 z (by omega)
private theorem first_396 (z : Nat) (hz : z < 396) : row z = true := by
  by_cases h : z = 395
  · subst z
    exact row_395
  · exact first_395 z (by omega)
private theorem first_397 (z : Nat) (hz : z < 397) : row z = true := by
  by_cases h : z = 396
  · subst z
    exact row_396
  · exact first_396 z (by omega)
private theorem first_398 (z : Nat) (hz : z < 398) : row z = true := by
  by_cases h : z = 397
  · subst z
    exact row_397
  · exact first_397 z (by omega)
private theorem first_399 (z : Nat) (hz : z < 399) : row z = true := by
  by_cases h : z = 398
  · subst z
    exact row_398
  · exact first_398 z (by omega)
private theorem first_400 (z : Nat) (hz : z < 400) : row z = true := by
  by_cases h : z = 399
  · subst z
    exact row_399
  · exact first_399 z (by omega)

theorem cut_costs (z t : Nat) (hz : z<400) (ht : t<25) : cutTest z t = true := by
  have hr := first_400 z hz
  change (_ && _) = true at hr
  exact List.all_eq_true.mp (andParts hr).2 t (List.mem_range.mpr ht)

theorem merge_all (z t : Nat) (hz : z<400) (ht : t<256) (h : (branch z t).legal=true) :
    potential false z ≤ (branch z t).cost + potential false (branch z t).left + potential false (branch z t).right := by
  have hr := first_400 z hz
  change (_ && _) = true at hr
  have hv := List.all_eq_true.mp (andParts hr).1 t (List.mem_range.mpr ht)
  change (_ && _) = true at hv
  have := (andParts hv).1
  simpa [h] using this

theorem merge_terminal (z t : Nat) (hz : z<400) (ht : t<256)
    (h : (branch z t).legal=true) (hT : (branch z t).allTerminal=true) :
    potential true z ≤ (branch z t).cost + potential true (branch z t).left + potential true (branch z t).right := by
  have hr := first_400 z hz
  change (_ && _) = true at hr
  have hv := List.all_eq_true.mp (andParts hr).1 t (List.mem_range.mpr ht)
  change (_ && _) = true at hv
  have := (andParts hv).2
  simpa [h,hT] using this

inductive Patch (mode : Bool) : Nat → Int → Int → Prop where
  | hole (z : Nat) : Patch mode z 0 (potential mode z)
  | leaf (z : Nat) (empty : potential mode z = 0) : Patch mode z 0 0
  | node (z t : Nat) (c d b e : Int) (hz : z<400) (ht : t<256)
      (legal : (branch z t).legal=true)
      (terminal : mode=true → (branch z t).allTerminal=true)
      (left : Patch mode (branch z t).left c b)
      (right : Patch mode (branch z t).right d e) :
      Patch mode z ((branch z t).cost+c+d) (b+e)

theorem bound_with_cuts {mode : Bool} {z : Nat} {cost boundaries : Int}
    (patch : Patch mode z cost boundaries) : potential mode z ≤ cost+boundaries := by
  induction patch with
  | hole => simp
  | leaf z h => simp [h]
  | node z t c d b e hz ht legal terminal _ _ hl hr =>
    have hj : potential mode z ≤ (branch z t).cost+potential mode (branch z t).left+potential mode (branch z t).right := by
      cases mode with
      | false => exact merge_all z t hz ht legal
      | true => exact merge_terminal z t hz ht legal (terminal rfl)
    omega

end CayleyGrowth.UnboundedContour

#print axioms CayleyGrowth.UnboundedContour.cut_costs
#print axioms CayleyGrowth.UnboundedContour.merge_all
#print axioms CayleyGrowth.UnboundedContour.merge_terminal
#print axioms CayleyGrowth.UnboundedContour.bound_with_cuts
