import Cover
import W40Leafn00015
import W40Leafn00023
import W40Leafn00026
import W40Leafn00035
import W40Leafn00039
import W40Leafn00040
import W40Leafn00041
import W40Leafn00049
import W40Leafn00052
import W40Leafn00055
import W40Leafn00058
import W40Leafn00060
import W40Leafn00061
import W40Leafn00066
import W40Leafn00069
import W40Leafn00072
import W40Leafn00073
import W40Leafn00081
import W40Leafn00084
import W40Leafn00085
import W40Leafn00087
import W40Leafn00090
import W40Leafn00096
import W40Leafn00097
import W40Leafn00098
import W40Leafn00100
import W40Leafn00104
import W40Leafn00105
import W40Leafn00109
import W40Leafn00110
import W40Leafn00111
import W40Leafn00122
import W40Leafn00125
import W40Leafn00126
import W40Leafn00127
import W40Leafn00128
import W40Leafn00130
import W40Leafn00135
import W40Leafn00136
import W40Leafn00137
import W40Leafn00138
import W40Leafn00140
import W40Leafn00141
import W40Leafn00142
import W40Leafn00143
import W40Leafn00145
import W40Leafn00146
import W40Leafn00149
import W40Leafn00150
import W40Leafn00151
import W40Leafn00152
import W40Leafn00153
import W40Leafn00155
import W40Leafn00158
import W40Leafn00159
import W40Leafn00165
import W40Leafn00167
import W40Leafn00168
import W40Leafn00171
import W40Leafn00172
import W40Leafn00174
import W40Leafn00180
import W40Leafn00182
import W40Leafn00183
import W40Leafn00184
import W40Leafn00186
import W40Leafn00189
import W40Leafn00190
import W40Leafn00193
import W40Leafn00196
import W40Leafn00197
import W40Leafn00198
import W40Leafn00199
import W40Leafn00200
import W40Leafn00201
import W40Leafn00203
import W40Leafn00205
import W40Leafn00206
import W40Leafn00207
import W40Leafn00208
import W40Leafn00210
import W40Leafn00211
import W40Leafn00212
import W40Leafn00213
import W40Leafn00214
import W40Leafn00217
import W40Leafn00219
import W40Leafn00220
import W40Leafn00221
import W40Leafn00222
import W40Leafn00223
import W40Leafn00224
import W40Leafn00225
import W40Leafn00226
import W40Leafn00227
import W40Leafn00228
import W40Leafn00229
import W40Leafn00230
import W40Leafn00231
import W40Leafn00233
import W40Leafn00234
import W40Leafn00235
import W40Leafn00236
import W40Leafn00240
import W40Leafn00242
import W40Leafn00243
import W40Leafn00246
import W40Leafn00247
import W40Leafn00248
import W40Leafn00249
import W40Leafn00250
import W40Leafn00251
import W40Leafn00252
import W40Leafn00253
import W40Leafn00254
import W40Leafn00255
import W40Leafn00256
import W40Leafn00257
import W40Leafn00258
import W40Leafn00259
import W40Leafn00260
import W40Leafn00261
import W40Leafn00262
import W40Leafn00263
import W40Leafn00264
import W40Leafn00266
import W40Leafn00267
import W40Leafn00268
import W40Leafn00269
import W40Leafn00271
import W40Leafn00272
import W40Leafn00274
import W40Leafn00275
import W40Leafn00276
import W40Leafn00277
import W40Leafn00278
import W40Leafn00281
import W40Leafn00282
import W40Leafn00284
import W40Leafn00285
import W40Leafn00286
import W40Leafn00287
import W40Leafn00288
import W40Leafn00289
import W40Leafn00290
import W40Leafn00291
import W40Leafn00292
import W40Leafn00293
import W40Leafn00294
import W40Leafn00295

namespace W40Exact
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = false → h 7 8 9 = false →
    h 5 6 7 = true → h 8 9 10 = true → cupCap6 h
end W40Exact

namespace W40Complete

set_option maxRecDepth 8192 in
theorem solution : W40Exact.H1 := by
  intro h hp h67 h78 hl hr
  exact W40Cover.cover h (W40Coloring.Outcome h)
    (W40LeafSemantic.n00015 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00023 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00026 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00035 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00039 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00040 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00041 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00049 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00052 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00055 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00058 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00060 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00061 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00066 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00069 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00072 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00073 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00081 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00084 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00085 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00087 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00090 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00096 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00097 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00098 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00100 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00104 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00105 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00109 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00110 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00111 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00122 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00125 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00126 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00127 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00128 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00130 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00135 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00136 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00137 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00138 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00140 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00141 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00142 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00143 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00145 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00146 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00149 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00150 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00151 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00152 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00153 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00155 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00158 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00159 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00165 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00167 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00168 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00171 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00172 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00174 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00180 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00182 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00183 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00184 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00186 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00189 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00190 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00193 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00196 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00197 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00198 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00199 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00200 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00201 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00203 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00205 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00206 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00207 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00208 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00210 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00211 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00212 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00213 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00214 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00217 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00219 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00220 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00221 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00222 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00223 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00224 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00225 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00226 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00227 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00228 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00229 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00230 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00231 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00233 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00234 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00235 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00236 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00240 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00242 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00243 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00246 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00247 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00248 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00249 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00250 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00251 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00252 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00253 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00254 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00255 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00256 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00257 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00258 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00259 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00260 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00261 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00262 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00263 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00264 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00266 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00267 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00268 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00269 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00271 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00272 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00274 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00275 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00276 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00277 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00278 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00281 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00282 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00284 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00285 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00286 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00287 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00288 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00289 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00290 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00291 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00292 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00293 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00294 h hp h67 h78 hl hr)
    (W40LeafSemantic.n00295 h hp h67 h78 hl hr)

end W40Complete
#print axioms W40Complete.solution
