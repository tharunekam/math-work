import MirrorCover
import W40Leafn00015
import W40Leafn00023
import W40Leafn00026
import W40Leafn00039
import W40Leafn00040
import W40Leafn00041
import W40Leafn00052
import W40Leafn00058
import W40Leafn00060
import W40Leafn00061
import W40Leafn00069
import W40Leafn00072
import W40Leafn00073
import W40Leafn00081
import W40Leafn00084
import W40Leafn00085
import W40Leafn00090
import W40Leafn00098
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
import W40Leafn00142
import W40Leafn00143
import W40Leafn00145
import W40Leafn00149
import W40Leafn00152
import W40Leafn00153
import W40Leafn00155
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
import W40Leafn00203
import W40Leafn00206
import W40Leafn00207
import W40Leafn00208
import W40Leafn00210
import W40Leafn00212
import W40Leafn00213
import W40Leafn00222
import W40Leafn00223
import W40Leafn00224
import W40Leafn00226
import W40Leafn00228
import W40Leafn00229
import W40Leafn00230
import W40Leafn00231
import W40Leafn00233
import W40Leafn00234
import W40Leafn00235
import W40Leafn00236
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
import W40Leafn00262
import W40Leafn00271
import W40Leafn00274
import W40Leafn00275
import W40Leafn00278
import W40Leafn00281
import W40Leafn00282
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

/-! Instantiate the reflection cover with the original kernel-checked geometric implications. -/
namespace W40MirrorRoot
open W40Coloring W40MirrorCover
private theorem leaves : Leaves where
  n00015 := W40LeafSemantic.n00015
  n00023 := W40LeafSemantic.n00023
  n00026 := W40LeafSemantic.n00026
  n00039 := W40LeafSemantic.n00039
  n00040 := W40LeafSemantic.n00040
  n00041 := W40LeafSemantic.n00041
  n00052 := W40LeafSemantic.n00052
  n00058 := W40LeafSemantic.n00058
  n00060 := W40LeafSemantic.n00060
  n00061 := W40LeafSemantic.n00061
  n00069 := W40LeafSemantic.n00069
  n00072 := W40LeafSemantic.n00072
  n00073 := W40LeafSemantic.n00073
  n00081 := W40LeafSemantic.n00081
  n00084 := W40LeafSemantic.n00084
  n00085 := W40LeafSemantic.n00085
  n00090 := W40LeafSemantic.n00090
  n00098 := W40LeafSemantic.n00098
  n00104 := W40LeafSemantic.n00104
  n00105 := W40LeafSemantic.n00105
  n00109 := W40LeafSemantic.n00109
  n00110 := W40LeafSemantic.n00110
  n00111 := W40LeafSemantic.n00111
  n00122 := W40LeafSemantic.n00122
  n00125 := W40LeafSemantic.n00125
  n00126 := W40LeafSemantic.n00126
  n00127 := W40LeafSemantic.n00127
  n00128 := W40LeafSemantic.n00128
  n00130 := W40LeafSemantic.n00130
  n00135 := W40LeafSemantic.n00135
  n00142 := W40LeafSemantic.n00142
  n00143 := W40LeafSemantic.n00143
  n00145 := W40LeafSemantic.n00145
  n00149 := W40LeafSemantic.n00149
  n00152 := W40LeafSemantic.n00152
  n00153 := W40LeafSemantic.n00153
  n00155 := W40LeafSemantic.n00155
  n00165 := W40LeafSemantic.n00165
  n00167 := W40LeafSemantic.n00167
  n00168 := W40LeafSemantic.n00168
  n00171 := W40LeafSemantic.n00171
  n00172 := W40LeafSemantic.n00172
  n00174 := W40LeafSemantic.n00174
  n00180 := W40LeafSemantic.n00180
  n00182 := W40LeafSemantic.n00182
  n00183 := W40LeafSemantic.n00183
  n00184 := W40LeafSemantic.n00184
  n00186 := W40LeafSemantic.n00186
  n00189 := W40LeafSemantic.n00189
  n00190 := W40LeafSemantic.n00190
  n00193 := W40LeafSemantic.n00193
  n00196 := W40LeafSemantic.n00196
  n00197 := W40LeafSemantic.n00197
  n00198 := W40LeafSemantic.n00198
  n00199 := W40LeafSemantic.n00199
  n00203 := W40LeafSemantic.n00203
  n00206 := W40LeafSemantic.n00206
  n00207 := W40LeafSemantic.n00207
  n00208 := W40LeafSemantic.n00208
  n00210 := W40LeafSemantic.n00210
  n00212 := W40LeafSemantic.n00212
  n00213 := W40LeafSemantic.n00213
  n00222 := W40LeafSemantic.n00222
  n00223 := W40LeafSemantic.n00223
  n00224 := W40LeafSemantic.n00224
  n00226 := W40LeafSemantic.n00226
  n00228 := W40LeafSemantic.n00228
  n00229 := W40LeafSemantic.n00229
  n00230 := W40LeafSemantic.n00230
  n00231 := W40LeafSemantic.n00231
  n00233 := W40LeafSemantic.n00233
  n00234 := W40LeafSemantic.n00234
  n00235 := W40LeafSemantic.n00235
  n00236 := W40LeafSemantic.n00236
  n00243 := W40LeafSemantic.n00243
  n00246 := W40LeafSemantic.n00246
  n00247 := W40LeafSemantic.n00247
  n00248 := W40LeafSemantic.n00248
  n00249 := W40LeafSemantic.n00249
  n00250 := W40LeafSemantic.n00250
  n00251 := W40LeafSemantic.n00251
  n00252 := W40LeafSemantic.n00252
  n00253 := W40LeafSemantic.n00253
  n00254 := W40LeafSemantic.n00254
  n00255 := W40LeafSemantic.n00255
  n00256 := W40LeafSemantic.n00256
  n00257 := W40LeafSemantic.n00257
  n00258 := W40LeafSemantic.n00258
  n00259 := W40LeafSemantic.n00259
  n00262 := W40LeafSemantic.n00262
  n00271 := W40LeafSemantic.n00271
  n00274 := W40LeafSemantic.n00274
  n00275 := W40LeafSemantic.n00275
  n00278 := W40LeafSemantic.n00278
  n00281 := W40LeafSemantic.n00281
  n00282 := W40LeafSemantic.n00282
  n00286 := W40LeafSemantic.n00286
  n00287 := W40LeafSemantic.n00287
  n00288 := W40LeafSemantic.n00288
  n00289 := W40LeafSemantic.n00289
  n00290 := W40LeafSemantic.n00290
  n00291 := W40LeafSemantic.n00291
  n00292 := W40LeafSemantic.n00292
  n00293 := W40LeafSemantic.n00293
  n00294 := W40LeafSemantic.n00294
  n00295 := W40LeafSemantic.n00295
theorem outcome (h : Coloring) (hp : Packet h) (h67 : h 6 7 8 = false) (h78 : h 7 8 9 = false) (hl : h 5 6 7 = true) (hr : h 8 9 10 = true) : Outcome h := cover leaves h hp h67 h78 hl hr
end W40MirrorRoot
#print axioms W40MirrorRoot.outcome
