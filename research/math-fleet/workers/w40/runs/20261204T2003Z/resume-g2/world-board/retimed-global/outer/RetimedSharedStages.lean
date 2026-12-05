import RetimedOriginalCarry
namespace W40WaveTape
open W40PackedBoard W40Joint W40SharedWorlds
/-- Normalization may change the representation, but the type forces its exact result board. -/
theorem advance_value {rs : List Region} (old : State rs) (page length : Nat)
    (new : {b : Board // sweep ((W40RiceTape.span page length).map W40RetimedOriginalRows.read) mask old.val = b}) :
    (advance old page length new).val = sweep ((W40RiceTape.span page length).map W40RetimedOriginalRows.read) mask old.val :=
  new.property.symm

theorem advance_unique {rs : List Region} (old : State rs) (page length : Nat)
    (x y : {b : Board // sweep ((W40RiceTape.span page length).map W40RetimedOriginalRows.read) mask old.val = b}) :
    advance old page length x = advance old page length y := by
  apply Subtype.ext
  exact x.property.symm.trans y.property

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b1 := advance initial 0 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b2 := advance b1 2 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b3 := advance b2 4 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b4 := advance b3 6 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b5 := advance b4 8 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b6 := advance b5 10 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b7 := advance b6 12 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b8 := advance b7 14 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b9 := advance b8 16 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b10 := advance b9 18 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b11 := advance b10 21 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b12 := advance b11 23 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b13 := advance b12 25 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b14 := advance b13 27 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b15 := advance b14 30 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b16 := advance b15 33 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b17 := advance b16 35 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b18 := advance b17 37 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b19 := advance b18 40 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b20 := advance b19 42 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b21 := advance b20 44 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b22 := advance b21 47 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b23 := advance b22 48 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b24 := advance b23 51 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b25 := advance b24 54 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b26 := advance b25 56 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b27 := advance b26 58 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b28 := advance b27 60 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b29 := advance b28 62 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b30 := advance b29 64 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b31 := advance b30 66 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b32 := advance b31 68 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b33 := advance b32 70 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b34 := advance b33 72 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b35 := advance b34 74 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b36 := advance b35 76 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b37 := advance b36 79 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b38 := advance b37 81 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b39 := advance b38 83 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b40 := advance b39 85 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b41 := advance b40 87 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b42 := advance b41 90 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b43 := advance b42 92 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b44 := advance b43 94 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b45 := advance b44 96 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b46 := advance b45 98 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b47 := advance b46 100 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b48 := advance b47 102 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b49 := advance b48 104 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b50 := advance b49 106 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b51 := advance b50 109 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b52 := advance b51 111 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b53 := advance b52 113 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b54 := advance b53 116 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b55 := advance b54 118 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b56 := advance b55 120 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b57 := advance b56 122 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b58 := advance b57 124 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b59 := advance b58 126 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b60 := advance b59 128 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b61 := advance b60 131 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b62 := advance b61 133 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b63 := advance b62 135 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b64 := advance b63 136 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b65 := advance b64 138 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b66 := advance b65 140 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b67 := advance b66 142 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b68 := advance b67 144 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b69 := advance b68 146 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b70 := advance b69 147 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b71 := advance b70 148 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b72 := advance b71 149 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b73 := advance b72 152 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b74 := advance b73 154 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b75 := advance b74 155 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b76 := advance b75 157 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b77 := advance b76 159 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b78 := advance b77 161 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b79 := advance b78 163 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b80 := advance b79 165 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b81 := advance b80 167 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b82 := advance b81 169 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b83 := advance b82 171 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b84 := advance b83 173 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b85 := advance b84 175 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b86 := advance b85 176 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b87 := advance b86 178 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b88 := advance b87 180 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b89 := advance b88 183 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b90 := advance b89 185 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b91 := advance b90 187 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b92 := advance b91 189 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b93 := advance b92 191 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b94 := advance b93 194 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b95 := advance b94 196 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b96 := advance b95 198 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b97 := advance b96 200 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b98 := advance b97 202 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b99 := advance b98 204 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b100 := advance b99 206 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b101 := advance b100 209 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b102 := advance b101 211 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b103 := advance b102 214 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b104 := advance b103 216 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b105 := advance b104 218 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b106 := advance b105 220 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b107 := advance b106 223 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b108 := advance b107 225 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b109 := advance b108 228 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b110 := advance b109 230 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b111 := advance b110 232 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b112 := advance b111 234 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b113 := advance b112 236 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b114 := advance b113 238 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b115 := advance b114 241 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b116 := advance b115 244 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b117 := advance b116 246 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b118 := advance b117 248 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b119 := advance b118 250 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b120 := advance b119 252 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b121 := advance b120 254 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b122 := advance b121 255 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b123 := advance b122 257 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b124 := advance b123 259 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b125 := advance b124 261 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b126 := advance b125 263 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b127 := advance b126 265 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b128 := advance b127 267 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b129 := advance b128 269 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b130 := advance b129 271 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b131 := advance b130 274 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b132 := advance b131 276 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b133 := advance b132 278 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b134 := advance b133 281 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b135 := advance b134 283 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b136 := advance b135 285 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b137 := advance b136 287 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b138 := advance b137 289 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b139 := advance b138 291 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b140 := advance b139 293 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b141 := advance b140 295 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b142 := advance b141 297 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b143 := advance b142 299 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b144 := advance b143 301 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b145 := advance b144 303 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b146 := advance b145 306 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b147 := advance b146 308 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b148 := advance b147 310 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b149 := advance b148 312 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b150 := advance b149 315 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b151 := advance b150 317 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b152 := advance b151 319 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b153 := advance b152 321 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b154 := advance b153 323 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b155 := advance b154 325 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b156 := advance b155 326 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b157 := advance b156 328 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b158 := advance b157 330 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b159 := advance b158 332 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b160 := advance b159 333 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b161 := advance b160 335 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b162 := advance b161 337 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b163 := advance b162 339 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b164 := advance b163 341 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b165 := advance b164 343 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b166 := advance b165 346 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b167 := advance b166 348 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b168 := advance b167 350 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b169 := advance b168 352 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b170 := advance b169 354 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b171 := advance b170 356 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b172 := advance b171 358 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b173 := advance b172 360 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b174 := advance b173 363 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b175 := advance b174 365 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b176 := advance b175 367 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b177 := advance b176 369 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b178 := advance b177 371 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b179 := advance b178 374 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b180 := advance b179 376 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b181 := advance b180 378 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b182 := advance b181 380 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b183 := advance b182 382 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b184 := advance b183 384 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b185 := advance b184 386 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b186 := advance b185 388 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b187 := advance b186 390 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b188 := advance b187 392 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b189 := advance b188 394 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b190 := advance b189 396 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b191 := advance b190 398 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b192 := advance b191 400 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b193 := advance b192 402 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b194 := advance b193 404 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b195 := advance b194 406 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b196 := advance b195 408 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b197 := advance b196 410 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b198 := advance b197 412 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b199 := advance b198 414 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b200 := advance b199 416 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b201 := advance b200 418 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b202 := advance b201 420 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b203 := advance b202 422 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b204 := advance b203 424 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b205 := advance b204 426 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b206 := advance b205 428 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b207 := advance b206 430 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b208 := advance b207 432 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b209 := advance b208 434 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b210 := advance b209 436 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b211 := advance b210 438 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b212 := advance b211 440 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b213 := advance b212 442 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b214 := advance b213 444 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b215 := advance b214 446 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b216 := advance b215 448 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b217 := advance b216 450 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b218 := advance b217 452 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b219 := advance b218 454 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b220 := advance b219 456 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b221 := advance b220 458 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b222 := advance b221 460 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b223 := advance b222 462 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b224 := advance b223 464 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b225 := advance b224 466 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b226 := advance b225 468 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b227 := advance b226 470 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b228 := advance b227 472 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b229 := advance b228 474 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b230 := advance b229 476 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b231 := advance b230 478 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b232 := advance b231 480 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b233 := advance b232 482 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b234 := advance b233 483 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b235 := advance b234 485 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b236 := advance b235 487 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b237 := advance b236 489 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b238 := advance b237 491 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b239 := advance b238 493 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b240 := advance b239 495 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b241 := advance b240 497 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b242 := advance b241 499 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b243 := advance b242 502 1 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b244 := advance b243 503 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b245 := advance b244 505 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b246 := advance b245 507 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b247 := advance b246 509 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b248 := advance b247 511 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b249 := advance b248 513 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b250 := advance b249 515 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b251 := advance b250 517 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b252 := advance b251 519 3 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b253 := advance b252 522 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b254 := advance b253 524 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b255 := advance b254 526 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b256 := advance b255 528 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b257 := advance b256 530 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b258 := advance b257 532 2 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b259 := advance b258 534 4 ⟨_,rfl⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def b260 := advance b259 538 11 ⟨_,rfl⟩
end W40WaveTape
#print axioms W40WaveTape.advance_unique
#print axioms W40WaveTape.b260
