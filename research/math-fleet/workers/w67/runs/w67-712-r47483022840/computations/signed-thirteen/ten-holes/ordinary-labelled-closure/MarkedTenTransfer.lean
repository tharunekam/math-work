prelude
import Init.Omega
import FleetHelpers.UncoveredPairTerminal
import FleetHelpers.MarkedRelabelling

namespace FleetHelpers.MarkedTenTransfer

open FleetHelpers.MarkedRelabelling

def bit (value : Bool) : Nat := if value then 1 else 0

def possiblePairs : List Nat := [5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48, 65, 66, 68, 72, 80, 96, 129, 130, 132, 136, 144, 160, 192, 257, 258, 260, 264, 272, 288, 320, 384]

def newLinkCount (link : Nat → Bool) : Nat :=
  bit (link 3) + ((((((bit (link 5)) + (bit (link 6))) + ((bit (link 9)) + (bit (link 10)))) + (((bit (link 12)) + (bit (link 17))) + ((bit (link 18)) + (bit (link 20))))) + ((((bit (link 24)) + (bit (link 33))) + ((bit (link 34)) + (bit (link 36)))) + (((bit (link 40)) + (bit (link 48))) + ((bit (link 65)) + ((bit (link 66)) + (bit (link 68))))))) + (((((bit (link 72)) + (bit (link 80))) + ((bit (link 96)) + (bit (link 129)))) + (((bit (link 130)) + (bit (link 132))) + ((bit (link 136)) + ((bit (link 144)) + (bit (link 160)))))) + ((((bit (link 192)) + (bit (link 257))) + ((bit (link 258)) + (bit (link 260)))) + (((bit (link 264)) + (bit (link 272))) + ((bit (link 288)) + ((bit (link 320)) + (bit (link 384))))))))

def closesTetrahedron (link : Nat → Bool) (oldTriple : Nat) : Bool :=
  allOf link (possiblePairs.filter (fun p => (oldTriple &&& p) == p))

private theorem bounded (b : Bool) : bit b ≤ 1 := by cases b <;> decide

private theorem missingPair (a b c : Bool) (avoid : (a && (b && (c && true))) = false) :
    bit a + (bit b + bit c) ≤ 2 := by
  cases a <;> cases b <;> cases c <;> simp [bit] at *

private theorem noExtension1 (link : Nat → Bool)
    (count : newLinkCount link = 22) (zero : link 3 = false)
    (avoid : ∀ t ∈ [37, 38, 41, 42, 44, 49, 50, 52, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 133, 134, 137, 138, 140, 145, 146, 148, 152, 168, 176, 193, 194, 196, 224, 261, 262, 265, 266, 268, 273, 274, 276, 280, 296, 304, 321, 322, 324, 352, 385, 386, 416], closesTetrahedron link t = false) : False := by
  have size : ((((((bit (link 5)) + (bit (link 6))) + ((bit (link 9)) + (bit (link 10)))) + (((bit (link 12)) + (bit (link 17))) + ((bit (link 18)) + (bit (link 20))))) + ((((bit (link 24)) + (bit (link 33))) + ((bit (link 34)) + (bit (link 36)))) + (((bit (link 40)) + (bit (link 48))) + ((bit (link 65)) + ((bit (link 66)) + (bit (link 68))))))) + (((((bit (link 72)) + (bit (link 80))) + ((bit (link 96)) + (bit (link 129)))) + (((bit (link 130)) + (bit (link 132))) + ((bit (link 136)) + ((bit (link 144)) + (bit (link 160)))))) + ((((bit (link 192)) + (bit (link 257))) + ((bit (link 258)) + (bit (link 260)))) + (((bit (link 264)) + (bit (link 272))) + ((bit (link 288)) + ((bit (link 320)) + (bit (link 384)))))))) = 22 := by simpa [newLinkCount, bit, zero] using count
  have h0 := missingPair (link 5) (link 33) (link 36) (avoid 37 (by decide))
  have h1 := missingPair (link 6) (link 34) (link 36) (avoid 38 (by decide))
  have h2 := missingPair (link 9) (link 33) (link 40) (avoid 41 (by decide))
  have h3 := missingPair (link 10) (link 34) (link 40) (avoid 42 (by decide))
  have h4 := missingPair (link 12) (link 36) (link 40) (avoid 44 (by decide))
  have h5 := missingPair (link 17) (link 33) (link 48) (avoid 49 (by decide))
  have h6 := missingPair (link 18) (link 34) (link 48) (avoid 50 (by decide))
  have h7 := missingPair (link 20) (link 36) (link 48) (avoid 52 (by decide))
  have h8 := missingPair (link 9) (link 65) (link 72) (avoid 73 (by decide))
  have h9 := missingPair (link 10) (link 66) (link 72) (avoid 74 (by decide))
  have h10 := missingPair (link 12) (link 68) (link 72) (avoid 76 (by decide))
  have h11 := missingPair (link 17) (link 65) (link 80) (avoid 81 (by decide))
  have h12 := missingPair (link 18) (link 66) (link 80) (avoid 82 (by decide))
  have h13 := missingPair (link 20) (link 68) (link 80) (avoid 84 (by decide))
  have h14 := missingPair (link 24) (link 72) (link 80) (avoid 88 (by decide))
  have h15 := missingPair (link 33) (link 65) (link 96) (avoid 97 (by decide))
  have h16 := missingPair (link 34) (link 66) (link 96) (avoid 98 (by decide))
  have h17 := missingPair (link 36) (link 68) (link 96) (avoid 100 (by decide))
  have h18 := missingPair (link 5) (link 129) (link 132) (avoid 133 (by decide))
  have h19 := missingPair (link 6) (link 130) (link 132) (avoid 134 (by decide))
  have h20 := missingPair (link 9) (link 129) (link 136) (avoid 137 (by decide))
  have h21 := missingPair (link 10) (link 130) (link 136) (avoid 138 (by decide))
  have h22 := missingPair (link 12) (link 132) (link 136) (avoid 140 (by decide))
  have h23 := missingPair (link 17) (link 129) (link 144) (avoid 145 (by decide))
  have h24 := missingPair (link 18) (link 130) (link 144) (avoid 146 (by decide))
  have h25 := missingPair (link 20) (link 132) (link 144) (avoid 148 (by decide))
  have h26 := missingPair (link 24) (link 136) (link 144) (avoid 152 (by decide))
  have h27 := missingPair (link 40) (link 136) (link 160) (avoid 168 (by decide))
  have h28 := missingPair (link 48) (link 144) (link 160) (avoid 176 (by decide))
  have h29 := missingPair (link 65) (link 129) (link 192) (avoid 193 (by decide))
  have h30 := missingPair (link 66) (link 130) (link 192) (avoid 194 (by decide))
  have h31 := missingPair (link 68) (link 132) (link 192) (avoid 196 (by decide))
  have h32 := missingPair (link 96) (link 160) (link 192) (avoid 224 (by decide))
  have h33 := missingPair (link 5) (link 257) (link 260) (avoid 261 (by decide))
  have h34 := missingPair (link 6) (link 258) (link 260) (avoid 262 (by decide))
  have h35 := missingPair (link 9) (link 257) (link 264) (avoid 265 (by decide))
  have h36 := missingPair (link 10) (link 258) (link 264) (avoid 266 (by decide))
  have h37 := missingPair (link 12) (link 260) (link 264) (avoid 268 (by decide))
  have h38 := missingPair (link 17) (link 257) (link 272) (avoid 273 (by decide))
  have h39 := missingPair (link 18) (link 258) (link 272) (avoid 274 (by decide))
  have h40 := missingPair (link 20) (link 260) (link 272) (avoid 276 (by decide))
  have h41 := missingPair (link 24) (link 264) (link 272) (avoid 280 (by decide))
  have h42 := missingPair (link 40) (link 264) (link 288) (avoid 296 (by decide))
  have h43 := missingPair (link 48) (link 272) (link 288) (avoid 304 (by decide))
  have h44 := missingPair (link 65) (link 257) (link 320) (avoid 321 (by decide))
  have h45 := missingPair (link 66) (link 258) (link 320) (avoid 322 (by decide))
  have h46 := missingPair (link 68) (link 260) (link 320) (avoid 324 (by decide))
  have h47 := missingPair (link 96) (link 288) (link 320) (avoid 352 (by decide))
  have h48 := missingPair (link 129) (link 257) (link 384) (avoid 385 (by decide))
  have h49 := missingPair (link 130) (link 258) (link 384) (avoid 386 (by decide))
  have h50 := missingPair (link 160) (link 288) (link 384) (avoid 416 (by decide))
  exact FleetHelpers.UncoveredPairTerminal.parent1
    (bit (link 5)) (bit (link 6)) (bit (link 9)) (bit (link 10)) (bit (link 12)) (bit (link 17)) (bit (link 18)) (bit (link 20)) (bit (link 24)) (bit (link 33)) (bit (link 34)) (bit (link 36)) (bit (link 40)) (bit (link 48)) (bit (link 65)) (bit (link 66)) (bit (link 68)) (bit (link 72)) (bit (link 80)) (bit (link 96)) (bit (link 129)) (bit (link 130)) (bit (link 132)) (bit (link 136)) (bit (link 144)) (bit (link 160)) (bit (link 192)) (bit (link 257)) (bit (link 258)) (bit (link 260)) (bit (link 264)) (bit (link 272)) (bit (link 288)) (bit (link 320)) (bit (link 384))
    size (bounded (link 5)) (bounded (link 6)) (bounded (link 9)) (bounded (link 10)) (bounded (link 12)) (bounded (link 17)) (bounded (link 18)) (bounded (link 20)) (bounded (link 24)) (bounded (link 33)) (bounded (link 34)) (bounded (link 36)) (bounded (link 40)) (bounded (link 48)) (bounded (link 65)) (bounded (link 66)) (bounded (link 68)) (bounded (link 72)) (bounded (link 80)) (bounded (link 96)) (bounded (link 129)) (bounded (link 130)) (bounded (link 132)) (bounded (link 136)) (bounded (link 144)) (bounded (link 160)) (bounded (link 192)) (bounded (link 257)) (bounded (link 258)) (bounded (link 260)) (bounded (link 264)) (bounded (link 272)) (bounded (link 288)) (bounded (link 320)) (bounded (link 384))
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50

private theorem noExtension2 (link : Nat → Bool)
    (count : newLinkCount link = 22) (zero : link 3 = false)
    (avoid : ∀ t ∈ [13, 14, 21, 22, 25, 26, 37, 38, 41, 42, 49, 50, 69, 70, 73, 74, 81, 82, 97, 98, 140, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 261, 262, 265, 266, 273, 274, 292, 296, 304, 324, 328, 336, 352, 385, 386, 388, 392, 400], closesTetrahedron link t = false) : False := by
  have size : ((((((bit (link 5)) + (bit (link 6))) + ((bit (link 9)) + (bit (link 10)))) + (((bit (link 12)) + (bit (link 17))) + ((bit (link 18)) + (bit (link 20))))) + ((((bit (link 24)) + (bit (link 33))) + ((bit (link 34)) + (bit (link 36)))) + (((bit (link 40)) + (bit (link 48))) + ((bit (link 65)) + ((bit (link 66)) + (bit (link 68))))))) + (((((bit (link 72)) + (bit (link 80))) + ((bit (link 96)) + (bit (link 129)))) + (((bit (link 130)) + (bit (link 132))) + ((bit (link 136)) + ((bit (link 144)) + (bit (link 160)))))) + ((((bit (link 192)) + (bit (link 257))) + ((bit (link 258)) + (bit (link 260)))) + (((bit (link 264)) + (bit (link 272))) + ((bit (link 288)) + ((bit (link 320)) + (bit (link 384)))))))) = 22 := by simpa [newLinkCount, bit, zero] using count
  have h0 := missingPair (link 5) (link 9) (link 12) (avoid 13 (by decide))
  have h1 := missingPair (link 6) (link 10) (link 12) (avoid 14 (by decide))
  have h2 := missingPair (link 5) (link 17) (link 20) (avoid 21 (by decide))
  have h3 := missingPair (link 6) (link 18) (link 20) (avoid 22 (by decide))
  have h4 := missingPair (link 9) (link 17) (link 24) (avoid 25 (by decide))
  have h5 := missingPair (link 10) (link 18) (link 24) (avoid 26 (by decide))
  have h6 := missingPair (link 5) (link 33) (link 36) (avoid 37 (by decide))
  have h7 := missingPair (link 6) (link 34) (link 36) (avoid 38 (by decide))
  have h8 := missingPair (link 9) (link 33) (link 40) (avoid 41 (by decide))
  have h9 := missingPair (link 10) (link 34) (link 40) (avoid 42 (by decide))
  have h10 := missingPair (link 17) (link 33) (link 48) (avoid 49 (by decide))
  have h11 := missingPair (link 18) (link 34) (link 48) (avoid 50 (by decide))
  have h12 := missingPair (link 5) (link 65) (link 68) (avoid 69 (by decide))
  have h13 := missingPair (link 6) (link 66) (link 68) (avoid 70 (by decide))
  have h14 := missingPair (link 9) (link 65) (link 72) (avoid 73 (by decide))
  have h15 := missingPair (link 10) (link 66) (link 72) (avoid 74 (by decide))
  have h16 := missingPair (link 17) (link 65) (link 80) (avoid 81 (by decide))
  have h17 := missingPair (link 18) (link 66) (link 80) (avoid 82 (by decide))
  have h18 := missingPair (link 33) (link 65) (link 96) (avoid 97 (by decide))
  have h19 := missingPair (link 34) (link 66) (link 96) (avoid 98 (by decide))
  have h20 := missingPair (link 12) (link 132) (link 136) (avoid 140 (by decide))
  have h21 := missingPair (link 20) (link 132) (link 144) (avoid 148 (by decide))
  have h22 := missingPair (link 24) (link 136) (link 144) (avoid 152 (by decide))
  have h23 := missingPair (link 33) (link 129) (link 160) (avoid 161 (by decide))
  have h24 := missingPair (link 34) (link 130) (link 160) (avoid 162 (by decide))
  have h25 := missingPair (link 36) (link 132) (link 160) (avoid 164 (by decide))
  have h26 := missingPair (link 40) (link 136) (link 160) (avoid 168 (by decide))
  have h27 := missingPair (link 48) (link 144) (link 160) (avoid 176 (by decide))
  have h28 := missingPair (link 65) (link 129) (link 192) (avoid 193 (by decide))
  have h29 := missingPair (link 66) (link 130) (link 192) (avoid 194 (by decide))
  have h30 := missingPair (link 68) (link 132) (link 192) (avoid 196 (by decide))
  have h31 := missingPair (link 72) (link 136) (link 192) (avoid 200 (by decide))
  have h32 := missingPair (link 80) (link 144) (link 192) (avoid 208 (by decide))
  have h33 := missingPair (link 5) (link 257) (link 260) (avoid 261 (by decide))
  have h34 := missingPair (link 6) (link 258) (link 260) (avoid 262 (by decide))
  have h35 := missingPair (link 9) (link 257) (link 264) (avoid 265 (by decide))
  have h36 := missingPair (link 10) (link 258) (link 264) (avoid 266 (by decide))
  have h37 := missingPair (link 17) (link 257) (link 272) (avoid 273 (by decide))
  have h38 := missingPair (link 18) (link 258) (link 272) (avoid 274 (by decide))
  have h39 := missingPair (link 36) (link 260) (link 288) (avoid 292 (by decide))
  have h40 := missingPair (link 40) (link 264) (link 288) (avoid 296 (by decide))
  have h41 := missingPair (link 48) (link 272) (link 288) (avoid 304 (by decide))
  have h42 := missingPair (link 68) (link 260) (link 320) (avoid 324 (by decide))
  have h43 := missingPair (link 72) (link 264) (link 320) (avoid 328 (by decide))
  have h44 := missingPair (link 80) (link 272) (link 320) (avoid 336 (by decide))
  have h45 := missingPair (link 96) (link 288) (link 320) (avoid 352 (by decide))
  have h46 := missingPair (link 129) (link 257) (link 384) (avoid 385 (by decide))
  have h47 := missingPair (link 130) (link 258) (link 384) (avoid 386 (by decide))
  have h48 := missingPair (link 132) (link 260) (link 384) (avoid 388 (by decide))
  have h49 := missingPair (link 136) (link 264) (link 384) (avoid 392 (by decide))
  have h50 := missingPair (link 144) (link 272) (link 384) (avoid 400 (by decide))
  exact FleetHelpers.UncoveredPairTerminal.parent2
    (bit (link 5)) (bit (link 6)) (bit (link 9)) (bit (link 10)) (bit (link 12)) (bit (link 17)) (bit (link 18)) (bit (link 20)) (bit (link 24)) (bit (link 33)) (bit (link 34)) (bit (link 36)) (bit (link 40)) (bit (link 48)) (bit (link 65)) (bit (link 66)) (bit (link 68)) (bit (link 72)) (bit (link 80)) (bit (link 96)) (bit (link 129)) (bit (link 130)) (bit (link 132)) (bit (link 136)) (bit (link 144)) (bit (link 160)) (bit (link 192)) (bit (link 257)) (bit (link 258)) (bit (link 260)) (bit (link 264)) (bit (link 272)) (bit (link 288)) (bit (link 320)) (bit (link 384))
    size (bounded (link 5)) (bounded (link 6)) (bounded (link 9)) (bounded (link 10)) (bounded (link 12)) (bounded (link 17)) (bounded (link 18)) (bounded (link 20)) (bounded (link 24)) (bounded (link 33)) (bounded (link 34)) (bounded (link 36)) (bounded (link 40)) (bounded (link 48)) (bounded (link 65)) (bounded (link 66)) (bounded (link 68)) (bounded (link 72)) (bounded (link 80)) (bounded (link 96)) (bounded (link 129)) (bounded (link 130)) (bounded (link 132)) (bounded (link 136)) (bounded (link 144)) (bounded (link 160)) (bounded (link 192)) (bounded (link 257)) (bounded (link 258)) (bounded (link 260)) (bounded (link 264)) (bounded (link 272)) (bounded (link 288)) (bounded (link 320)) (bounded (link 384))
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50

private theorem noExtension3 (link : Nat → Bool)
    (count : newLinkCount link = 22) (zero : link 3 = false)
    (avoid : ∀ t ∈ [37, 38, 41, 42, 49, 50, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112, 133, 134, 137, 138, 140, 145, 146, 148, 152, 164, 168, 176, 193, 194, 224, 261, 262, 265, 266, 268, 273, 274, 276, 280, 292, 296, 304, 321, 322, 352, 385, 386, 416], closesTetrahedron link t = false) : False := by
  have size : ((((((bit (link 5)) + (bit (link 6))) + ((bit (link 9)) + (bit (link 10)))) + (((bit (link 12)) + (bit (link 17))) + ((bit (link 18)) + (bit (link 20))))) + ((((bit (link 24)) + (bit (link 33))) + ((bit (link 34)) + (bit (link 36)))) + (((bit (link 40)) + (bit (link 48))) + ((bit (link 65)) + ((bit (link 66)) + (bit (link 68))))))) + (((((bit (link 72)) + (bit (link 80))) + ((bit (link 96)) + (bit (link 129)))) + (((bit (link 130)) + (bit (link 132))) + ((bit (link 136)) + ((bit (link 144)) + (bit (link 160)))))) + ((((bit (link 192)) + (bit (link 257))) + ((bit (link 258)) + (bit (link 260)))) + (((bit (link 264)) + (bit (link 272))) + ((bit (link 288)) + ((bit (link 320)) + (bit (link 384)))))))) = 22 := by simpa [newLinkCount, bit, zero] using count
  have h0 := missingPair (link 5) (link 33) (link 36) (avoid 37 (by decide))
  have h1 := missingPair (link 6) (link 34) (link 36) (avoid 38 (by decide))
  have h2 := missingPair (link 9) (link 33) (link 40) (avoid 41 (by decide))
  have h3 := missingPair (link 10) (link 34) (link 40) (avoid 42 (by decide))
  have h4 := missingPair (link 17) (link 33) (link 48) (avoid 49 (by decide))
  have h5 := missingPair (link 18) (link 34) (link 48) (avoid 50 (by decide))
  have h6 := missingPair (link 5) (link 65) (link 68) (avoid 69 (by decide))
  have h7 := missingPair (link 6) (link 66) (link 68) (avoid 70 (by decide))
  have h8 := missingPair (link 9) (link 65) (link 72) (avoid 73 (by decide))
  have h9 := missingPair (link 10) (link 66) (link 72) (avoid 74 (by decide))
  have h10 := missingPair (link 12) (link 68) (link 72) (avoid 76 (by decide))
  have h11 := missingPair (link 17) (link 65) (link 80) (avoid 81 (by decide))
  have h12 := missingPair (link 18) (link 66) (link 80) (avoid 82 (by decide))
  have h13 := missingPair (link 20) (link 68) (link 80) (avoid 84 (by decide))
  have h14 := missingPair (link 24) (link 72) (link 80) (avoid 88 (by decide))
  have h15 := missingPair (link 36) (link 68) (link 96) (avoid 100 (by decide))
  have h16 := missingPair (link 40) (link 72) (link 96) (avoid 104 (by decide))
  have h17 := missingPair (link 48) (link 80) (link 96) (avoid 112 (by decide))
  have h18 := missingPair (link 5) (link 129) (link 132) (avoid 133 (by decide))
  have h19 := missingPair (link 6) (link 130) (link 132) (avoid 134 (by decide))
  have h20 := missingPair (link 9) (link 129) (link 136) (avoid 137 (by decide))
  have h21 := missingPair (link 10) (link 130) (link 136) (avoid 138 (by decide))
  have h22 := missingPair (link 12) (link 132) (link 136) (avoid 140 (by decide))
  have h23 := missingPair (link 17) (link 129) (link 144) (avoid 145 (by decide))
  have h24 := missingPair (link 18) (link 130) (link 144) (avoid 146 (by decide))
  have h25 := missingPair (link 20) (link 132) (link 144) (avoid 148 (by decide))
  have h26 := missingPair (link 24) (link 136) (link 144) (avoid 152 (by decide))
  have h27 := missingPair (link 36) (link 132) (link 160) (avoid 164 (by decide))
  have h28 := missingPair (link 40) (link 136) (link 160) (avoid 168 (by decide))
  have h29 := missingPair (link 48) (link 144) (link 160) (avoid 176 (by decide))
  have h30 := missingPair (link 65) (link 129) (link 192) (avoid 193 (by decide))
  have h31 := missingPair (link 66) (link 130) (link 192) (avoid 194 (by decide))
  have h32 := missingPair (link 96) (link 160) (link 192) (avoid 224 (by decide))
  have h33 := missingPair (link 5) (link 257) (link 260) (avoid 261 (by decide))
  have h34 := missingPair (link 6) (link 258) (link 260) (avoid 262 (by decide))
  have h35 := missingPair (link 9) (link 257) (link 264) (avoid 265 (by decide))
  have h36 := missingPair (link 10) (link 258) (link 264) (avoid 266 (by decide))
  have h37 := missingPair (link 12) (link 260) (link 264) (avoid 268 (by decide))
  have h38 := missingPair (link 17) (link 257) (link 272) (avoid 273 (by decide))
  have h39 := missingPair (link 18) (link 258) (link 272) (avoid 274 (by decide))
  have h40 := missingPair (link 20) (link 260) (link 272) (avoid 276 (by decide))
  have h41 := missingPair (link 24) (link 264) (link 272) (avoid 280 (by decide))
  have h42 := missingPair (link 36) (link 260) (link 288) (avoid 292 (by decide))
  have h43 := missingPair (link 40) (link 264) (link 288) (avoid 296 (by decide))
  have h44 := missingPair (link 48) (link 272) (link 288) (avoid 304 (by decide))
  have h45 := missingPair (link 65) (link 257) (link 320) (avoid 321 (by decide))
  have h46 := missingPair (link 66) (link 258) (link 320) (avoid 322 (by decide))
  have h47 := missingPair (link 96) (link 288) (link 320) (avoid 352 (by decide))
  have h48 := missingPair (link 129) (link 257) (link 384) (avoid 385 (by decide))
  have h49 := missingPair (link 130) (link 258) (link 384) (avoid 386 (by decide))
  have h50 := missingPair (link 160) (link 288) (link 384) (avoid 416 (by decide))
  exact FleetHelpers.UncoveredPairTerminal.parent3
    (bit (link 5)) (bit (link 6)) (bit (link 9)) (bit (link 10)) (bit (link 12)) (bit (link 17)) (bit (link 18)) (bit (link 20)) (bit (link 24)) (bit (link 33)) (bit (link 34)) (bit (link 36)) (bit (link 40)) (bit (link 48)) (bit (link 65)) (bit (link 66)) (bit (link 68)) (bit (link 72)) (bit (link 80)) (bit (link 96)) (bit (link 129)) (bit (link 130)) (bit (link 132)) (bit (link 136)) (bit (link 144)) (bit (link 160)) (bit (link 192)) (bit (link 257)) (bit (link 258)) (bit (link 260)) (bit (link 264)) (bit (link 272)) (bit (link 288)) (bit (link 320)) (bit (link 384))
    size (bounded (link 5)) (bounded (link 6)) (bounded (link 9)) (bounded (link 10)) (bounded (link 12)) (bounded (link 17)) (bounded (link 18)) (bounded (link 20)) (bounded (link 24)) (bounded (link 33)) (bounded (link 34)) (bounded (link 36)) (bounded (link 40)) (bounded (link 48)) (bounded (link 65)) (bounded (link 66)) (bounded (link 68)) (bounded (link 72)) (bounded (link 80)) (bounded (link 96)) (bounded (link 129)) (bounded (link 130)) (bounded (link 132)) (bounded (link 136)) (bounded (link 144)) (bounded (link 160)) (bounded (link 192)) (bounded (link 257)) (bounded (link 258)) (bounded (link 260)) (bounded (link 264)) (bounded (link 272)) (bounded (link 288)) (bounded (link 320)) (bounded (link 384))
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 h32 h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50

theorem noMarkedTenLift (index : Nat) (eligible : index < 3)
    (ordinary : List Nat) (parent : nineParents[index]? = some ordinary)
    (link : Nat → Bool) (count : newLinkCount link = 22) (zero : link 3 = false)
    (avoidsTetrahedra : ∀ t ∈ ordinary, closesTetrahedron link t = false) : False := by
  have casesOf : index=0 ∨ index=1 ∨ index=2 := by omega
  rcases casesOf with rfl | rfl | rfl
  · change some [37, 38, 41, 42, 44, 49, 50, 52, 73, 74, 76, 81, 82, 84, 88, 97, 98, 100, 133, 134, 137, 138, 140, 145, 146, 148, 152, 168, 176, 193, 194, 196, 224, 261, 262, 265, 266, 268, 273, 274, 276, 280, 296, 304, 321, 322, 324, 352, 385, 386, 416] = some ordinary at parent
    have same := Option.some.inj parent
    subst ordinary
    exact noExtension1 link count zero avoidsTetrahedra
  · change some [13, 14, 21, 22, 25, 26, 37, 38, 41, 42, 49, 50, 69, 70, 73, 74, 81, 82, 97, 98, 140, 148, 152, 161, 162, 164, 168, 176, 193, 194, 196, 200, 208, 261, 262, 265, 266, 273, 274, 292, 296, 304, 324, 328, 336, 352, 385, 386, 388, 392, 400] = some ordinary at parent
    have same := Option.some.inj parent
    subst ordinary
    exact noExtension2 link count zero avoidsTetrahedra
  · change some [37, 38, 41, 42, 49, 50, 69, 70, 73, 74, 76, 81, 82, 84, 88, 100, 104, 112, 133, 134, 137, 138, 140, 145, 146, 148, 152, 164, 168, 176, 193, 194, 224, 261, 262, 265, 266, 268, 273, 274, 276, 280, 292, 296, 304, 321, 322, 352, 385, 386, 416] = some ordinary at parent
    have same := Option.some.inj parent
    subst ordinary
    exact noExtension3 link count zero avoidsTetrahedra

#print axioms noMarkedTenLift
end FleetHelpers.MarkedTenTransfer
