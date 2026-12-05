import Mathlib

/-! A finite certificate for square-free labelled Q3 graphs.
The 12 edge bits follow lexicographic order of their two integer vertex
endpoints. Vertices use binary coordinates. This is the local enumeration;
the sampling argument in dimensions above three is a separate theorem. -/

namespace MathFleet.W58.Q3Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0
def f0 : ℕ → ℤ
  | 0 => 0
  | 1 => 10
  | 2 => -10
  | 3 => 0
  | 4 => 0
  | 5 => 6
  | 6 => -6
  | 7 => 0
  | _ => 0
def f1 : ℕ → ℤ
  | 0 => 10
  | 1 => -2
  | 2 => -2
  | 3 => -9
  | 4 => 0
  | 5 => 4
  | 6 => 4
  | 7 => 0
  | _ => 0
def f2 : ℕ → ℤ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 10
  | 6 => -10
  | 7 => 0
  | _ => 0
def f3 : ℕ → ℤ
  | 0 => 0
  | 1 => 8
  | 2 => 8
  | 3 => 0
  | 4 => 8
  | 5 => 7
  | 6 => 7
  | 7 => -10
  | _ => 0
def f4 : ℕ → ℤ
  | 0 => 0
  | 1 => 6
  | 2 => -6
  | 3 => 0
  | 4 => 0
  | 5 => 10
  | 6 => -10
  | 7 => 0
  | _ => 0
def f5 : ℕ → ℤ
  | 0 => 8
  | 1 => 2
  | 2 => 2
  | 3 => -10
  | 4 => 0
  | 5 => 4
  | 6 => 4
  | 7 => 0
  | _ => 0
def f6 : ℕ → ℤ
  | 0 => 10
  | 1 => 3
  | 2 => 3
  | 3 => 1
  | 4 => 5
  | 5 => 1
  | 6 => 1
  | 7 => -7
  | _ => 0
def f7 : ℕ → ℤ
  | 0 => 0
  | 1 => 10
  | 2 => -10
  | 3 => 0
  | 4 => 0
  | 5 => 3
  | 6 => -3
  | 7 => 0
  | _ => 0
def f8 : ℕ → ℤ
  | 0 => 0
  | 1 => 10
  | 2 => -10
  | 3 => 0
  | 4 => 0
  | 5 => -6
  | 6 => 6
  | 7 => 0
  | _ => 0
def gram (t a b : ℕ) : ℤ :=
  if t = 0 then
    47 * f2 a * f2 b + 27 * f3 a * f3 b + 62 * f6 a * f6 b + 96 * f7 a * f7 b
  else
    27 * f0 a * f0 b + 30 * f1 a * f1 b + 53 * f4 a * f4 b + 39 * f5 a * f5 b + 15 * f8 a * f8 b

/-- The shifted Gram entries fit within individual 15-bit slots. -/
def packedGram (t a b : ℕ) : ℕ :=
  ((23187022353169747955069396330670484326473495420979687172497357645351845686539516335669677679465432506524385279260021559417578917247043740048033655698600285198526525754421057916095492988977656062066527724438671183841521143972968693604446996895800836745431904230600603516163478625096959533590022474853952328029419086787207976867779190721278690310290315522962782855918769083839190241710055047228657224945622059392328882940182390328837590330905486311673480922380134535932636205666137043536984496276826431722046134276550949316865696885848941518779606362319384409588670477701637879672 : ℕ) >>> (15 * (64*t + 8*a + b))) &&& 32767

theorem table_correct : ∀ (t : Fin 2) (a b : Fin 8),
    (packedGram t.val a.val b.val : ℤ) = 8000 + gram t.val a.val b.val := by
  decide +kernel

theorem diagonal_cap : ∀ (t : Fin 2) (s : Fin 8), gram t.val s.val s.val ≤ 11886 := by
  decide +kernel

def reverseFlag (s : ℕ) : ℕ := (s &&& 4) + 2*(s &&& 1) + ((s >>> 1) &&& 1)

theorem reversal_invariance : ∀ (t : Fin 2) (a b : Fin 8),
    gram t.val (reverseFlag a.val) (reverseFlag b.val) = gram t.val a.val b.val := by
  decide +kernel

def edgeBit (g i : ℕ) : ℕ := (g >>> i) &&& 1

def flag (g parallel low high : ℕ) : ℕ :=
  4 * edgeBit g parallel + 2 * edgeBit g low + edgeBit g high

/-- Sum of the twelve oriented-root scores, scaled by 10000 and shifted
by 8000 per ambient edge to allow exact unsigned lookup. Reversing a root
leaves its Gram contribution unchanged by the preceding theorem. -/
def numerator (g : ℕ) : ℕ :=
  10000 * (edgeBit g 0 + edgeBit g 1 + edgeBit g 2 + edgeBit g 3 + edgeBit g 4 + edgeBit g 5 + edgeBit g 6 + edgeBit g 7 + edgeBit g 8 + edgeBit g 9 + edgeBit g 10 + edgeBit g 11)
  + packedGram (edgeBit g 0) (flag g 5 1 3) (flag g 8 2 4)
  + packedGram (edgeBit g 1) (flag g 3 0 5) (flag g 9 2 6)
  + packedGram (edgeBit g 2) (flag g 4 0 8) (flag g 6 1 9)
  + packedGram (edgeBit g 3) (flag g 1 0 5) (flag g 10 4 7)
  + packedGram (edgeBit g 4) (flag g 2 0 8) (flag g 7 3 10)
  + packedGram (edgeBit g 5) (flag g 0 1 3) (flag g 11 6 7)
  + packedGram (edgeBit g 6) (flag g 7 5 11) (flag g 2 1 9)
  + packedGram (edgeBit g 7) (flag g 6 5 11) (flag g 4 3 10)
  + packedGram (edgeBit g 8) (flag g 11 9 10) (flag g 0 2 4)
  + packedGram (edgeBit g 9) (flag g 10 8 11) (flag g 1 2 6)
  + packedGram (edgeBit g 10) (flag g 9 8 11) (flag g 3 4 7)
  + packedGram (edgeBit g 11) (flag g 8 9 10) (flag g 5 6 7)

def noFullFace (g : ℕ) : Bool :=
  ((g &&& 43) != 43) && ((g &&& 277) != 277) && ((g &&& 582) != 582) && ((g &&& 1176) != 1176) && ((g &&& 2272) != 2272) && ((g &&& 3840) != 3840)

def check (g : ℕ) : Bool := !noFullFace g || decide (numerator g ≤ 170400)

private theorem chunk0 : ∀ i : Fin 128, check (0 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk1 : ∀ i : Fin 128, check (1 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk2 : ∀ i : Fin 128, check (2 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk3 : ∀ i : Fin 128, check (3 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk4 : ∀ i : Fin 128, check (4 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk5 : ∀ i : Fin 128, check (5 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk6 : ∀ i : Fin 128, check (6 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk7 : ∀ i : Fin 128, check (7 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk8 : ∀ i : Fin 128, check (8 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk9 : ∀ i : Fin 128, check (9 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk10 : ∀ i : Fin 128, check (10 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk11 : ∀ i : Fin 128, check (11 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk12 : ∀ i : Fin 128, check (12 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk13 : ∀ i : Fin 128, check (13 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk14 : ∀ i : Fin 128, check (14 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk15 : ∀ i : Fin 128, check (15 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk16 : ∀ i : Fin 128, check (16 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk17 : ∀ i : Fin 128, check (17 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk18 : ∀ i : Fin 128, check (18 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk19 : ∀ i : Fin 128, check (19 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk20 : ∀ i : Fin 128, check (20 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk21 : ∀ i : Fin 128, check (21 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk22 : ∀ i : Fin 128, check (22 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk23 : ∀ i : Fin 128, check (23 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk24 : ∀ i : Fin 128, check (24 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk25 : ∀ i : Fin 128, check (25 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk26 : ∀ i : Fin 128, check (26 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk27 : ∀ i : Fin 128, check (27 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk28 : ∀ i : Fin 128, check (28 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk29 : ∀ i : Fin 128, check (29 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk30 : ∀ i : Fin 128, check (30 * 128 + i.val) = true := by
  decide +kernel

private theorem chunk31 : ∀ i : Fin 128, check (31 * 128 + i.val) = true := by
  decide +kernel

theorem everyMask (g : Fin 4096) : check g.val = true := by
  have cover : ∀ (q : Fin 32) (i : Fin 128), check (q.val * 128 + i.val) = true := by
    intro q
    fin_cases q
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
    · exact chunk6
    · exact chunk7
    · exact chunk8
    · exact chunk9
    · exact chunk10
    · exact chunk11
    · exact chunk12
    · exact chunk13
    · exact chunk14
    · exact chunk15
    · exact chunk16
    · exact chunk17
    · exact chunk18
    · exact chunk19
    · exact chunk20
    · exact chunk21
    · exact chunk22
    · exact chunk23
    · exact chunk24
    · exact chunk25
    · exact chunk26
    · exact chunk27
    · exact chunk28
    · exact chunk29
    · exact chunk30
    · exact chunk31
  let q : Fin 32 := ⟨g.val / 128, by have := g.isLt; omega⟩
  let i : Fin 128 := ⟨g.val % 128, Nat.mod_lt _ (by decide)⟩
  have he : q.val * 128 + i.val = g.val := by
    dsimp [q, i]
    omega
  simpa only [he] using cover q i

theorem localNumerator_bound (g : Fin 4096) (hs : noFullFace g.val = true) :
    numerator g.val ≤ 170400 := by
  simpa [check, hs] using everyMask g

end MathFleet.W58.Q3Certificate

#print axioms MathFleet.W58.Q3Certificate.localNumerator_bound
#print axioms MathFleet.W58.Q3Certificate.table_correct
#print axioms MathFleet.W58.Q3Certificate.diagonal_cap
#print axioms MathFleet.W58.Q3Certificate.reversal_invariance
