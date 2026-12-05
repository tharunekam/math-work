import Q3Certificate
import Q3SamplingBridge

open scoped Classical BigOperators

namespace MathFleet.W58.Q3Mask

set_option maxRecDepth 100000
set_option maxHeartbeats 0

open MathFleet.W58.Q3Certificate MathFleet.W58.Q3Sampling

def localBits (w : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter (fun k => w.val.testBit k.val)

def stepWord (w : Fin 8) (i : Fin 3) : Fin 8 :=
  ⟨(w.val ^^^ (1 <<< i.val)) % 8, Nat.mod_lt _ (by decide)⟩

theorem nextBits : ∀ (w : Fin 8) (i k : Fin 3),
    decide (k ∈ localBits (stepWord w i)) =
      ((decide (k ∈ localBits w)) != decide (k = i)) := by
  decide +kernel

def low : Fin 12 → Fin 8 := ![0, 0, 0, 1, 1, 2, 2, 3, 4, 4, 5, 6]
def axis : Fin 12 → Fin 3 := ![0, 1, 2, 1, 2, 0, 2, 2, 0, 1, 1, 0]
def edgeId : Fin 8 → Fin 3 → Fin 12 := ![![0, 1, 2], ![0, 3, 4], ![5, 1, 6], ![5, 3, 7], ![8, 9, 2], ![8, 10, 4], ![11, 9, 6], ![11, 10, 7]]
def slotAxes (e : Fin 12) : Equiv.Perm (Fin 3) :=
  if axis e = 0 then Equiv.refl (Fin 3)
  else if axis e = 1 then Equiv.swap 0 1
  else (Equiv.swap 0 2).trans (Equiv.swap 0 1)

def maskBit (g : ℕ) (w : Fin 8) (i : Fin 3) : ℕ :=
  edgeBit g (edgeId w i).val

def maskState (g : ℕ) (w : Fin 8) (i j : Fin 3) : ℕ :=
  4 * maskBit g (stepWord w j) i + 2 * maskBit g w j + maskBit g (stepWord w i) j

def localValue (g : ℕ) (e : Fin 12) : ℤ :=
  let p := slotAxes e
  let w := low e
  10000 * (maskBit g w (p 0) : ℤ) +
    gram (maskBit g w (p 0)) (maskState g w (p 0) (p 1)) (maskState g w (p 0) (p 2))

def combined (g : ℕ) : ℤ := ∑ e : Fin 12, localValue g e

private theorem chunk0 : ∀ i : Fin 128, let g := 0 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk1 : ∀ i : Fin 128, let g := 1 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk2 : ∀ i : Fin 128, let g := 2 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk3 : ∀ i : Fin 128, let g := 3 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk4 : ∀ i : Fin 128, let g := 4 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk5 : ∀ i : Fin 128, let g := 5 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk6 : ∀ i : Fin 128, let g := 6 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk7 : ∀ i : Fin 128, let g := 7 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk8 : ∀ i : Fin 128, let g := 8 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk9 : ∀ i : Fin 128, let g := 9 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk10 : ∀ i : Fin 128, let g := 10 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk11 : ∀ i : Fin 128, let g := 11 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk12 : ∀ i : Fin 128, let g := 12 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk13 : ∀ i : Fin 128, let g := 13 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk14 : ∀ i : Fin 128, let g := 14 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk15 : ∀ i : Fin 128, let g := 15 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk16 : ∀ i : Fin 128, let g := 16 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk17 : ∀ i : Fin 128, let g := 17 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk18 : ∀ i : Fin 128, let g := 18 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk19 : ∀ i : Fin 128, let g := 19 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk20 : ∀ i : Fin 128, let g := 20 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk21 : ∀ i : Fin 128, let g := 21 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk22 : ∀ i : Fin 128, let g := 22 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk23 : ∀ i : Fin 128, let g := 23 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk24 : ∀ i : Fin 128, let g := 24 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk25 : ∀ i : Fin 128, let g := 25 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk26 : ∀ i : Fin 128, let g := 26 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk27 : ∀ i : Fin 128, let g := 27 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk28 : ∀ i : Fin 128, let g := 28 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk29 : ∀ i : Fin 128, let g := 29 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk30 : ∀ i : Fin 128, let g := 30 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

private theorem chunk31 : ∀ i : Fin 128, let g := 31 * 128 + i.val;
    ((numerator g : ℤ) = 96000 + combined g) := by
  decide +kernel

theorem layout (g : Fin 4096) : (numerator g.val : ℤ) = 96000 + combined g.val := by
  have cover : ∀ (q : Fin 32) (i : Fin 128), let m := q.val * 128 + i.val;
      ((numerator m : ℤ) = 96000 + combined m) := by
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
  have he : q.val * 128 + i.val = g.val := by dsimp [q, i]; omega
  simpa only [he] using cover q i

theorem localScore_le (g : Fin 4096) (hf : noFullFace g.val = true) : combined g.val ≤ 74400 := by
  have h := localNumerator_bound g hf
  have he := layout g
  omega

end MathFleet.W58.Q3Mask

#print axioms MathFleet.W58.Q3Mask.localScore_le
