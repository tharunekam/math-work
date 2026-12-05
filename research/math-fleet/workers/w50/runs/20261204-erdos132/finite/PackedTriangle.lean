import IndexedOctalEncoding

namespace Erdos132.PackedTriangle

open Erdos132.ThirteenCuts (Vertex colour)
open Erdos132.ExtensionCensus (octalDigit Plane)

/-- A pair in increasing site order. -/
abbrev Edge := {p : Vertex × Vertex // p.1 < p.2}

/-- The row-major list uses the same increasing endpoint order as ThirteenCuts.colour. -/
def upperPairs : List (Vertex × Vertex) :=
  (List.finRange 13).flatMap fun i =>
    ((List.finRange 13).filter (fun j => decide (i < j))).map (fun j => (i,j))

private def pairAt (slot : ℕ) : Vertex × Vertex := (upperPairs[slot]?).getD (0,0)

private def position (i j : Vertex) : ℕ :=
  i.val * (25 - i.val) / 2 + (j.val - i.val - 1)

set_option maxRecDepth 25000
set_option maxHeartbeats 9000000

private theorem row {i j : Vertex} (lt : i < j) :
    position i j < 78 ∧ pairAt (position i j) = (i,j) := by
  have all : ∀ i j : Vertex, i < j →
      position i j < 78 ∧ pairAt (position i j) = (i,j) := by decide
  exact all i j lt

private theorem forward : ∀ t : Fin 78,
    (pairAt t.val).1 < (pairAt t.val).2 ∧
      position (pairAt t.val).1 (pairAt t.val).2 = t.val := by decide

def edgeAt (t : Fin 78) : Edge := ⟨pairAt t.val,(forward t).1⟩
def slotOf (e : Edge) : Fin 78 := ⟨position e.val.1 e.val.2,(row e.property).1⟩

theorem edgeAt_slotOf (e : Edge) : edgeAt (slotOf e) = e := by
  obtain ⟨⟨i,j⟩,h⟩ := e
  exact Subtype.ext (row h).2

theorem slotOf_edgeAt (t : Fin 78) : slotOf (edgeAt t) = t :=
  Fin.ext (forward t).2

/-- Pack a finite family of digits, with the first digit least significant. -/
def packDigits : (n : ℕ) → (Fin n → Fin 8) → ℕ
  | 0, _ => 0
  | n+1, digits => (digits 0).val + 8 * packDigits n (fun i => digits i.succ)

private theorem octal_succ (w j : ℕ) : octalDigit w (j+1) = octalDigit (w/8) j := by
  have shift : 3*(j+1) = 3+3*j := by omega
  unfold octalDigit
  rw [shift,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow w 3]

theorem packDigits_bound : ∀ (n : ℕ) (digits : Fin n → Fin 8), packDigits n digits < 8^n := by
  intro n
  induction n with
  | zero => intro digits; simp [packDigits]
  | succ n ih =>
    intro digits
    have tail := ih (fun i => digits i.succ)
    have head := (digits 0).isLt
    rw [packDigits,pow_succ]
    omega

/-- Recovery works at every position, including leading zero octal digits. -/
theorem digit_packDigits : ∀ (n : ℕ) (digits : Fin n → Fin 8) (i : Fin n),
    octalDigit (packDigits n digits) i.val = (digits i).val := by
  intro n
  induction n with
  | zero => intro digits i; exact Fin.elim0 i
  | succ n ih =>
    intro digits i
    let tail := packDigits n (fun j => digits j.succ)
    have head := (digits 0).isLt
    have low : ((digits 0).val + 8*tail)%8 = (digits 0).val := by omega
    have high : ((digits 0).val + 8*tail)/8 = tail := by omega
    refine Fin.cases ?_ (fun j => ?_) i
    · change (((digits 0).val + 8*tail) >>> 0)%8 = (digits 0).val
      simpa only [Nat.shiftRight_zero] using low
    · change octalDigit ((digits 0).val + 8*tail) (j.val+1) = (digits j.succ).val
      rw [octal_succ,high]
      exact ih (fun j => digits j.succ) j

private def asDigits {k : ℕ} (bound : k ≤ 8) (label : Edge → Fin k) (t : Fin 78) : Fin 8 :=
  ⟨(label (edgeAt t)).val,(label (edgeAt t)).isLt.trans_le bound⟩

/-- The exact 234-bit word of any assignment of at most eight indexed labels. -/
def packLabels {k : ℕ} (bound : k ≤ 8) (label : Edge → Fin k) : ℕ :=
  packDigits 78 (asDigits bound label)

theorem packLabels_bound {k : ℕ} (bound : k ≤ 8) (label : Edge → Fin k) :
    packLabels bound label < 8^78 := packDigits_bound _ _

theorem colour_packLabels {k : ℕ} (bound : k ≤ 8) (label : Edge → Fin k) (e : Edge) :
    colour (packLabels bound label) e.val.1 e.val.2 = (label e).val := by
  change octalDigit (packDigits 78 (asDigits bound label)) (slotOf e).val = (label e).val
  rw [digit_packDigits]
  change (label (edgeAt (slotOf e))).val = (label e).val
  rw [edgeAt_slotOf]

/-- Assigned lengths on the edges themselves give the physical measurement
hypothesis for the reconstructed word, with no input packed-word assumption. -/
theorem measurements_of_assignment {k : ℕ} (bound : k ≤ 8) (label : Edge → Fin k)
    (f : Vertex ↪ Plane) (length : Fin k ↪ ℝ)
    (metric : ∀ e : Edge, dist (f e.val.1) (f e.val.2) = length (label e)) :
    ∀ i j : Vertex, i < j → ∃ c : Fin k,
      colour (packLabels bound label) i j = c.val ∧ dist (f i) (f j) = length c := by
  intro i j lt
  let e : Edge := ⟨(i,j),lt⟩
  exact ⟨label e,colour_packLabels bound label e,metric e⟩

end Erdos132.PackedTriangle
#print axioms Erdos132.PackedTriangle.edgeAt_slotOf
#print axioms Erdos132.PackedTriangle.slotOf_edgeAt
#print axioms Erdos132.PackedTriangle.packDigits_bound
#print axioms Erdos132.PackedTriangle.digit_packDigits
#print axioms Erdos132.PackedTriangle.packLabels_bound
#print axioms Erdos132.PackedTriangle.colour_packLabels
#print axioms Erdos132.PackedTriangle.measurements_of_assignment
