import HornerLink
import HornerGate

namespace Fleet687.Rosser.HornerBound

variable {ι : Type*}

def index (D : ℕ) (p : Bool) (s : ℕ) : ℕ := 2*min D s + parityBit p

private theorem index_spec (D : ℕ) (p : Bool) (s : ℕ) :
    index D p s < 2*(D+1) ∧ index D p s / 2 = min D s ∧ index D p s % 2 = parityBit p := by
  cases p <;> simp only [index,parityBit,if_true,if_false] <;> omega

private theorem band_entry (D Q j : ℕ) (T : Array Nat) (i : ℕ) (hi : i<2*(D+1)) :
    (Horner.band D Q j T)[i]! = Horner.cell D Q j T i := by
  have inside : i<(Horner.band D Q j T).size := by simpa [Horner.band] using hi
  rw [getElem!_pos _ _ inside]
  simp [Horner.band]

/-- The masses and state-dependent cuts used in the actual integer computation. -/
def numericBand (D j : ℕ) (ps : List ι) : ChargedBand ι :=
  ⟨ps,j+1,(139:ℝ)/(125*j:ℕ),fun p s => Horner.firstRank D (j+1) (parityBit p) s⟩

def TableBound (D Q : ℕ) (T : Array Nat) (bs : List (ChargedBand ι)) : Prop :=
  ∀ p s, ChargedBand.model bs p s ≤ (T[index D p s]! : ℝ)/Q

/-- A complete mathematical band step preserves the actual integer table
invariant, for every starting parity and every natural cost. -/
theorem table_step {D Q : ℕ} (qp : 0<Q) (j : ℕ) (gap : 139<125*j) (ps : List ι)
    (later : List (ChargedBand ι)) (T : Array Nat) (prior : TableBound D Q T later) :
    TableBound D Q (Horner.band D Q j T) (numericBand D j ps :: later) := by
  intro p s
  let c := j+1
  let r := Horner.firstRank D c (parityBit p) s
  let f (k : ℕ) := ChargedBand.model later (afterSelections p k) (s+k*c)
  let g (k : ℕ) := T[2*min D (s+k*c)+(parityBit p+k)%2]!
  have live (k : ℕ) : f k ≤ (g k:ℝ)/Q := by
    simpa only [f,g,index,after_bit] using prior (afterSelections p k) (s+k*c)
  obtain ⟨fits, div, mod⟩ := index_spec D p s
  have capped (k : ℕ) : min D (min D s+k*c)=min D (s+k*c) := by omega
  have actual : (Horner.band D Q j T)[index D p s]! =
      ceilRatio (integerTail 139 (125*j) Q g 0 r*(125*j)) (125*j-139) := by
    rw [band_entry D Q j T _ fits,original_cell]
    simp only [div,mod,← show c=j+1 from rfl,rank_at_capped_cost,capped,g,r]
  rw [actual]
  exact full_integer_update 139 (125*j) Q r gap qp f g live

/-- The invariant composes over all rows of the authentic increasing-order
table construction; mathematical prime bands are prepended in decreasing order. -/
theorem table_chain {D Q : ℕ} (qp : 0<Q) (ps : ℕ → List ι)
    (js : List ℕ) (large : ∀ j ∈ js, 139<125*j)
    (later : List (ChargedBand ι)) (T : Array Nat) (prior : TableBound D Q T later) :
    TableBound D Q (js.foldl (fun t j => Horner.band D Q j t) T)
      (js.foldl (fun bs j => numericBand D j (ps j) :: bs) later) := by
  induction js generalizing later T with
  | nil => exact prior
  | cons j js ih =>
    exact ih (fun k hk => large k (List.mem_cons_of_mem _ hk)) _ _
      (table_step qp j (large j (List.mem_cons_self ..)) (ps j) later T prior)

end Fleet687.Rosser.HornerBound

#print axioms Fleet687.Rosser.HornerBound.table_step
#print axioms Fleet687.Rosser.HornerBound.table_chain
