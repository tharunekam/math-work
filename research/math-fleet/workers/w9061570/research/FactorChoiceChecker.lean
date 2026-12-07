prelude
import FactorListBound

namespace OeisA67599Research

private theorem list_all_true {α : Type} {xs : List α} {f : α → Bool} :
    xs.all f=true ↔ ∀ x, List.Mem x xs → f x=true := by
  induction xs with
  | nil =>
    constructor
    · intro h x hx
      cases hx
    · intro h
      rfl
  | cons x xs ih =>
    change (f x && xs.all f)=true ↔ ∀ y, List.Mem y (x::xs) → f y=true
    rw [Bool.and_eq_true_iff, ih]
    constructor
    · intro ⟨hx, hs⟩ y hy
      cases hy with
      | head => exact hx
      | tail _ hy => exact hs y hy
    · intro h
      exact ⟨h x (.head xs), fun y hy => h y (.tail x hy)⟩

/-- A finite set of exponent choices and a uniform rational gain bound. -/
structure FactorChoiceRow where
  choices : List FactorBlock
  numerator : Nat
  denominator : Nat

def choiceNumerator (rows : List FactorChoiceRow) : Nat :=
  rows.foldr (fun r n => r.numerator*n) 1

def choiceDenominator (rows : List FactorChoiceRow) : Nat :=
  rows.foldr (fun r n => r.denominator*n) 1

def validChoiceBlock (r : FactorChoiceRow) (b : FactorBlock) : Bool :=
  decide (b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
    b.primeWidth*b.exponentWidth*r.denominator ≤ b.prime^b.exponent*r.numerator)

def validChoiceRow (r : FactorChoiceRow) : Bool :=
  decide (0 < r.denominator) && r.choices.all (validChoiceBlock r)

def validChoiceRows (rows : List FactorChoiceRow) : Bool :=
  rows.all validChoiceRow

/-- A selection contains exactly one allowed block from each row, in order. -/
inductive FactorSelection : List FactorBlock → List FactorChoiceRow → Prop
  | nil : FactorSelection [] []
  | cons {b bs r rs} : List.Mem b r.choices → FactorSelection bs rs →
      FactorSelection (b::bs) (r::rs)

/-- Prune only when the entire remaining rational gain bound is insufficient.
Every other branch is tested by ordinary finite Boolean evaluation. -/
def checkFactorChoices : List FactorChoiceRow → Nat → Nat → Bool
  | [], n, c => decide (c ≠ n)
  | r::rs, n, c =>
      if (c+1)*choiceNumerator (r::rs) ≤ n*choiceDenominator (r::rs) then true
      else r.choices.all (fun b => checkFactorChoices rs
        (n*b.prime^b.exponent) ((c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent))

private theorem choice_row_conditions {r : FactorChoiceRow}
    (h : validChoiceRow r=true) :
    0 < r.denominator ∧ ∀ b, List.Mem b r.choices →
      b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
      b.primeWidth*b.exponentWidth*r.denominator ≤ b.prime^b.exponent*r.numerator := by
  have hs := Bool.and_eq_true_iff.mp h
  refine ⟨of_decide_eq_true hs.1, ?_⟩
  intro b hb
  exact of_decide_eq_true ((list_all_true.mp hs.2) b hb)

private theorem choice_denominator_positive (rows : List FactorChoiceRow)
    (h : validChoiceRows rows=true) : 0 < choiceDenominator rows := by
  induction rows with
  | nil => decide
  | cons r rs ih =>
    have hr : validChoiceRow r=true := (list_all_true.mp h) r (.head rs)
    have hs : validChoiceRows rs=true := list_all_true.mpr (fun s hs =>
      (list_all_true.mp h) s (.tail r hs))
    exact Nat.mul_pos (choice_row_conditions hr).1 (ih hs)

/-- The product of row bounds controls every selected suffix exactly. -/
theorem factor_choice_gain_bound {xs : List FactorBlock} {rows : List FactorChoiceRow}
    (selection : FactorSelection xs rows) (hvalid : validChoiceRows rows=true)
    (initialCode : Nat) :
    (factorCode xs initialCode+1)*choiceDenominator rows ≤
      (initialCode+1)*factorProduct xs*choiceNumerator rows := by
  induction selection generalizing initialCode with
  | nil =>
    simp only [factorCode, factorProduct, choiceNumerator, choiceDenominator,
      List.foldl_nil, List.foldr_nil, Nat.mul_one]
    exact Nat.le_refl _
  | @cons b bs r rs hb selection ih =>
    have hr : validChoiceRow r=true := (list_all_true.mp hvalid) r (.head rs)
    have hs : validChoiceRows rs=true := list_all_true.mpr (fun s hs =>
      (list_all_true.mp hvalid) s (.tail r hs))
    rcases (choice_row_conditions hr).2 b hb with ⟨hp, he, hw⟩
    have hblock := factor_block_lt_width hp he
    have hc : (initialCode*b.primeWidth+b.prime)*b.exponentWidth+b.exponent+1 ≤
        (initialCode+1)*(b.primeWidth*b.exponentWidth) := by
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
      omega
    have hhead : ((initialCode*b.primeWidth+b.prime)*b.exponentWidth+b.exponent+1)*r.denominator ≤
        (initialCode+1)*(b.prime^b.exponent*r.numerator) := by
      calc
        _ ≤ ((initialCode+1)*(b.primeWidth*b.exponentWidth))*r.denominator :=
          Nat.mul_le_mul_right r.denominator hc
        _ = (initialCode+1)*(b.primeWidth*b.exponentWidth*r.denominator) := by
          simp only [Nat.mul_assoc]
        _ ≤ (initialCode+1)*(b.prime^b.exponent*r.numerator) := Nat.mul_le_mul_left _ hw
    have tail := ih hs ((initialCode*b.primeWidth+b.prime)*b.exponentWidth+b.exponent)
    have first := Nat.mul_le_mul_right r.denominator tail
    have second := Nat.mul_le_mul_right (factorProduct bs*choiceNumerator rs) hhead
    have bound := Nat.le_trans first (by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using second)
    simpa only [factorCode, factorProduct, choiceNumerator, choiceDenominator,
      List.foldl_cons, List.foldr_cons, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using bound

/-- A successful Boolean certificate excludes every allowed factor selection. -/
theorem checked_factor_choices_exclude (rows : List FactorChoiceRow)
    (hvalid : validChoiceRows rows=true) (n c : Nat)
    (hcheck : checkFactorChoices rows n c=true)
    (xs : List FactorBlock) (selection : FactorSelection xs rows) :
    factorCode xs c ≠ n*factorProduct xs := by
  induction rows generalizing n c xs with
  | nil =>
    cases selection
    have h := of_decide_eq_true hcheck
    simpa only [factorCode, factorProduct, List.foldl_nil, List.foldr_nil, Nat.mul_one] using h
  | cons r rs ih =>
    by_cases hprune : (c+1)*choiceNumerator (r::rs) ≤ n*choiceDenominator (r::rs)
    · intro heq
      have hbound := factor_choice_gain_bound selection hvalid c
      have hscaled := Nat.mul_le_mul_right (factorProduct xs) hprune
      have hupper : (c+1)*factorProduct xs*choiceNumerator (r::rs) ≤
          n*factorProduct xs*choiceDenominator (r::rs) := by
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hscaled
      have hbad := Nat.le_trans hbound hupper
      have hpos := choice_denominator_positive (r::rs) hvalid
      rw [heq, Nat.add_mul, Nat.one_mul] at hbad
      omega
    · cases selection with
      | @cons b bs _ _ hb hsel =>
        have hs : validChoiceRows rs=true := list_all_true.mpr (fun s hs =>
          (list_all_true.mp hvalid) s (.tail r hs))
        simp only [checkFactorChoices, if_neg hprune] at hcheck
        have selectedCheck := (list_all_true.mp hcheck) b hb
        have result := ih hs (n*b.prime^b.exponent)
          ((c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent) selectedCheck bs hsel
        simpa only [factorCode, factorProduct, List.foldl_cons, List.foldr_cons,
          Nat.mul_assoc] using result

/-- Independently checked child branches assemble a parent certificate. -/
theorem check_factor_choices_cons (r : FactorChoiceRow) (rs : List FactorChoiceRow)
    (n c : Nat)
    (h : r.choices.all (fun b => checkFactorChoices rs
      (n*b.prime^b.exponent) ((c*b.primeWidth+b.prime)*b.exponentWidth+b.exponent))=true) :
    checkFactorChoices (r::rs) n c=true := by
  by_cases hprune : (c+1)*choiceNumerator (r::rs) ≤ n*choiceDenominator (r::rs)
  · simp only [checkFactorChoices, if_pos hprune]
  · simpa only [checkFactorChoices, if_neg hprune] using h

end OeisA67599Research
