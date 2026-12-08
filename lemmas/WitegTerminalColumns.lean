prelude
import WitegTerminalDyadicBound
import WitegTerminalProduct
import WitegRecordedBlock
import Init.Data.List.Nat.Range
namespace WitegTerminalColumns
open WitegForest WitegTerminalDyadicBound

private theorem nonneg (f : Fraction) : 0 ≤ Fraction.value f := by
  exact WitegRecordedBlock.nonnegative ..

def prodBy {α : Type} (f : α → Rat) : List α → Rat
  | [] => 1
  | x::xs => f x * prodBy f xs

private theorem mapped {α β : Type} (f : β → Rat) (g : α → β) (xs : List α) :
    prodBy f (xs.map g) = prodBy (fun x => f (g x)) xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons,prodBy,ih]

private theorem appendProd {α : Type} (f : α → Rat) (xs ys : List α) :
    prodBy f (xs++ys) = prodBy f xs * prodBy f ys := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons x xs ih => simp only [List.cons_append,prodBy,ih,Rat.mul_assoc]

private theorem flatProd {α β : Type} (f : β → Rat) (g : α → List β) (xs : List α) :
    prodBy f (xs.flatMap g) = prodBy (fun x => prodBy f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,prodBy,appendProd,ih]

private theorem splitProd {α : Type} (f g : α → Rat) (xs : List α) :
    prodBy (fun x => f x * g x) xs = prodBy f xs * prodBy g xs := by
  induction xs with
  | nil => exact (Rat.one_mul _).symm
  | cons x xs ih =>
    simp only [prodBy,ih,Rat.mul_assoc]
    rw [←Rat.mul_assoc (g x), Rat.mul_comm (g x) (prodBy f xs), Rat.mul_assoc]

private theorem ones {α : Type} (xs : List α) : prodBy (fun _ => 1) xs = 1 := by
  induction xs with | nil => rfl | cons x xs ih => simp [prodBy,ih]

theorem transpose {α β : Type} (f : α → β → Rat) (xs : List α) (ys : List β) :
    prodBy (fun x => prodBy (f x) ys) xs = prodBy (fun y => prodBy (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (ones ys).symm
  | cons x xs ih => simp only [prodBy,ih,splitProd]

def selected (keep : Nat → Bool) (x : Nat) : Rat :=
  if keep x then Fraction.value (cost x) else 1

private theorem exact_eq (keep : Nat → Bool) (n x : Nat) :
    tailProduct keep n x = prodBy (fun j => selected keep (2^j*x)) (List.range n) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, prodBy, mapped,tailProduct,ih]
    have shift (j : Nat) : 2^(j+1)*x = 2^j*(2*x) := by rw [Nat.pow_succ, Nat.mul_assoc]
    simp only [Nat.pow_zero,Nat.one_mul,shift,selected]
    split <;> simp only [Rat.one_mul]

/-- Stop testing Fermat residues along a column once its geometric tail is small. -/
def shortColumn (keep : Nat → Bool) (cut : Nat) : Nat → Nat → Rat
  | 0, _ => 1
  | n+1, x =>
    if cut ≤ x then Fraction.value (bound x)
    else selected keep x * shortColumn keep cut n (2*x)

theorem column_le (keep : Nat → Bool) (cut : Nat) (hc : 4 < cut) (n x : Nat) :
    tailProduct keep n x ≤ shortColumn keep cut n x := by
  induction n generalizing x with
  | zero => exact Rat.le_refl
  | succ n ih =>
    unfold shortColumn
    split
    · exact tailProduct_le _ _ _ (by omega)
    · unfold tailProduct selected
      split
      · exact Rat.mul_le_mul_of_nonneg_left (ih (2*x)) (nonneg _)
      · simp only [Rat.one_mul]; exact ih (2*x)

private theorem ratProd_map (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = prodBy (fun p => Fraction.value (ceiling p)) xs := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.map_cons,Fraction.ratProduct,prodBy,ih]

private theorem filterProd {α : Type} (f : α → Rat) (k : α → Bool) (xs : List α) :
    prodBy f (xs.filter k) = prodBy (fun x => if k x then f x else 1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filter_cons]; split <;> simp_all [prodBy,Rat.one_mul]

private theorem maybes {α β : Type} (f : β → Rat) (g : α → Option β) (xs : List α) :
    prodBy f (xs.filterMap g) = prodBy (fun x => (g x).elim 1 f) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons,prodBy]; cases g x <;> simp [prodBy,ih,Rat.one_mul]

private theorem positives {α : Type} (f : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ prodBy f xs := by
  induction xs with
  | nil => exact (by decide : (0:Rat) ≤ 1)
  | cons x xs ih => exact Rat.mul_nonneg (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem monotone {α : Type} (f g : α → Rat) (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) (pos : ∀ x ∈ xs, 0 ≤ f x) : prodBy f xs ≤ prodBy g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => pos y (List.mem_cons_of_mem _ hy))
    apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (h x (by simp))
      (positives f xs (fun y hy => pos y (List.mem_cons_of_mem _ hy))))
    exact Rat.mul_le_mul_of_nonneg_left rest (Rat.le_trans (pos x (by simp)) (h x (by simp)))

def keep (P : Nat → Bool) (L x : Nat) : Bool := P (x-1) && decide (L ≤ x-1)

def pool (P : Nat → Bool) (k : Nat) (ws : List Nat) :=
  (List.range k).flatMap fun j => ws.filterMap fun wi =>
    let p := 2^(j+1)*wi-1
    if P p then some p else none

theorem pool_bound (P : Nat → Bool) (k L cut : Nat) (hc : 4 < cut) (ws : List Nat)
    (hw : ∀ v ∈ ws, 0 < v) :
    Fraction.ratProduct (((pool P k ws).filter (fun p => decide (L ≤ p))).map ceiling) ≤
      prodBy (fun wi => shortColumn (keep P L) cut k (2*wi)) ws := by
  rw [ratProd_map,filterProd,pool,flatProd]
  simp only [maybes]
  have rewriteRow (j : Nat) : prodBy (fun wi =>
      (if P (2^(j+1)*wi-1) then some (2^(j+1)*wi-1) else none).elim 1
        (fun p => if decide (L ≤ p) then Fraction.value (ceiling p) else 1)) ws =
      prodBy (fun wi => selected (keep P L) (2^j*(2*wi))) ws := by
    induction ws with
    | nil => rfl
    | cons wi rest ih =>
      simp only [prodBy,ih (fun v hv => hw v (List.mem_cons_of_mem _ hv))]
      have hwi := hw wi (by simp)
      have hp : 0 < 2^(j+1)*wi := Nat.mul_pos (Nat.pow_pos (by decide)) hwi
      rw [← Nat.mul_assoc,← Nat.pow_succ]
      have unit : ceiling (2^(j+1)*wi-1) = cost (2^(j+1)*wi) := by
        unfold ceiling cost
        congr 1 <;> omega
      simp only [selected,keep]
      split <;> simp_all
  simp only [rewriteRow]
  rw [transpose]
  simp only [← exact_eq]
  apply monotone _ _ _ (fun wi _ => column_le _ cut hc _ _)
  intro wi _
  rw [exact_eq]
  apply positives
  intro j _
  unfold selected
  split
  · exact nonneg _
  · decide

/-- A computable upper bound for the original terminalCap without evaluating large terminals. -/
def price (w e L cut : Nat) (mode : Mode) : Rat :=
  let z := 2^e
  let k := max 100 (z.log2+13)
  let i := max 5 ((z.log2+13)/w.log2)
  Fraction.value (makeConfig w e mode).tailCap *
    prodBy (fun wi => shortColumn (keep (WitegDonorFilter.permitted w) L) cut k (2*wi))
      ((List.range (i+1)).map (w^·))

theorem price_bound (w e L cut : Nat) (mode : Mode) (hw : 0 < w) (hL : 2 ≤ L) (hc : 4 < cut)
    (hp : 0 < (makeConfig w e mode).tailCap.den) :
    Fraction.value (terminalCap (makeConfig w e mode) L) ≤ price w e L cut mode := by
  rw [(terminalCap_value _ hL hp).2]
  unfold price
  apply Rat.mul_le_mul_of_nonneg_left _ (nonneg _)
  apply pool_bound _ _ _ _ hc
  intro wi hwi
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hwi
  exact Nat.pow_pos hw

#print axioms price_bound
#print axioms pool_bound
end WitegTerminalColumns
