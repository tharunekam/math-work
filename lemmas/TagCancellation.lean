import Init.Data.Rat.Lemmas

/-! A finite list formulation of the refined donor bound. It records the paid
prime at every nonterminal explicitly, so the supply ledger is a permutation
of used and unused ordinary primes. -/
namespace WitegTagCancellation

local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Trans (α := Rat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Rat.le_trans⟩

def product (f : Nat → Rat) : List Nat → Rat
  | [] => 1
  | p :: ps => f p * product f ps

private theorem product_nonneg (f : Nat → Rat) (hf : ∀ p, 0 ≤ f p) (ps : List Nat) :
    0 ≤ product f ps := by
  induction ps with
  | nil => exact (by decide : (0 : Rat) ≤ 1)
  | cons p ps ih => exact Rat.mul_nonneg (hf p) ih

private theorem product_one_le (f : Nat → Rat) (hf : ∀ p, 1 ≤ f p) (ps : List Nat) :
    1 ≤ product f ps := by
  induction ps with
  | nil => exact (by decide : (1 : Rat) ≤ 1)
  | cons p ps ih =>
    have hf0 := Rat.le_trans (show (0 : Rat) ≤ 1 by decide) (hf p)
    calc
      1 ≤ f p := hf p
      _ = f p * 1 := (Rat.mul_one _).symm
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_left ih hf0

private theorem product_append (f : Nat → Rat) (xs ys : List Nat) :
    product f (xs ++ ys) = product f xs * product f ys := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih => simp [product, ih, Rat.mul_assoc]

private theorem product_perm (f : Nat → Rat) {xs ys : List Nat} (h : xs.Perm ys) :
    product f xs = product f ys := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [product, ih]
  | swap x y xs => simp only [product]; ac_rfl
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem product_mul (f g : Nat → Rat) (xs : List Nat) :
    product (fun x => f x * g x) xs = product f xs * product g xs := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    simp only [product, ih]
    ac_rfl

private theorem product_le (f g : Nat → Rat) (xs : List Nat)
    (nonneg : ∀ p, 0 ≤ f p) (nonneg' : ∀ p, 0 ≤ g p) (hle : ∀ p ∈ xs, f p ≤ g p) :
    product f xs ≤ product g xs := by
  induction xs with
  | nil => exact (by decide : (1 : Rat) ≤ 1)
  | cons x xs ih =>
    have htail := ih (fun p hp => hle p (List.mem_cons_of_mem _ hp))
    change f x * product f xs ≤ g x * product g xs
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (hle x (by simp)) (product_nonneg _ nonneg _))
      (Rat.mul_le_mul_of_nonneg_left htail (nonneg' x))

private theorem product_option (f : Nat → Rat) (assign : Nat → Option Nat) (xs : List Nat) :
    product (fun x => (assign x).elim 1 f) xs = product f (xs.filterMap assign) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [product, ih, List.filterMap_cons]
    cases h : assign x <;> simp [product, Option.elim]

/-- If each nonterminal donor is paid by a distinct available ordinary prime,
its local bound cancels against that prime's weight. A terminal contributes
its individual cap through the function `terminal`. The weight on a tag may
use any donor floor for which the local inequality was proved. -/
theorem refined_residual (pending tags unused : List Nat)
    (assign : Nat → Option Nat) (cost abundance terminal : Nat → Rat)
    (cone : ∀ p, 1 ≤ cost p) (apos : ∀ p, 0 ≤ abundance p)
    (tpos : ∀ p, 0 ≤ terminal p)
    (allocation : ((pending.filterMap assign) ++ unused).Perm (tags ++ pending))
    (localBound : ∀ p ∈ pending,
      abundance p * cost p ≤ (assign p).elim 1 cost * terminal p) :
    product abundance pending ≤ product cost tags * product terminal pending := by
  have cpos p := Rat.le_trans (show (0 : Rat) ≤ 1 by decide) (cone p)
  have optpos p : 0 ≤ (assign p).elim 1 cost := by
    cases h : assign p with
    | none => exact (by decide : (0 : Rat) ≤ 1)
    | some q => exact cpos q
  have combined := product_le (fun p => abundance p * cost p)
    (fun p => (assign p).elim 1 cost * terminal p) pending
    (fun p => Rat.mul_nonneg (apos p) (cpos p))
    (fun p => Rat.mul_nonneg (optpos p) (tpos p)) localBound
  rw [product_mul, product_mul, product_option] at combined
  have raw := product_perm cost allocation
  rw [product_append, product_append] at raw
  have budget : product cost (pending.filterMap assign) ≤ product cost tags * product cost pending := by
    rw [← raw]
    simpa only [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (product_one_le cost cone unused)
      (product_nonneg _ cpos (pending.filterMap assign))
  have ctot := product_one_le cost cone pending
  apply Rat.le_of_mul_le_mul_right (c := product cost pending)
  · calc
      _ ≤ _ := combined
      _ ≤ _ := Rat.mul_le_mul_of_nonneg_right budget (product_nonneg _ tpos pending)
      _ = _ := by ac_rfl
  · apply Rat.lt_of_le_of_ne (Rat.le_trans (by decide : (0 : Rat) ≤ 1) ctot)
    intro hz
    rw [← hz] at ctot
    exact (by decide : ¬ (1 : Rat) ≤ 0) ctot

#print axioms refined_residual
end WitegTagCancellation
