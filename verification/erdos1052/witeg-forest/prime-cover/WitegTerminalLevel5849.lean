prelude
import WitegTerminalEuler
import WitegHeaderAgreement
import WitegUpper5849
import WitegRepeatedUpper
import LevelPrice

namespace WitegTerminalLevel5849
open WitegForest WitegPruneArithmetic WitegRecordedBlock WitegUpper5849 WitegGenuineDispatch
open WitegTagCancellation WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩

abbrev row := WitegPruneRow5849.cfg
abbrev cfg := makeConfig 5849 53 .ordinary

def possible (L : Nat) := row.terminals.filter (fun p => decide (L≤p))

def omitted (stripped : Nat→Nat) (ps : List Nat) (L : Nat) :=
  (ps.filter (fun p => decide (stripped p=1))).filter (fun p => !(possible L).contains p)

def D : Rat := BudgetGeometric.budget (ConfigBudget.kLimit (2^53)) (ConfigBudget.iLimit 5849 (2^53))
  (1/(5849:Rat)) (1/((2^53:Nat):Rat))

/-- The sole terminal pricing input for a realizable 5849 state. -/
def HiddenMass (c : Config) (z m d : Nat) (stripped : Nat→Nat) : Prop :=
  ∀ s ps, Live c z m d stripped s ps → ∀ l∈WitegPruneRow5849.levels, 2^l.exponent=WitegRow5849.effective s →
    WitegTerminalEuler.mass (omitted stripped ps (2^l.exponent)) ≤ D

private theorem valid : cfg.valid = true := WitegHeaderAgreement.valid_of_header row WitegPruneRow5849.checked.1

private theorem possible_valid {L p : Nat} (h : p∈possible L) : 1<p := by
  have terms := (header_positive WitegPruneRow5849.checked.1).2.1
  exact of_decide_eq_true (List.all_eq_true.mp terms p (List.mem_filter.mp h).1)

private theorem caps_nonneg (xs : List Nat) : 0≤product cap xs := by
  induction xs with
  | nil => change (0:Rat)≤1; decide
  | cons p ps ih =>
    have eq : cap p = mkRat (p+1:Nat) (p-1) := by rw [cap,Rat.mkRat_eq_div]; rfl
    exact Rat.mul_nonneg (eq.symm ▸ nonnegative (p+1) (p-1)) ih

/-- The analytic omitted mass and true repeated multiplier imply the exact
LevelBudget consumed by the closed 5849 search-tree exclusion. -/
theorem levelBudget {c : Config} {z m d : Nat} {stripped : Nat→Nat} (mass : HiddenMass c z m d stripped)
    (repeated : mkRat m d ≤ Fraction.value cfg.base) : LevelBudget c z m d stripped := by
  intro s ps live l hl eff
  let L := 2^l.exponent
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have sizes (q) (hq : q∈ps) : 2≤q := live.sizes q (List.mem_append_right _ hq)
  have hid := mass s ps live l hl eff
  have ordinary : WitegTerminalEuler.mass (omitted stripped ps L) ≤
    D - BudgetGeometric.correctionValue (2^53) .ordinary := by
    change _ ≤ D-0
    simpa only [Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using hid
  have ep := WitegTerminalEuler.endpoint_bound stripped ps (possible L) 5849 53 .ordinary valid nd sizes
    (fun _ h => possible_valid h) ordinary
  have hold : 0 ≤ product cap (possible L) * Fraction.value cfg.tailCap :=
    Rat.mul_nonneg (caps_nonneg _) (nonnegative cfg.tailCap.num cfg.tailCap.den)
  calc endpoints stripped ps * mkRat m d ≤ (product cap (possible L)*Fraction.value cfg.tailCap)*mkRat m d :=
         Rat.mul_le_mul_of_nonneg_right ep (nonnegative m d)
       _ ≤ (product cap (possible L)*Fraction.value cfg.tailCap)*Fraction.value cfg.base :=
         Rat.mul_le_mul_of_nonneg_left repeated hold
       _ = _ := by
         change _ = l.price.value
         rw [WitegRow5849.level_price l hl]
         change (product cap (possible L)*Fraction.value cfg.tailCap)*Fraction.value cfg.base =
           (Fraction.value cfg.base*Fraction.value cfg.tailCap)*product cap (possible L)
         ac_rfl

def repeatedNum (z a f g : Nat) := (2^a+1)*(5849^f+1)*(z^g+1)
def repeatedDen (z a f g : Nat) := 2^a*5849^f*z^g

/-- The registered repeated-exponent bounds discharge the true multiplier. -/
theorem registered {c : Config} {z a f g : Nat} {stripped : Nat→Nat}
    (hz : 2^53≤z) (ha : 128≤a) (hf : 32≤f) (hg : 2≤g)
    (mass : HiddenMass c z (repeatedNum z a f g) (repeatedDen z a f g) stripped) :
    LevelBudget c z (repeatedNum z a f g) (repeatedDen z a f g) stripped :=
  levelBudget mass (actual_repeated_le_base .ordinary (by decide : 0<5849) hz ha hf hg)

/-- For this actual registered repeated-prime ratio, only the stated sum of
costs of unlisted smooth primes remains before excluding the original root. -/
theorem excludes {c : Config} {z a f g : Nat} {stripped : Nat→Nat} (base : c.w=5849)
    (hz : 2^53≤z) (ha : 128≤a) (hf : 32≤f) (hg : 2≤g)
    (mass : HiddenMass c z (repeatedNum z a f g) (repeatedDen z a f g) stripped) :
    ¬WitegRealized5849.Realized c z (repeatedNum z a f g) (repeatedDen z a f g) stripped ⟨2048,[31,223,607],Fraction.one⟩ := by
  have strict (u v t : Nat) : u*v*t < (u+1)*(v+1)*(t+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v)))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t) (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)))
  exact WitegUpper5849.excludes base hz (strict _ _ _) (registered hz ha hf hg mass)

#print axioms caps_nonneg
#print axioms registered
#print axioms excludes
#print axioms valid
#print axioms possible_valid
#print axioms levelBudget
end WitegTerminalLevel5849
