import TagCancellation

/-! Candidate-specific donor floors for @witeg4's exact abundance search in
research/erdos1052-cross-suppliers/even_abundance.py at commit
034fdec6eba2c93598a0d676314e1681242430b4 in witeg4/open-math-agents.
An explicit finite allocation pays for each ordinary successor with a tag
or a pending prime. -/
namespace WitegRefinedPrices
local instance : Std.Associative (α := Rat) (· * ·) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (α := Rat) (· * ·) := ⟨Rat.mul_comm⟩
local instance : Trans (α := Rat) (· ≤ ·) (· ≤ ·) (· ≤ ·) := ⟨Rat.le_trans⟩

def cap (p : Nat) : Rat := ↑(p+1) / ↑(p-1)
def value (p : Nat) : Rat := ↑p / ↑(p-1)
def ratio (p : Nat) : Rat := ↑(p+1) / ↑p

private theorem frac_le {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) (h : a*d ≤ c*b) :
    ((a : Rat) / (b : Rat)) ≤ ((c : Rat) / (d : Rat)) := by
  have bp : (0 : Rat) < b := Rat.natCast_pos.mpr hb
  have dp : (0 : Rat) < d := Rat.natCast_pos.mpr hd
  apply Rat.le_of_mul_le_mul_right (c := (b : Rat) * (d : Rat)) _ (Rat.mul_pos bp dp)
  calc
    _ = (a : Rat) * d := by rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt bp)]
    _ ≤ (c : Rat) * b := by
      simpa only [Rat.natCast_mul] using Rat.natCast_le_natCast.mpr h
    _ = _ := by
      rw [Rat.mul_comm (b : Rat) (d : Rat), ← Rat.mul_assoc,
          Rat.div_mul_cancel (Rat.ne_of_gt dp)]

theorem pay {p : Nat} (hp : 2 ≤ p) : ratio p * value p = cap p := by
  have pp : (0 : Rat) < p := Rat.natCast_pos.mpr (by omega)
  unfold ratio value cap
  rw [Rat.div_def (p : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pp)]
  rfl

theorem cap_antitone {f p : Nat} (h : 2 ≤ f) (hf : f ≤ p) : cap p ≤ cap f := by
  apply frac_le (by omega) (by omega)
  conv => lhs; rw [show p+1 = (p-1)+2 by omega, Nat.add_mul]
  conv => rhs; rw [show f+1 = (f-1)+2 by omega, Nat.add_mul, Nat.mul_comm (f-1) (p-1)]
  omega

theorem unprocessed_price {q p : Nat} (hq : 2 ≤ q) (payfloor : 2*q ≤ p+1) :
    cap p ≤ value q := by
  apply frac_le (by omega) (by omega)
  conv => lhs; rw [show p+1 = (p-1)+2 by omega, Nat.add_mul]
  conv => rhs; rw [show q = (q-1)+1 by omega, Nat.add_mul, Nat.one_mul, Nat.mul_comm (q-1) (p-1)]
  omega

/-- The independently established local inequality for a donor paid by a tag
of height f or an unprocessed prime q. -/
theorem paid_by_tag {p f : Nat} (h : 2 ≤ f) (hfp : f ≤ p) :
    ratio p * value p ≤ cap f := by
  rw [pay (by omega)]
  exact cap_antitone h hfp

theorem paid_by_future {p q : Nat} (h : 2 ≤ q) (hqp : 2*q ≤ p+1) :
    ratio p * value p ≤ value q := by
  rw [pay (by omega)]
  exact unprocessed_price h hqp

open WitegTagCancellation

private theorem one_le_fraction {a b : Nat} (bpos : 0 < b) (order : b ≤ a) :
    1 ≤ (a : Rat) / (b : Rat) := by
  have h := frac_le (a := 1) (b := 1) (c := a) (d := b) (by decide) bpos (by simpa using order)
  have hone : (1 : Rat) / 1 = 1 := Rat.mul_inv_cancel 1 (by decide)
  simpa [hone] using h

private theorem one_le_cap {p : Nat} (hp : 2 ≤ p) : 1 ≤ cap p :=
  one_le_fraction (by omega) (by omega)

private theorem one_le_value {p : Nat} (hp : 2 ≤ p) : 1 ≤ value p :=
  one_le_fraction (by omega) (by omega)

private theorem one_le_ratio {p : Nat} (hp : 2 ≤ p) : 1 ≤ ratio p :=
  one_le_fraction (by omega) (by omega)

/-- The actual weight paid for a tag is C(floor q). A pending prime pays q/(q−1).
The clamp makes each price defined and at least one at arbitrary natural inputs. -/
def cost (tags : List Nat) (floor : Nat → Nat) (q : Nat) : Rat :=
  if q ∈ tags then cap (max 2 (floor q)) else value (max 2 q)

def endpointPrice (assign : Nat → Option Nat) (p : Nat) : Rat :=
  match assign p with
  | none => cap (max 2 p)
  | some _ => 1

/-- The refined tag-weight bound for an explicit donor allocation on a slab.
A donor assigned to a pending prime must satisfy ordinary doubling. For a tag
it suffices to prove the individual floor for that assignment. -/
theorem donor_floor_bound (pending tags unused : List Nat) (assign : Nat → Option Nat)
    (floor : Nat → Nat) (separate : ∀ p ∈ pending, p ∉ tags)
    (minPrime : ∀ p ∈ pending, 2 ≤ p)
    (allocation : ((pending.filterMap assign) ++ unused).Perm (tags ++ pending))
    (bound : ∀ p ∈ pending, ∀ q, assign p = some q →
       if q ∈ tags then 2 ≤ floor q ∧ floor q ≤ p else 2 ≤ q ∧ 2*q ≤ p+1) :
    product (fun p => ratio (max 2 p)) pending ≤
      product (cost tags floor) tags * product (endpointPrice assign) pending := by
  have wone q : 1 ≤ cost tags floor q := by
    unfold cost
    split
    · exact one_le_cap (Nat.le_max_left ..)
    · exact one_le_value (Nat.le_max_left ..)
  have tpos p : 0 ≤ endpointPrice assign p := by
    unfold endpointPrice
    split
    · exact Rat.le_trans (by decide : (0 : Rat) ≤ 1) (one_le_cap (Nat.le_max_left ..))
    · decide
  apply refined_residual pending tags unused assign _ _ _ wone
    (fun p => Rat.le_trans (by decide : (0 : Rat) ≤ 1) (one_le_ratio (Nat.le_max_left ..))) tpos allocation
  intro p hp
  have hp2 := minPrime p hp
  have pCost : cost tags floor p = value p := by simp [cost, separate p hp, Nat.max_eq_right hp2]
  rw [Nat.max_eq_right hp2, pCost]
  cases h : assign p with
  | none =>
    rw [pay hp2]
    simp [endpointPrice, h, Nat.max_eq_right hp2, Option.elim]
  | some q =>
    have hbound := bound p hp q h
    simp only [Option.elim, endpointPrice, h, Rat.mul_one]
    by_cases tag : q ∈ tags
    · rw [if_pos tag] at hbound
      simp only [cost, if_pos tag, Nat.max_eq_right hbound.1]
      exact paid_by_tag hbound.1 hbound.2
    · rw [if_neg tag] at hbound
      simp only [cost, if_neg tag, Nat.max_eq_right hbound.1]
      exact paid_by_future hbound.1 hbound.2

end WitegRefinedPrices
