module
prelude
public import WitegFractionProof
public import Init.Data.List.Perm

public section
namespace WitegBalance

open WitegForest

/-- Multiplying the processed ratio by the ratios of all pending donors and
by the true repeated-prime factor m/d gives the target a/b. The fraction
representation records exactly its cross-multiplied natural-number identity. -/
structure Balanced (r : Fraction) (pending : List Nat) (m d a b : Nat) : Prop where
  denominator : 0 < d
  targetDenominator : 0 < b
  positive : ∀ p ∈ pending, 0 < p
  ratio : Fraction.Represents r (a*d*pending.prod) (b*m*(pending.map Nat.succ).prod)

abbrev donorFactor (p : Nat) : Fraction := ⟨p+1,p⟩

private theorem prod_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.prod = ys.prod := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.prod_cons, ih]
  | swap x y xs => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem successors_pos (ps : List Nat) : 0 < (ps.map Nat.succ).prod := by
  induction ps with
  | nil => decide
  | cons p ps ih => exact Nat.mul_pos (Nat.succ_pos _) ih

/-- State the invariant in the unreduced form of the unitary-product identity. -/
theorem cross {r : Fraction} {pending : List Nat} {m d a b : Nat}
    (h : Balanced r pending m d a b) :
    r.num * (pending.map Nat.succ).prod * m * b = a * r.den * pending.prod * d := by
  calc
    _ = r.num * (b*m*(pending.map Nat.succ).prod) := by ac_rfl
    _ = (a*d*pending.prod)*r.den := h.ratio.cross
    _ = _ := by ac_rfl

/-- Convert an initial unitary-product identity into a processed balance at
the root, where the stored ratio is exactly one. -/
theorem initial {pending : List Nat} {m d a b : Nat}
    (hm : 0 < m) (hd : 0 < d) (hb : 0 < b) (pos : ∀ p ∈ pending, 0 < p)
    (identity : (pending.map Nat.succ).prod * m * b = a * pending.prod * d) :
    Balanced Fraction.one pending m d a b := by
  refine ⟨hd, hb, pos, ⟨by decide, Nat.mul_pos (Nat.mul_pos hb hm) (successors_pos _), ?_⟩⟩
  change 1 * (b*m*(pending.map Nat.succ).prod) = (a*d*pending.prod)*1
  simpa only [Nat.one_mul,Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using identity

/-- The normalized fold in the executable has the exact raw Euler-factor
products, for every order of the chosen donors. -/
theorem selected_ratio (ps : List Nat) (pos : ∀ p ∈ ps, 0 < p) :
    Fraction.Represents (Fraction.product (ps.map donorFactor))
      (ps.map Nat.succ).prod ps.prod := by
  have ok (x : Fraction) (hx : x ∈ ps.map donorFactor) : 0 < x.den := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact pos p hp
  have ratio := Fraction.product_rep (ps.map donorFactor) ok
  simpa only [List.map_map, Function.comp_def, donorFactor, List.map_id_fun', id_eq, Nat.succ_eq_add_one] using ratio

/-- For any admissible choice permuting the actual slab, multiplying the
processed ratio by its normalized donor product preserves exact balance for
the unprocessed donors. Costs select the tags independently of this identity. -/
theorem advance {r : Fraction} {pending later : List Nat} {chosen actual : List (Nat × Nat)}
    {m d a b : Nat} (parent : Balanced r pending m d a b)
    (slab : pending.Perm (actual.map Prod.fst ++ later)) (choice : chosen.Perm actual) :
    Balanced (r.mul (Fraction.product ((chosen.map Prod.fst).map donorFactor))) later m d a b := by
  let ps := chosen.map Prod.fst
  have split : pending.Perm (ps ++ later) :=
    slab.trans ((choice.map Prod.fst).symm.append_right later)
  have dp : pending.prod = ps.prod * later.prod := by
    rw [prod_perm split, List.prod_append]
  have np : (pending.map Nat.succ).prod = (ps.map Nat.succ).prod * (later.map Nat.succ).prod := by
    rw [prod_perm (split.map Nat.succ), List.map_append, List.prod_append]
  have earlier (p : Nat) (hp : p ∈ ps) : 0 < p :=
    parent.positive p (split.mem_iff.mpr (List.mem_append_left _ hp))
  have later_pos (p : Nat) (hp : p ∈ later) : 0 < p :=
    parent.positive p (split.mem_iff.mpr (List.mem_append_right _ hp))
  have bm : 0 < b*m := by
    by_cases h : b*m = 0
    · have hp := parent.ratio.denom_pos
      rw [h, Nat.zero_mul] at hp
      exact (Nat.lt_irrefl _ hp).elim
    · exact Nat.pos_of_ne_zero h
  refine ⟨parent.denominator, parent.targetDenominator, later_pos, ?_⟩
  apply Fraction.transfer (Fraction.mul_rep parent.ratio (selected_ratio ps earlier))
    (Nat.mul_pos bm (successors_pos later))
  rw [dp,np]
  ac_rfl

#print axioms initial
#print axioms selected_ratio
#print axioms advance
end WitegBalance
