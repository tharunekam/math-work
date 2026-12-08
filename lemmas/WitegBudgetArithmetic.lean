module
prelude
public import WitegFractionRat
public import Init.Data.Int.Lemmas
public import Init.Data.List.Impl

@[expose] public section
namespace WitegForest.Fraction

theorem value_add {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den) :
    value (x.add y) = value x + value y := by
  have h := value_eq_mkRat (add_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)
  unfold value at *
  simpa only [Rat.mkRat_add_mkRat _ _ (Nat.ne_of_gt hx) (Nat.ne_of_gt hy),
    Int.natCast_add,Int.natCast_mul] using h

theorem value_sub {x y : Fraction} (hx : 0 < x.den) (hy : 0 < y.den)
    (order : y.num*x.den ≤ x.num*y.den) : value (x.sub y) = value x - value y := by
  rw [value_eq_mkRat (sub_rep (n := x.num) (d := x.den) (m := y.num) (f := y.den)
    ⟨hx,hx,rfl⟩ ⟨hy,hy,rfl⟩)]
  have xi : (x.den : Int) ≠ 0 := by omega
  have yi : (y.den : Int) ≠ 0 := by omega
  simp only [value, ← Rat.divInt_ofNat, Rat.divInt_sub_divInt _ _ xi yi,
    Int.ofNat_sub order, Int.natCast_mul]

/-- Rational sum over the exact powers supplied by makeConfig. -/
def reciprocalSum : List Nat → Rat
  | [] => 0
  | p :: ps => value ⟨1,p⟩ + reciprocalSum ps

theorem inverse_fold (xs : List Nat) (acc : Fraction)
    (positive : ∀ p ∈ xs, 0 < p) (init : 0 < acc.den) :
    let out := xs.foldl (fun x p => x.add ⟨1,p⟩) acc
    0 < out.den ∧ value out = value acc + reciprocalSum xs := by
  induction xs generalizing acc with
  | nil => simp [reciprocalSum,init,Rat.add_zero]
  | cons p ps ih =>
    have hp : 0 < p := positive p (by simp)
    have h := ih (acc.add ⟨1,p⟩) (fun q hq => positive q (List.mem_cons_of_mem _ hq))
      (add_rep (n := acc.num) (d := acc.den) (m := 1) (f := p)
        ⟨init,init,rfl⟩ ⟨hp,hp,rfl⟩).stored_pos
    simpa only [List.foldl_cons, reciprocalSum, value_add init (show 0 < (⟨1,p⟩ : Fraction).den from hp), Rat.add_assoc] using h

end WitegForest.Fraction
