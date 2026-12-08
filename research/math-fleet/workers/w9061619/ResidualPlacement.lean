import ResidualSignatures

/-! # Distinct representatives of four residual cell residues off the corner boxes -/

namespace PentominoSigned.ResidualPlacement

open DoubleCorner10 ResidualSignatures

abbrev Residue := Fin 6 × Fin 6
abbrev Cell := Nat × Nat

/-- The row or the column misses both width-four edge bands. -/
def inCross (n : Nat) (p : Cell) : Prop :=
  p.1 < n ∧ p.2 < n ∧
  ((4 ≤ p.1 ∧ p.1 + 4 < n) ∨ (4 ≤ p.2 ∧ p.2 + 4 < n))

/-- Four distinct choices with the same coordinate residues, all on the
smallest allowed board. The last branch treats the residue pair (5,5). -/
def place (r c : Fin 6) (j : Fin 4) : Cell :=
  match j.val with
  | 0 => (6 + r.val, c.val)
  | 1 => (r.val, 6 + c.val)
  | 2 => (6 + r.val, 6 + c.val)
  | _ => if c.val < 5 then (6 + r.val, 12 + c.val)
         else if r.val < 5 then (12 + r.val, 6 + c.val)
         else (r.val, c.val)

private theorem placement_table : ∀ r c : Fin 6, ∀ j : Fin 4,
    inCross 17 (place r c j) ∧
    (place r c j).1 % 6 = r.val ∧ (place r c j).2 % 6 = c.val := by
  unfold inCross
  decide +kernel

private theorem separated : ∀ r c : Fin 6, ∀ i j : Fin 4,
    place r c i = place r c j → i = j := by decide +kernel

private theorem slot_eq_of_place_eq {r c u v : Fin 6} {a b : Fin 4}
    (eq : place r c a = place u v b) : a = b := by
  obtain ⟨_, hr, hc⟩ := placement_table r c a
  obtain ⟨_, hu, hv⟩ := placement_table u v b
  have ru : r = u := Fin.ext (hr.symm.trans ((congrArg (fun p : Cell => p.1 % 6) eq).trans hu))
  have cv : c = v := Fin.ext (hc.symm.trans ((congrArg (fun p : Cell => p.2 % 6) eq).trans hv))
  subst u
  subst v
  exact separated r c a b eq

theorem realize {n h : Nat} (hn : 17 ≤ n) (hh : h ≤ 4) (f : Fin h → Residue) :
    ∃ p : Fin h → Cell, Function.Injective p ∧
      ∀ i, inCross n (p i) ∧ (p i).1 % 6 = (f i).1.val ∧ (p i).2 % 6 = (f i).2.val := by
  let slot (i : Fin h) : Fin 4 := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hh⟩
  let p (i : Fin h) := place (f i).1 (f i).2 (slot i)
  refine ⟨p, ?_, ?_⟩
  · intro i j eq
    have same : slot i = slot j := slot_eq_of_place_eq eq
    exact Fin.ext (congrArg (fun k : Fin 4 => k.val) same)
  · intro i
    obtain ⟨small, hr, hc⟩ := placement_table (f i).1 (f i).2 (slot i)
    refine ⟨?_, hr, hc⟩
    change inCross n (place (f i).1 (f i).2 (slot i))
    unfold inCross at small ⊢
    omega

/-- The listed residues contribute exactly the required stripe charge. -/
def accounts : List Residue → Charge → Prop
  | [], s => s = ⟨0, 0, 0, 0⟩
  | a :: rest, s => accounts rest (minus s (point a.1.val a.2.val))

private theorem extract {h : Nat} {s : Charge} (hs : sites h s) :
    ∃ L : List Residue, L.length = h ∧ accounts L s := by
  induction h generalizing s with
  | zero => exact ⟨[], rfl, hs⟩
  | succ h ih =>
    obtain ⟨r, c, tail⟩ := hs
    obtain ⟨L, size, tally⟩ := ih tail
    exact ⟨(r,c) :: L, by simp [size], tally⟩

private theorem recover (L : List Residue) (s : Charge) (h : accounts L s) :
    sites L.length s := by
  induction L generalizing s with
  | nil => exact h
  | cons a L ih =>
    exact ⟨a.1, a.2, ih _ h⟩

/-- Both stripe inequalities are sufficient for distinct placements clear of
all four corner boxes for at most four additional holes on any n ≥ 17 board.
The list records the residues of the actual cells. -/
theorem stripe_placement_iff {n h : Nat} (hn : 17 ≤ n) (hh : h ≤ 4) (s : Charge) :
    (admitted h s.r0 s.r1 ∧ admitted h s.c0 s.c1) ↔
    ∃ (L : List Residue) (p : Fin L.length → Cell),
      L.length = h ∧ accounts L s ∧ Function.Injective p ∧
      ∀ i, inCross n (p i) ∧ (p i).1 % 6 = (L.get i).1.val ∧
        (p i).2 % 6 = (L.get i).2.val := by
  constructor
  · intro ok
    obtain ⟨L, size, tally⟩ := extract ((sites_iff h s).mpr ok)
    obtain ⟨p, inj, placed⟩ := realize hn (by simpa only [size] using hh : L.length ≤ 4) L.get
    exact ⟨L, p, size, tally, inj, placed⟩
  · intro witnesses
    obtain ⟨L, _, size, tally, _⟩ := witnesses
    apply (sites_iff h s).mp
    rw [← size]
    exact recover L s tally

#print axioms PentominoSigned.ResidualPlacement.realize
#print axioms PentominoSigned.ResidualPlacement.stripe_placement_iff
end PentominoSigned.ResidualPlacement
