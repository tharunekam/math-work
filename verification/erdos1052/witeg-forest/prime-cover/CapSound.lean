module
prelude
public import WitegPruneSound
public import Init.Data.Nat.Lemmas
public import Init.Data.List.Lemmas
public import Init.Omega
@[expose] public section
namespace WitegPruneArithmetic

def terminalPrice (h : Header) (L : Nat) : Ratio :=
  h.terminals.foldl (fun v p => if L ≤ p then v.mul (ceiling p) else v) h.baseTail

def capFromFloors (a : Ratio) (floors : List (Nat × Nat)) : Ratio :=
  floors.foldl (fun v pair => v.mul (ceiling pair.2)) a

theorem price_eqv {h : Header} {levels : List Level} {l : Level}
    (ok : levels.all (checkLevel h) = true) (ltab : l ∈ levels) :
    l.price.pos = true ∧ l.price.eqv (terminalPrice h (2^l.exponent)) = true := by
  have c := List.all_eq_true.mp ok l ltab
  exact Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp c).1

theorem eqv_mul_right {a b : Ratio} (c : Ratio) (eqv : a.eqv b = true) :
    (a.mul c).eqv (b.mul c) = true := by
  apply beq_iff_eq.mpr
  change a.num*c.num*(b.den*c.den) = b.num*c.num*(a.den*c.den)
  have h : a.num*b.den = b.num*a.den := beq_iff_eq.mp eqv
  calc
    _ = (a.num*b.den)*(c.num*c.den) := by simp only [Nat.mul_comm,Nat.mul_left_comm]
    _ = (b.num*a.den)*(c.num*c.den) := congrArg (·*(c.num*c.den)) h
    _ = _ := by simp only [Nat.mul_comm,Nat.mul_left_comm]

theorem capFromFloors_eqv {a b : Ratio} (floors : List (Nat × Nat))
    (eqv : a.eqv b = true) : (capFromFloors a floors).eqv (capFromFloors b floors) = true := by
  induction floors generalizing a b with
  | nil => exact eqv
  | cons x xs ih => exact ih (eqv_mul_right _ eqv)

/-- Replace the cached terminal price in the upper test by the actual
terminal product over this header, without changing the cap as a rational. -/
theorem blockCap_eqv {h : Header} {levels : List Level} {l : Level}
    (ok : levels.all (checkLevel h) = true) (ltab : l ∈ levels) (b : Block) :
    (blockCap l b).eqv (capFromFloors (terminalPrice h (2^l.exponent)) b.floors) = true :=
  capFromFloors_eqv b.floors (price_eqv ok ltab).2

theorem floor_bounds {h : Header} {levels : List Level} {l : Level} {b : Block} {q f : Nat}
    (ok : levels.all (checkLevel h) = true) (ltab : l ∈ levels) (btab : b ∈ l.blocks)
    (mem : (q,f) ∈ b.floors) : 1 < q ∧ 2^l.exponent ≤ f ∧ 2*q-1 ≤ f := by
  have level := List.all_eq_true.mp ok l ltab
  have block := List.all_eq_true.mp (Bool.and_eq_true_iff.mp level).2 b btab
  have bounds := List.all_eq_true.mp (Bool.and_eq_true_iff.mp block).1 (q,f) mem
  obtain ⟨first,third⟩ := Bool.and_eq_true_iff.mp bounds
  obtain ⟨fst,snd⟩ := Bool.and_eq_true_iff.mp first
  exact ⟨of_decide_eq_true fst,of_decide_eq_true snd,of_decide_eq_true third⟩

theorem capFromFloors_pos {a : Ratio} {floors : List (Nat × Nat)}
    (positive : a.pos = true) (denominators : ∀ pd ∈ floors, 1<pd.2) :
    (capFromFloors a floors).pos = true := by
  induction floors generalizing a with
  | nil => exact positive
  | cons x xs ih =>
    have hx := denominators x (List.Mem.head _)
    obtain ⟨n,d⟩ := Bool.and_eq_true_iff.mp positive
    apply ih (a := a.mul (ceiling x.2))
    · apply Bool.and_eq_true_iff.mpr
      exact ⟨decide_eq_true (Nat.mul_pos (of_decide_eq_true n) (Nat.zero_lt_succ _)),
        decide_eq_true (Nat.mul_pos (of_decide_eq_true d) (Nat.sub_pos_of_lt hx))⟩
    · intro pd hp
      exact denominators pd (List.Mem.tail _ hp)

theorem blockCap_pos {h : Header} {levels : List Level} {l : Level} {b : Block}
    (ok : levels.all (checkLevel h) = true) (ltab : l ∈ levels) (btab : b ∈ l.blocks) :
    (blockCap l b).pos = true := by
  apply capFromFloors_pos (price_eqv ok ltab).1
  intro pd mem
  obtain ⟨q,f⟩ := pd
  obtain ⟨qlo,_,flo⟩ := floor_bounds ok ltab btab mem
  change 1<f
  omega

#print axioms blockCap_eqv
#print axioms floor_bounds
end WitegPruneArithmetic
