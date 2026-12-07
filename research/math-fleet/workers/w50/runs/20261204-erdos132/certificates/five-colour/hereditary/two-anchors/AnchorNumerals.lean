module
prelude
public import AnchorShape
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Lemmas
@[expose] public section

namespace Erdos132.FiveColourAnchor

private theorem digit_lt {H : Type} [DecidableEq H] (s : Frame H) (x : H) : digit s x < 5 := by
  unfold digit
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

private theorem split_base_five {p q a b : Nat} (ha : a<5) (hb : b<5)
    (eq : p*5+a = q*5+b) : p=q ∧ a=b := by
  have ca := congrArg (fun n => n%5) eq
  have low : a=b := by simpa only [Nat.mul_add_mod_of_lt ha,Nat.mul_add_mod_of_lt hb] using ca
  have cq := congrArg (fun n => n/5) eq
  have high : p=q := by
    simpa only [Nat.mul_comm p 5,Nat.mul_comm q 5,Nat.mul_add_div (by decide : 0<5),
      Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,Nat.add_zero] using cq
  exact ⟨high,low⟩

/-- Separated base-five digits can be compared one at a time without decoding by search. -/
theorem signature_digits {V H : Type} [DecidableEq H] (g : V → V → H) (v : Frame V)
    (x y : V) (eq : signature g v x = signature g v y) :
    let s := palette g v
    digit s (g x v.a) = digit s (g y v.a) ∧ digit s (g x v.b) = digit s (g y v.b) ∧
    digit s (g x v.c) = digit s (g y v.c) ∧ digit s (g x v.d) = digit s (g y v.d) := by
  unfold signature at eq
  obtain ⟨hi,d⟩ := split_base_five (digit_lt _ _) (digit_lt _ _) eq
  obtain ⟨hi,c⟩ := split_base_five (digit_lt _ _) (digit_lt _ _) hi
  obtain ⟨a,b⟩ := split_base_five (digit_lt _ _) (digit_lt _ _) hi
  exact ⟨a,b,c,d⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem finite_palette : ∀ a b c d x y : Fin 5, let s : Frame (Fin 5) := ⟨a,b,c,d⟩
    digit s a = 0 → digit s b = 1 → digit s c = 2 → digit s d = 3 →
    digit s x = digit s y → x=y := by decide +kernel

private theorem initial_digits {V H : Type} [DecidableEq H] (g : V → V → H) (v : Frame V)
    (ad : admissible (shape g v)) : let s := palette g v
    digit s s.a = 0 ∧ digit s s.b = 1 ∧ digit s s.c = 2 ∧ digit s s.d = 3 := by
  have h (w : List Nat) (ok : admissible w) :
      w[0]? = some 0 ∧ w[1]? = some 1 ∧ w[2]? = some 2 ∧ w[3]? = some 3 := by
    rcases ok with h|h
    · rw [h]; decide
    · rw [h]; decide
  have ds := h (shape g v) ad
  simpa only [shape,palette,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] using ds

/-- Equality of packed signatures in either permitted anchor gives all four actual edge hues. -/
theorem signature_hues {V : Type} (g : V → V → Fin 5) (v : Frame V)
    (ok : admissible (shape g v)) (x y : V) (eq : signature g v x = signature g v y) :
    g x v.a = g y v.a ∧ g x v.b = g y v.b ∧ g x v.c = g y v.c ∧ g x v.d = g y v.d := by
  obtain ⟨da,db,dc,dd⟩ := signature_digits g v x y eq
  obtain ⟨d0,d1,d2,d3⟩ := initial_digits g v ok
  let s := palette g v
  have inj (u z : Fin 5) (h : digit s u = digit s z) : u=z :=
    finite_palette s.a s.b s.c s.d u z d0 d1 d2 d3 h
  exact ⟨inj _ _ da,inj _ _ db,inj _ _ dc,inj _ _ dd⟩

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.signature_digits
#print axioms Erdos132.FiveColourAnchor.signature_hues
