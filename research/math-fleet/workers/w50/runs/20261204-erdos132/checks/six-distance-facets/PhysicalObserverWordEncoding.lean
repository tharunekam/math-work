import PhysicalObserverSpokeTrace
import Mathlib.Tactic.IntervalCases

namespace Erdos132.ObserverPatterns

def countFlags (f : Nat → Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (if f i then 1 else 0)+countFlags f n (i+1)

def weight (c : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, i => (c i <<< (3*i))+weight c n (i+1)

theorem append_stats (c : Nat → Nat) (n i w nf : Nat) :
    (appendColors c n i w nf).1=w+weight c n i ∧
    (appendColors c n i w nf).2=nf+countFlags (fun j=>decide (c j=5)) n i := by
  induction n generalizing i w nf with
  | zero => simp [appendColors,weight,countFlags]
  | succ n ih =>
    by_cases f : c i=5
    · simpa only [appendColors,weight,countFlags,if_pos f,decide_eq_true f,if_true,pack,
        Nat.add_assoc] using ih (i+1) (pack w (c i) i) (nf+1)
    · simpa only [appendColors,weight,countFlags,if_neg f,decide_eq_false f,Bool.false_eq_true,
        if_false,Nat.zero_add,pack,Nat.add_assoc] using ih (i+1) (pack w (c i) i) nf

def sevenWord (c : Nat → Nat) : Nat := (appendColors c 7 0 0 0).1

theorem sevenWord_value (c : Nat → Nat) :
    sevenWord c=c 0+8*c 1+64*c 2+512*c 3+4096*c 4+32768*c 5+262144*c 6 := by
  rw [sevenWord,(append_stats c 7 0 0 0).1]
  norm_num [weight,Nat.shiftLeft_eq] <;> omega

theorem sevenWord_digit (c : Nat → Nat) (legal : ∀ i,i<7 → c i<6) (i : Nat) (hi : i<7) :
    spoke (sevenWord c) i=c i := by
  have h0:=legal 0 (by decide)
  have h1:=legal 1 (by decide)
  have h2:=legal 2 (by decide)
  have h3:=legal 3 (by decide)
  have h4:=legal 4 (by decide)
  have h5:=legal 5 (by decide)
  have h6:=legal 6 (by decide)
  rw [sevenWord_value]
  interval_cases i <;> norm_num [spoke,Nat.shiftRight_eq_div_pow] <;> omega

theorem flags_agree (u v : Nat → Bool) (n i : Nat)
    (same : ∀ j,i≤j → j<i+n → u j=v j) : countFlags u n i=countFlags v n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [countFlags,same i le_rfl (by omega)]
    rw [ih (i+1) (by intro j l h; exact same j (by omega) (by omega))]

def encodeSeven (a b c d e f g : Bool) : Nat :=
  a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat

theorem encodeSeven_spec (a b c d e f g : Bool) : encodeSeven a b c d e f g<128 ∧
    vertices.map (bit (encodeSeven a b c d e f g))=[a,b,c,d,e,f,g] := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide

theorem encoded_predicate (old : Nat → Bool) :
    ∃ m : Fin 128, ∀ i,i<7 → bit m.val i=old i := by
  obtain ⟨bound,data⟩:=encodeSeven_spec (old 0) (old 1) (old 2) (old 3) (old 4) (old 5) (old 6)
  refine ⟨⟨_,bound⟩,?_⟩
  intro i hi
  have h:=congrArg (fun l : List Bool=>l.getD i false) data
  interval_cases i <;> exact h

theorem mask_dichotomy : ∀ m : Fin 128,
    (3≤countFlags (fun i=> !bit m.val i) 7 0 →
      triples.any (fun t=> !bit m.val t.1 && !bit m.val t.2.1 && !bit m.val t.2.2)=true) ∧
    (countFlags (fun i=> !bit m.val i) 7 0<3 → 5≤(vertices.filter (bit m.val)).length) := by decide

end Erdos132.ObserverPatterns
#print axioms Erdos132.ObserverPatterns.sevenWord_digit
#print axioms Erdos132.ObserverPatterns.mask_dichotomy
