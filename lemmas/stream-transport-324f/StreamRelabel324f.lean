import PureNumericDefault

/-! Widen an upper-bound instruction to six slabs. Relating base-nine
integers leaves arbitrary trailing zero instructions available to the decoder. -/

namespace StreamRelabel324f
open WitegForest WitegPricesRun WitegDirective

def mark (d : Nat) : Nat := if d < 2 then d else 8

inductive Rel : Nat → Nat → Prop
  | zero : Rel 0 0
  | digit (d : Nat) (hd : d < 9) {a b : Nat} (h : Rel a b) :
      Rel (d + 9*a) (mark d + 9*b)

theorem mark_lt (d : Nat) : mark d < 9 := by
  unfold mark
  split <;> omega

theorem Rel.head {a b : Nat} (h : Rel a b) : b % 9 = mark (a % 9) := by
  cases h with
  | zero => rfl
  | digit d hd t =>
    have hm := mark_lt d
    rw [show (d + 9 * _) % 9 = d by omega]
    omega

theorem Rel.tail {a b : Nat} (h : Rel a b) : Rel (a/9) (b/9) := by
  cases h with
  | zero => exact Rel.zero
  | @digit d hd a b t =>
    have hm := mark_lt d
    simpa only [show (d + 9*a)/9=a by omega, show (mark d + 9*b)/9=b by omega] using t

theorem Rel.zero_right {a b : Nat} (h : Rel a b) (ha : a = 0) : b = 0 := by
  induction h with
  | zero => rfl
  | digit d hd h ih =>
    have dz : d = 0 := by omega
    have bz := ih (by omega)
    simp [dz,bz,mark]

def normalizeAux : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, a => mark (a%9) + 9 * normalizeAux n (a/9)

theorem rel_of_normalize (n a : Nat) (h : a / 9^n = 0) : Rel a (normalizeAux n a) := by
  induction n generalizing a with
  | zero =>
    have az : a = 0 := by simpa using h
    subst a
    exact Rel.zero
  | succ n ih =>
    have ht : (a/9) / 9^n = 0 := by simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ', Nat.mul_comm] using h
    have hr := Rel.digit (a%9) (Nat.mod_lt _ (by decide)) (ih (a/9) ht)
    rw [Nat.mod_add_div] at hr
    exact hr

/-! Every successful transition preserves the relation between the remaining
input integers. The guard on the transition is supplied by the pruning lemma. -/

def Sim (f g : State → Nat → Option Nat) : Prop :=
  ∀ s a b z, Rel a b → f s a = some z → ∃ z', Rel z z' ∧ g s b = some z'

theorem mapChildren {f g : State → Nat → Option Nat} (h : Sim f g)
    (xs : List (Option State)) (a b z : Nat) (ab : Rel a b)
    (hx : children f xs a = some z) : ∃ z', Rel z z' ∧ children g xs b = some z' := by
  induction xs generalizing a b with
  | nil =>
    have az : a = z := Option.some.inj hx
    exact ⟨b,az ▸ ab,rfl⟩
  | cons s xs ih =>
    cases s with
    | none => simp [children] at hx
    | some s =>
      cases hf : f s a with
      | none => simp [children,hf] at hx
      | some mid =>
        have rest : children f xs mid = some z := by simpa [children,hf] using hx
        obtain ⟨mid', related, hg⟩ := h s a b mid ab hf
        obtain ⟨z', final, hz⟩ := ih mid mid' related rest
        exact ⟨z',final,by simpa only [children,hg] using hz⟩

theorem decode_sim (F : Nat → Nat → Bool) (price : Nat → Fraction) (c : Config)
    (keep : ∀ s d, d < 9 → action F price c s d ≠ .failed →
        action F price c s (mark d) = action F price c s d)
    (depth : Nat) : Sim (decode F price c depth) (decode F price c depth) := by
  induction depth with
  | zero =>
    intro s a b z ab hx
    change none = some z at hx
    contradiction
  | succ depth ih =>
    intro s a b z ab hx
    let go := decode F price c depth
    have unfold_step (x : Nat) :
        decode F price c (depth+1) s x =
          (match action F price c s (x%9) with
           | .failed => none | .done => some (x/9) | .next xs => children go xs (x/9)) := by
      change WitegStrictPools.forceState s (fun t =>
        WitegStrictPools.forceNat (x/9) fun tail =>
          match action F price c t (x%9) with
          | .failed => none | .done => some tail | .next ys => children go ys tail) = _
      rw [WitegStrictPools.forceState_eq, WitegStrictPools.forceNat_eq]
    rw [unfold_step] at hx
    cases hc : action F price c s (a%9) with
    | failed => simp [hc] at hx
    | done =>
      have hnew := keep s (a%9) (Nat.mod_lt _ (by decide)) (by simp [hc])
      rw [hc,←ab.head] at hnew
      have az : a/9 = z := Option.some.inj (by simpa [hc] using hx)
      exact ⟨b/9,az ▸ ab.tail,by rw [unfold_step,hnew]⟩
    | next xs =>
      have hnew := keep s (a%9) (Nat.mod_lt _ (by decide)) (by simp [hc])
      rw [hc,←ab.head] at hnew
      obtain ⟨z', rel, finish⟩ := mapChildren ih xs (a/9) (b/9) z ab.tail (by simpa [hc] using hx)
      exact ⟨z',rel,by simpa [unfold_step,hnew] using finish⟩

#print axioms rel_of_normalize
#print axioms decode_sim
end StreamRelabel324f
