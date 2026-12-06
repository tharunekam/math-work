import W51ForcedWordTree
import W51ForcedPrefixes

/-! Certify witnesses for every seed with boundedly many black cells.
Their positions may be arbitrarily far from the driven wall. Branch
only on an added occupied position that reaches the existing witness. -/
namespace W51.ForcedSparseSeed

open W51.ForcedPacked W51.ForcedWordReduction W51.ForcedWordTree

def place (n : Nat) : List Nat → Nat
  | [] => n
  | j::js => place (2^j+n) js

def Ordered (low : Nat) : List Nat → Prop
  | [] => True
  | j::js => low≤j ∧ Ordered (j+1) js

private theorem unchanged (xs : List Nat) (n low : Nat) (small : n<2^low) (order : Ordered low xs) :
    ∀ j, j<low → (place n xs).testBit j=n.testBit j := by
  induction xs generalizing n low with
  | nil => exact fun _ _ => rfl
  | cons a rest ih =>
    have first : low≤a := order.1
    have ax : n<2^a := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_of_le (by decide) order.1)
    have bound : 2^a+n<2^(a+1) := by rw [Nat.pow_succ]; omega
    intro j before
    have eq := ih (2^a+n) (a+1) bound order.2 j (by omega)
    rw [Nat.testBit_two_pow_add_gt (show j<a by omega)] at eq
    exact eq

def seek (p z : Nat) : Nat → Nat → Nat → Option Nat
  | 0,_,_ => none
  | fuel+1,t,n =>
    let b := digit p z t
    if gate b n (digit p z (t+1)) then some t else seek p z fuel (t+1) (tick b n)

private theorem found (p z seed fuel t age : Nat)
    (h : seek p z fuel t (rows (digit p z) seed t)=some age) :
    age<t+fuel ∧ WitnessAt p z seed age := by
  induction fuel generalizing t with
  | zero => cases h
  | succ fuel ih =>
    change (if gate (digit p z t) (rows (digit p z) seed t) (digit p z (t+1)) then some t
      else seek p z fuel (t+1) (rows (digit p z) seed (t+1)))=some age at h
    split at h
    next yes =>
      have eq : t=age := Option.some.inj h
      subst age
      exact ⟨by omega,by simpa only [gate,WitnessAt,cells,Bool.and_eq_true_iff,beq_iff_eq] using yes⟩
    next _ =>
      obtain ⟨lt,hit⟩ := ih (t+1) h
      exact ⟨by omega,hit⟩

private theorem found_at_zero (p z n cap t : Nat) (e : seek p z cap 0 n=some t) :
    t<cap ∧ WitnessAt p z n t := by
  simpa only [Nat.zero_add] using found p z n cap 0 t e

def check (p z cap : Nat) : Nat → Nat → Nat → Bool
  | 0,n,_ => (seek p z cap 0 n).isSome
  | count+1,n,low =>
    match seek p z cap 0 n with
    | none => false
    | some t => (List.range (t+1-low)).all fun i =>
      check p z cap count (2^(low+i)+n) (low+i+1)

private theorem transfer (p z big n t : Nat)
    (same : ∀ j, j<t+1 → big.testBit j=n.testBit j) (hit : WitnessAt p z n t) :
    WitnessAt p z big t := by
  have eq := W51.ForcedPrefixes.prefix_local (physical (digit p z) big)
    (physical (digit p z) n) (t+1) same t 0 (by omega)
  exact ⟨hit.1,eq.trans hit.2⟩

theorem sound (p z cap r n low : Nat) (xs : List Nat) (order : Ordered low xs)
    (small : n<2^low) (budget : xs.length≤r) (verified : check p z cap r n low=true) :
    ∃ t, t<cap ∧ WitnessAt p z (place n xs) t := by
  induction r generalizing n low xs with
  | zero =>
    cases xs with
    | nil =>
      cases e : seek p z cap 0 n with
      | none => simp [check,e] at verified
      | some t => exact ⟨t,found_at_zero p z n cap t e⟩
    | cons a as => simp at budget
  | succ r ih =>
    cases e : seek p z cap 0 n with
    | none => simp [check,e] at verified
    | some t =>
      have atTime := found_at_zero p z n cap t e
      cases xs with
      | nil => exact ⟨t,atTime⟩
      | cons a tail =>
        have first : low≤a := order.1
        have nBound : n<2^a := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_of_le (by decide) order.1)
        by_cases before : a≤t
        · have index : a-low∈List.range (t+1-low) := List.mem_range.mpr (by omega)
          have all : (List.range (t+1-low)).all (fun i =>
              check p z cap r (2^(low+i)+n) (low+i+1))=true := by simpa only [check,e] using verified
          have child := List.all_eq_true.mp all (a-low) index
          rw [show low+(a-low)=a by omega] at child
          exact ih (2^a+n) (a+1) tail order.2 (by rw [Nat.pow_succ]; omega)
            (by simpa only [List.length_cons,Nat.succ_le_succ_iff] using budget) child
        · refine ⟨t,atTime.1,transfer p z _ n t ?_ atTime.2⟩
          have ord : Ordered a (a::tail) := ⟨Nat.le_refl _,order.2⟩
          intro j early
          exact unchanged (a::tail) n a nBound ord j (by omega)

#print axioms sound
end W51.ForcedSparseSeed
