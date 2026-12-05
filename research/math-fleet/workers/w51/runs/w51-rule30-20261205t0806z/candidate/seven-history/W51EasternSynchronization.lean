import W51Word13Physical

/-! Finite boundary histories determining two and three eastern cells.
The all-black nine-tick case is Rule30BlackRuns.nine_black. -/

namespace W51.EasternSynchronization

open W51.Word13

private def duration (m : Nat) := if m<2 then 9 else 14
private def word (m : Nat) : Nat := if m=0 then 255 else if m=1 then 511 else if m=2 then 12 else 8204

private def possible (m t x : Nat) : Bool :=
  let table := if m=0 then 0x888888888808888846464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff else if m=1 then 0x444444444404444446464446460444464647444746054447c6c7c4474685c447c6d7c4574695c457e6d7e4576695e457e7d7e5576695e557e7d7e5d76695e5d7f7d7f5d77795f5d7ffffffffffffffff
    else if m=2 then 0x202020202020202020282028202020282028202a2020202aa028a02aa020202aa028a22aa020222aa828a22aa820222aa82aa22aa82a222aa86aa26aa86aa22aaa6ab22aaa6ab22acbea8aaa896a9aaae7d7e4d66695e4c65597759757957517aa6bba6bab6aba6bfbebfaebbb6afaebffffffffffffffff else 0x101010101010101020282028202020282028202a2020202aa028a02aa020202aa028a22aa020222aa828a22aa820222aa82aa22aa82a222aa86aa26aa86aa22aaa6ab22aaa6ab22acbea8aaa896a9aaae7d7e4d66695e4c65597759757957517aa6bba6bab6aba6bfbebfaebbb6afaebffffffffffffffff
  table.testBit (64*t+x)

private theorem begin_table : ∀ (m : Fin 4) (x : Fin 64), possible m.val 0 x.val=true :=
  by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 32000000 in
private theorem forward_table : ∀ (m : Fin 4) (t : Fin 14) (x : Fin 64) (z : Bool),
    t.val<duration m.val → possible m.val t.val x.val=true →
    possible m.val (t.val+1) (step ((word m.val).testBit t.val) z x.val)=true := by decide +kernel

private theorem end_table : ∀ (m : Fin 4) (x : Fin 64), possible m.val (duration m.val) x.val=true →
    (if m.val<2 then x.val%4=(if m.val=0 then 3 else 2) else x.val%8=(if m.val=2 then 5 else 4)) := by decide +kernel

private theorem decode_two : ∀ a b c d e f z : Bool, encode a b c d e f%4=(if z then 2 else 3) →
    a=(!z) ∧ b=true := by decide +kernel

private theorem decode_three : ∀ a b c d e f z : Bool,
    encode a b c d e f%8=(if z then 4 else 5) → a=(!z) ∧ b=false ∧ c=true := by decide +kernel

private theorem ends (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int)
    (m : Nat) (hm : m<4) (input : ∀ t, t<duration m → s (A+t) c=(word m).testBit t) :
    let T := A+duration m
    let x := encode (s T (c+1)) (s T (c+2)) (s T (c+3)) (s T (c+4)) (s T (c+5)) (s T (c+6))
    if m<2 then x%4=(if m=0 then 3 else 2) else x%8=(if m=2 then 5 else 4) := by
  let row (t : Nat) := encode (s (A+t) (c+1)) (s (A+t) (c+2)) (s (A+t) (c+3))
    (s (A+t) (c+4)) (s (A+t) (c+5)) (s (A+t) (c+6))
  have bound (t : Nat) : row t<64 := encode_bound _ _ _ _ _ _
  have actual (t : Nat) : row (t+1)=step (s (A+t) c) (s (A+t) (c+7)) (row t) := by
    unfold row
    rw [show A+(t+1)=A+t+1 by omega,update (A+t) (c+1),update (A+t) (c+2),
      update (A+t) (c+3),update (A+t) (c+4),update (A+t) (c+5),update (A+t) (c+6)]
    simp only [show c+1-1=c by omega,show c+1+1=c+2 by omega,show c+2-1=c+1 by omega,
      show c+2+1=c+3 by omega,show c+3-1=c+2 by omega,show c+3+1=c+4 by omega,
      show c+4-1=c+3 by omega,show c+4+1=c+5 by omega,show c+5-1=c+4 by omega,
      show c+5+1=c+6 by omega,show c+6-1=c+5 by omega,show c+6+1=c+7 by omega]
    exact encode_step _ _ _ _ _ _ _ _
  have reached (t : Nat) (ht : t≤duration m) : possible m t (row t)=true := by
    induction t with
    | zero => exact begin_table ⟨m,hm⟩ ⟨row 0,bound 0⟩
    | succ t ih =>
      have lim : duration m≤14 := by unfold duration; split <;> decide
      rw [actual,input t (by omega)]
      have before : t<duration m := by omega
      exact forward_table ⟨m,hm⟩ ⟨t,Nat.lt_of_lt_of_le before lim⟩ ⟨row t,bound t⟩ _ before (ih (Nat.le_of_lt before))
  exact end_table ⟨m,hm⟩ ⟨_,bound _⟩ (reached _ (Nat.le_refl _))

/-- Eight black readings followed by b determine two eastern cells.
For a black final tick this is the sponsor's nine-black result. -/
theorem nine (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int) (b : Bool)
    (input : ∀ j, j<9 → s (A+j) c=(if b then 511 else 255 : Nat).testBit j) :
    s (A+9) (c+1)=(!b) ∧ s (A+9) (c+2)=true := by
  apply decode_two _ _ (s (A+9) (c+3)) (s (A+9) (c+4)) (s (A+9) (c+5)) (s (A+9) (c+6)) b
  cases b with
  | false => exact ends s update A c 0 (by decide) input
  | true => exact ends s update A c 1 (by decide) input

/-- The words 00110000000000 and 00110000000001 determine the next
three eastern cells. The first is complementary to the final driver bit. -/
theorem fourteen (s : Nat → Int → Bool) (update : Evolves s) (A : Nat) (c : Int) (b : Bool)
    (input : ∀ j, j<14 → s (A+j) c=(if b then 8204 else 12 : Nat).testBit j) :
    s (A+14) (c+1)=(!b) ∧ s (A+14) (c+2)=false ∧ s (A+14) (c+3)=true := by
  apply decode_three _ _ _ (s (A+14) (c+4)) (s (A+14) (c+5)) (s (A+14) (c+6)) b
  cases b with
  | false => exact ends s update A c 2 (by decide) input
  | true => exact ends s update A c 3 (by decide) input

#print axioms nine
#print axioms fourteen
end W51.EasternSynchronization
