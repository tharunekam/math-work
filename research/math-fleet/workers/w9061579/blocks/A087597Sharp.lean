prelude
import Init.Prelude

/-! The three-digit multiplicity bound for OEIS A087597.
    The five-row sublemmas keep each kernel conversion small. -/

namespace A087597.Replica

noncomputable def gap (a b : Nat) : Nat := Nat.add (Nat.sub a b) (Nat.sub b a)

noncomputable def residue (d x : Nat) : Nat :=
  let u := Nat.mod x 10
  let v := Nat.mod (Nat.div x 10) 10
  let w := Nat.mod (Nat.div x 100) 10
  Nat.mod (Nat.add (gap d u) (Nat.add (Nat.mul 10 (gap u v)) (Nat.mul 100 (gap v w)))) 125

noncomputable def image (d a j : Nat) : Nat := residue d (Nat.add a (Nat.mul 125 j))

noncomputable def multiplicity (d a b : Nat) : Nat :=
  Nat.rec 0 (fun j acc => Nat.add acc (Bool.rec 0 1 (Nat.beq (image d a j) b))) 8

noncomputable def allBelow (n : Nat) (p : Nat → Bool) : Bool :=
  Nat.rec true (fun j acc => Bool.and acc (p j)) n

noncomputable def exceptional (d a b : Nat) : Bool :=
  Bool.and (Nat.beq b 25) (Bool.or
    (Bool.and (Nat.beq d 0) (Nat.beq a 25))
    (Bool.and (Nat.beq d 9) (Nat.beq a 99)))

noncomputable def cap (d a b : Nat) : Nat :=
  @Bool.rec (fun _ => Nat) 4 5 (exceptional d a b)

noncomputable def row (d a : Nat) : Bool :=
  allBelow 8 (fun j => Nat.ble (multiplicity d a (image d a j)) (cap d a (image d a j)))

noncomputable def digit (d : Nat) : Bool := allBelow 125 (row d)

theorem exact_first : Eq (multiplicity 0 25 25) 5 := Eq.refl 5
theorem exact_second : Eq (multiplicity 9 99 25) 5 := Eq.refl 5

end A087597.Replica

namespace A087597.Replica

private theorem leftAnd : (x y : Bool) → Eq (Bool.and x y) true → Eq x true
  | false, _, h => nomatch h
  | true, _, _ => Eq.refl true

private theorem rightAnd : (x y : Bool) → Eq (Bool.and x y) true → Eq y true
  | false, _, h => nomatch h
  | true, _, h => h

theorem getBelow {p : Nat → Bool} {i n : Nat} (hi : LT.lt i n) :
    Eq (allBelow n p) true → Eq (p i) true :=
  @Nat.le.rec (Nat.succ i) (fun m _ => Eq (allBelow m p) true → Eq (p i) true)
    (rightAnd (allBelow i p) (p i))
    (fun {_} _ ih h => ih (leftAnd _ _ h)) n hi

noncomputable def priorCount (d a b n : Nat) : Nat :=
  Nat.rec 0 (fun j acc => Nat.add acc (Bool.rec 0 1 (Nat.beq (image d a j) b))) n

private inductive Hit (d a b n : Nat) : Prop where
  | found (j : Nat) (inRange : LT.lt j n) (same : Eq (image d a j) b)

private theorem hit_or_zero (d a b : Nat) :
    (n : Nat) → Or (Eq (priorCount d a b n) 0)
        (Hit d a b n)
  | 0 => Or.inl (Eq.refl 0)
  | Nat.succ n =>
    match hb : Nat.beq (image d a n) b with
    | true => Or.inr ⟨n, Nat.lt_succ_self n, Nat.eq_of_beq_eq_true hb⟩
    | false =>
      match hit_or_zero d a b n with
      | Or.inl hp =>
        Or.inl (Eq.trans (congrArg (fun v : Bool => Nat.add (priorCount d a b n)
                                (@Bool.rec (fun _ => Nat) 0 1 v)) hb) hp)
      | Or.inr ⟨j, hj, he⟩ =>
        Or.inr ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_succ n), he⟩

theorem global_from_table (table : Eq (allBelow 10 digit) true)
    {d a : Nat} (hd : LT.lt d 10) (ha : LT.lt a 125) (b : Nat) :
    LE.le (multiplicity d a b) (cap d a b) :=
  match hit_or_zero d a b 8 with
  | Or.inl hz => Eq.subst (motive := fun v => LE.le v (cap d a b)) (Eq.symm hz) (Nat.zero_le _)
  | Or.inr ⟨j, hj, he⟩ =>
    have hdigit := getBelow (p := digit) hd table
    have hrow := getBelow (p := row d) ha hdigit
    have hvalue := getBelow (i := j) (p := fun t => Nat.ble (multiplicity d a (image d a t)) (cap d a (image d a t))) hj hrow
    Eq.subst (motive := fun v => LE.le (multiplicity d a v) (cap d a v)) he (Nat.le_of_ble_eq_true hvalue)

theorem grow {p : Nat → Bool} {n : Nat} (h : Eq (allBelow n p) true)
    (part : Eq (p n) true) : Eq (allBelow (Nat.succ n) p) true :=
  Eq.trans (congrArg (fun v => Bool.and v (p n)) h) part

end A087597.Replica

namespace A087597.Replica

private theorem advance {p : Nat → Bool} {n : Nat} (h : Eq (allBelow n p) true)
    (part : Eq (p n) true) : Eq (allBelow (Nat.succ n) p) true :=
  Eq.trans (congrArg (fun v => Bool.and v (p n)) h) part

theorem advanceFive {p : Nat → Bool} {s : Nat} (h : Eq (allBelow s p) true)
    (h₀ : Eq (p s) true) (h₁ : Eq (p (Nat.add s 1)) true)
    (h₂ : Eq (p (Nat.add s 2)) true) (h₃ : Eq (p (Nat.add s 3)) true)
    (h₄ : Eq (p (Nat.add s 4)) true) : Eq (allBelow (Nat.add s 5) p) true :=
  advance (n := Nat.add s 4) (p := p)
    (advance (n := Nat.add s 3) (p := p)
      (advance (n := Nat.add s 2) (p := p)
        (advance (n := Nat.add s 1) (p := p)
          (advance (n := s) (p := p) h h₀) h₁) h₂) h₃) h₄
end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit0_through5 : Eq (allBelow 5 (row 0)) true :=
  @advanceFive (row 0) 0 rfl rfl rfl rfl rfl rfl

private theorem digit0_through10 : Eq (allBelow 10 (row 0)) true :=
  @advanceFive (row 0) 5 digit0_through5 rfl rfl rfl rfl rfl

private theorem digit0_through15 : Eq (allBelow 15 (row 0)) true :=
  @advanceFive (row 0) 10 digit0_through10 rfl rfl rfl rfl rfl

private theorem digit0_through20 : Eq (allBelow 20 (row 0)) true :=
  @advanceFive (row 0) 15 digit0_through15 rfl rfl rfl rfl rfl

private theorem digit0_through25 : Eq (allBelow 25 (row 0)) true :=
  @advanceFive (row 0) 20 digit0_through20 rfl rfl rfl rfl rfl

private theorem digit0_through30 : Eq (allBelow 30 (row 0)) true :=
  @advanceFive (row 0) 25 digit0_through25 rfl rfl rfl rfl rfl

private theorem digit0_through35 : Eq (allBelow 35 (row 0)) true :=
  @advanceFive (row 0) 30 digit0_through30 rfl rfl rfl rfl rfl

private theorem digit0_through40 : Eq (allBelow 40 (row 0)) true :=
  @advanceFive (row 0) 35 digit0_through35 rfl rfl rfl rfl rfl

private theorem digit0_through45 : Eq (allBelow 45 (row 0)) true :=
  @advanceFive (row 0) 40 digit0_through40 rfl rfl rfl rfl rfl

private theorem digit0_through50 : Eq (allBelow 50 (row 0)) true :=
  @advanceFive (row 0) 45 digit0_through45 rfl rfl rfl rfl rfl

private theorem digit0_through55 : Eq (allBelow 55 (row 0)) true :=
  @advanceFive (row 0) 50 digit0_through50 rfl rfl rfl rfl rfl

private theorem digit0_through60 : Eq (allBelow 60 (row 0)) true :=
  @advanceFive (row 0) 55 digit0_through55 rfl rfl rfl rfl rfl

private theorem digit0_through65 : Eq (allBelow 65 (row 0)) true :=
  @advanceFive (row 0) 60 digit0_through60 rfl rfl rfl rfl rfl

private theorem digit0_through70 : Eq (allBelow 70 (row 0)) true :=
  @advanceFive (row 0) 65 digit0_through65 rfl rfl rfl rfl rfl

private theorem digit0_through75 : Eq (allBelow 75 (row 0)) true :=
  @advanceFive (row 0) 70 digit0_through70 rfl rfl rfl rfl rfl

private theorem digit0_through80 : Eq (allBelow 80 (row 0)) true :=
  @advanceFive (row 0) 75 digit0_through75 rfl rfl rfl rfl rfl

private theorem digit0_through85 : Eq (allBelow 85 (row 0)) true :=
  @advanceFive (row 0) 80 digit0_through80 rfl rfl rfl rfl rfl

private theorem digit0_through90 : Eq (allBelow 90 (row 0)) true :=
  @advanceFive (row 0) 85 digit0_through85 rfl rfl rfl rfl rfl

private theorem digit0_through95 : Eq (allBelow 95 (row 0)) true :=
  @advanceFive (row 0) 90 digit0_through90 rfl rfl rfl rfl rfl

private theorem digit0_through100 : Eq (allBelow 100 (row 0)) true :=
  @advanceFive (row 0) 95 digit0_through95 rfl rfl rfl rfl rfl

private theorem digit0_through105 : Eq (allBelow 105 (row 0)) true :=
  @advanceFive (row 0) 100 digit0_through100 rfl rfl rfl rfl rfl

private theorem digit0_through110 : Eq (allBelow 110 (row 0)) true :=
  @advanceFive (row 0) 105 digit0_through105 rfl rfl rfl rfl rfl

private theorem digit0_through115 : Eq (allBelow 115 (row 0)) true :=
  @advanceFive (row 0) 110 digit0_through110 rfl rfl rfl rfl rfl

private theorem digit0_through120 : Eq (allBelow 120 (row 0)) true :=
  @advanceFive (row 0) 115 digit0_through115 rfl rfl rfl rfl rfl

theorem digit0Certificate : Eq (digit 0) true :=
  @advanceFive (row 0) 120 digit0_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit1_through5 : Eq (allBelow 5 (row 1)) true :=
  @advanceFive (row 1) 0 rfl rfl rfl rfl rfl rfl

private theorem digit1_through10 : Eq (allBelow 10 (row 1)) true :=
  @advanceFive (row 1) 5 digit1_through5 rfl rfl rfl rfl rfl

private theorem digit1_through15 : Eq (allBelow 15 (row 1)) true :=
  @advanceFive (row 1) 10 digit1_through10 rfl rfl rfl rfl rfl

private theorem digit1_through20 : Eq (allBelow 20 (row 1)) true :=
  @advanceFive (row 1) 15 digit1_through15 rfl rfl rfl rfl rfl

private theorem digit1_through25 : Eq (allBelow 25 (row 1)) true :=
  @advanceFive (row 1) 20 digit1_through20 rfl rfl rfl rfl rfl

private theorem digit1_through30 : Eq (allBelow 30 (row 1)) true :=
  @advanceFive (row 1) 25 digit1_through25 rfl rfl rfl rfl rfl

private theorem digit1_through35 : Eq (allBelow 35 (row 1)) true :=
  @advanceFive (row 1) 30 digit1_through30 rfl rfl rfl rfl rfl

private theorem digit1_through40 : Eq (allBelow 40 (row 1)) true :=
  @advanceFive (row 1) 35 digit1_through35 rfl rfl rfl rfl rfl

private theorem digit1_through45 : Eq (allBelow 45 (row 1)) true :=
  @advanceFive (row 1) 40 digit1_through40 rfl rfl rfl rfl rfl

private theorem digit1_through50 : Eq (allBelow 50 (row 1)) true :=
  @advanceFive (row 1) 45 digit1_through45 rfl rfl rfl rfl rfl

private theorem digit1_through55 : Eq (allBelow 55 (row 1)) true :=
  @advanceFive (row 1) 50 digit1_through50 rfl rfl rfl rfl rfl

private theorem digit1_through60 : Eq (allBelow 60 (row 1)) true :=
  @advanceFive (row 1) 55 digit1_through55 rfl rfl rfl rfl rfl

private theorem digit1_through65 : Eq (allBelow 65 (row 1)) true :=
  @advanceFive (row 1) 60 digit1_through60 rfl rfl rfl rfl rfl

private theorem digit1_through70 : Eq (allBelow 70 (row 1)) true :=
  @advanceFive (row 1) 65 digit1_through65 rfl rfl rfl rfl rfl

private theorem digit1_through75 : Eq (allBelow 75 (row 1)) true :=
  @advanceFive (row 1) 70 digit1_through70 rfl rfl rfl rfl rfl

private theorem digit1_through80 : Eq (allBelow 80 (row 1)) true :=
  @advanceFive (row 1) 75 digit1_through75 rfl rfl rfl rfl rfl

private theorem digit1_through85 : Eq (allBelow 85 (row 1)) true :=
  @advanceFive (row 1) 80 digit1_through80 rfl rfl rfl rfl rfl

private theorem digit1_through90 : Eq (allBelow 90 (row 1)) true :=
  @advanceFive (row 1) 85 digit1_through85 rfl rfl rfl rfl rfl

private theorem digit1_through95 : Eq (allBelow 95 (row 1)) true :=
  @advanceFive (row 1) 90 digit1_through90 rfl rfl rfl rfl rfl

private theorem digit1_through100 : Eq (allBelow 100 (row 1)) true :=
  @advanceFive (row 1) 95 digit1_through95 rfl rfl rfl rfl rfl

private theorem digit1_through105 : Eq (allBelow 105 (row 1)) true :=
  @advanceFive (row 1) 100 digit1_through100 rfl rfl rfl rfl rfl

private theorem digit1_through110 : Eq (allBelow 110 (row 1)) true :=
  @advanceFive (row 1) 105 digit1_through105 rfl rfl rfl rfl rfl

private theorem digit1_through115 : Eq (allBelow 115 (row 1)) true :=
  @advanceFive (row 1) 110 digit1_through110 rfl rfl rfl rfl rfl

private theorem digit1_through120 : Eq (allBelow 120 (row 1)) true :=
  @advanceFive (row 1) 115 digit1_through115 rfl rfl rfl rfl rfl

theorem digit1Certificate : Eq (digit 1) true :=
  @advanceFive (row 1) 120 digit1_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit2_through5 : Eq (allBelow 5 (row 2)) true :=
  @advanceFive (row 2) 0 rfl rfl rfl rfl rfl rfl

private theorem digit2_through10 : Eq (allBelow 10 (row 2)) true :=
  @advanceFive (row 2) 5 digit2_through5 rfl rfl rfl rfl rfl

private theorem digit2_through15 : Eq (allBelow 15 (row 2)) true :=
  @advanceFive (row 2) 10 digit2_through10 rfl rfl rfl rfl rfl

private theorem digit2_through20 : Eq (allBelow 20 (row 2)) true :=
  @advanceFive (row 2) 15 digit2_through15 rfl rfl rfl rfl rfl

private theorem digit2_through25 : Eq (allBelow 25 (row 2)) true :=
  @advanceFive (row 2) 20 digit2_through20 rfl rfl rfl rfl rfl

private theorem digit2_through30 : Eq (allBelow 30 (row 2)) true :=
  @advanceFive (row 2) 25 digit2_through25 rfl rfl rfl rfl rfl

private theorem digit2_through35 : Eq (allBelow 35 (row 2)) true :=
  @advanceFive (row 2) 30 digit2_through30 rfl rfl rfl rfl rfl

private theorem digit2_through40 : Eq (allBelow 40 (row 2)) true :=
  @advanceFive (row 2) 35 digit2_through35 rfl rfl rfl rfl rfl

private theorem digit2_through45 : Eq (allBelow 45 (row 2)) true :=
  @advanceFive (row 2) 40 digit2_through40 rfl rfl rfl rfl rfl

private theorem digit2_through50 : Eq (allBelow 50 (row 2)) true :=
  @advanceFive (row 2) 45 digit2_through45 rfl rfl rfl rfl rfl

private theorem digit2_through55 : Eq (allBelow 55 (row 2)) true :=
  @advanceFive (row 2) 50 digit2_through50 rfl rfl rfl rfl rfl

private theorem digit2_through60 : Eq (allBelow 60 (row 2)) true :=
  @advanceFive (row 2) 55 digit2_through55 rfl rfl rfl rfl rfl

private theorem digit2_through65 : Eq (allBelow 65 (row 2)) true :=
  @advanceFive (row 2) 60 digit2_through60 rfl rfl rfl rfl rfl

private theorem digit2_through70 : Eq (allBelow 70 (row 2)) true :=
  @advanceFive (row 2) 65 digit2_through65 rfl rfl rfl rfl rfl

private theorem digit2_through75 : Eq (allBelow 75 (row 2)) true :=
  @advanceFive (row 2) 70 digit2_through70 rfl rfl rfl rfl rfl

private theorem digit2_through80 : Eq (allBelow 80 (row 2)) true :=
  @advanceFive (row 2) 75 digit2_through75 rfl rfl rfl rfl rfl

private theorem digit2_through85 : Eq (allBelow 85 (row 2)) true :=
  @advanceFive (row 2) 80 digit2_through80 rfl rfl rfl rfl rfl

private theorem digit2_through90 : Eq (allBelow 90 (row 2)) true :=
  @advanceFive (row 2) 85 digit2_through85 rfl rfl rfl rfl rfl

private theorem digit2_through95 : Eq (allBelow 95 (row 2)) true :=
  @advanceFive (row 2) 90 digit2_through90 rfl rfl rfl rfl rfl

private theorem digit2_through100 : Eq (allBelow 100 (row 2)) true :=
  @advanceFive (row 2) 95 digit2_through95 rfl rfl rfl rfl rfl

private theorem digit2_through105 : Eq (allBelow 105 (row 2)) true :=
  @advanceFive (row 2) 100 digit2_through100 rfl rfl rfl rfl rfl

private theorem digit2_through110 : Eq (allBelow 110 (row 2)) true :=
  @advanceFive (row 2) 105 digit2_through105 rfl rfl rfl rfl rfl

private theorem digit2_through115 : Eq (allBelow 115 (row 2)) true :=
  @advanceFive (row 2) 110 digit2_through110 rfl rfl rfl rfl rfl

private theorem digit2_through120 : Eq (allBelow 120 (row 2)) true :=
  @advanceFive (row 2) 115 digit2_through115 rfl rfl rfl rfl rfl

theorem digit2Certificate : Eq (digit 2) true :=
  @advanceFive (row 2) 120 digit2_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit3_through5 : Eq (allBelow 5 (row 3)) true :=
  @advanceFive (row 3) 0 rfl rfl rfl rfl rfl rfl

private theorem digit3_through10 : Eq (allBelow 10 (row 3)) true :=
  @advanceFive (row 3) 5 digit3_through5 rfl rfl rfl rfl rfl

private theorem digit3_through15 : Eq (allBelow 15 (row 3)) true :=
  @advanceFive (row 3) 10 digit3_through10 rfl rfl rfl rfl rfl

private theorem digit3_through20 : Eq (allBelow 20 (row 3)) true :=
  @advanceFive (row 3) 15 digit3_through15 rfl rfl rfl rfl rfl

private theorem digit3_through25 : Eq (allBelow 25 (row 3)) true :=
  @advanceFive (row 3) 20 digit3_through20 rfl rfl rfl rfl rfl

private theorem digit3_through30 : Eq (allBelow 30 (row 3)) true :=
  @advanceFive (row 3) 25 digit3_through25 rfl rfl rfl rfl rfl

private theorem digit3_through35 : Eq (allBelow 35 (row 3)) true :=
  @advanceFive (row 3) 30 digit3_through30 rfl rfl rfl rfl rfl

private theorem digit3_through40 : Eq (allBelow 40 (row 3)) true :=
  @advanceFive (row 3) 35 digit3_through35 rfl rfl rfl rfl rfl

private theorem digit3_through45 : Eq (allBelow 45 (row 3)) true :=
  @advanceFive (row 3) 40 digit3_through40 rfl rfl rfl rfl rfl

private theorem digit3_through50 : Eq (allBelow 50 (row 3)) true :=
  @advanceFive (row 3) 45 digit3_through45 rfl rfl rfl rfl rfl

private theorem digit3_through55 : Eq (allBelow 55 (row 3)) true :=
  @advanceFive (row 3) 50 digit3_through50 rfl rfl rfl rfl rfl

private theorem digit3_through60 : Eq (allBelow 60 (row 3)) true :=
  @advanceFive (row 3) 55 digit3_through55 rfl rfl rfl rfl rfl

private theorem digit3_through65 : Eq (allBelow 65 (row 3)) true :=
  @advanceFive (row 3) 60 digit3_through60 rfl rfl rfl rfl rfl

private theorem digit3_through70 : Eq (allBelow 70 (row 3)) true :=
  @advanceFive (row 3) 65 digit3_through65 rfl rfl rfl rfl rfl

private theorem digit3_through75 : Eq (allBelow 75 (row 3)) true :=
  @advanceFive (row 3) 70 digit3_through70 rfl rfl rfl rfl rfl

private theorem digit3_through80 : Eq (allBelow 80 (row 3)) true :=
  @advanceFive (row 3) 75 digit3_through75 rfl rfl rfl rfl rfl

private theorem digit3_through85 : Eq (allBelow 85 (row 3)) true :=
  @advanceFive (row 3) 80 digit3_through80 rfl rfl rfl rfl rfl

private theorem digit3_through90 : Eq (allBelow 90 (row 3)) true :=
  @advanceFive (row 3) 85 digit3_through85 rfl rfl rfl rfl rfl

private theorem digit3_through95 : Eq (allBelow 95 (row 3)) true :=
  @advanceFive (row 3) 90 digit3_through90 rfl rfl rfl rfl rfl

private theorem digit3_through100 : Eq (allBelow 100 (row 3)) true :=
  @advanceFive (row 3) 95 digit3_through95 rfl rfl rfl rfl rfl

private theorem digit3_through105 : Eq (allBelow 105 (row 3)) true :=
  @advanceFive (row 3) 100 digit3_through100 rfl rfl rfl rfl rfl

private theorem digit3_through110 : Eq (allBelow 110 (row 3)) true :=
  @advanceFive (row 3) 105 digit3_through105 rfl rfl rfl rfl rfl

private theorem digit3_through115 : Eq (allBelow 115 (row 3)) true :=
  @advanceFive (row 3) 110 digit3_through110 rfl rfl rfl rfl rfl

private theorem digit3_through120 : Eq (allBelow 120 (row 3)) true :=
  @advanceFive (row 3) 115 digit3_through115 rfl rfl rfl rfl rfl

theorem digit3Certificate : Eq (digit 3) true :=
  @advanceFive (row 3) 120 digit3_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit4_through5 : Eq (allBelow 5 (row 4)) true :=
  @advanceFive (row 4) 0 rfl rfl rfl rfl rfl rfl

private theorem digit4_through10 : Eq (allBelow 10 (row 4)) true :=
  @advanceFive (row 4) 5 digit4_through5 rfl rfl rfl rfl rfl

private theorem digit4_through15 : Eq (allBelow 15 (row 4)) true :=
  @advanceFive (row 4) 10 digit4_through10 rfl rfl rfl rfl rfl

private theorem digit4_through20 : Eq (allBelow 20 (row 4)) true :=
  @advanceFive (row 4) 15 digit4_through15 rfl rfl rfl rfl rfl

private theorem digit4_through25 : Eq (allBelow 25 (row 4)) true :=
  @advanceFive (row 4) 20 digit4_through20 rfl rfl rfl rfl rfl

private theorem digit4_through30 : Eq (allBelow 30 (row 4)) true :=
  @advanceFive (row 4) 25 digit4_through25 rfl rfl rfl rfl rfl

private theorem digit4_through35 : Eq (allBelow 35 (row 4)) true :=
  @advanceFive (row 4) 30 digit4_through30 rfl rfl rfl rfl rfl

private theorem digit4_through40 : Eq (allBelow 40 (row 4)) true :=
  @advanceFive (row 4) 35 digit4_through35 rfl rfl rfl rfl rfl

private theorem digit4_through45 : Eq (allBelow 45 (row 4)) true :=
  @advanceFive (row 4) 40 digit4_through40 rfl rfl rfl rfl rfl

private theorem digit4_through50 : Eq (allBelow 50 (row 4)) true :=
  @advanceFive (row 4) 45 digit4_through45 rfl rfl rfl rfl rfl

private theorem digit4_through55 : Eq (allBelow 55 (row 4)) true :=
  @advanceFive (row 4) 50 digit4_through50 rfl rfl rfl rfl rfl

private theorem digit4_through60 : Eq (allBelow 60 (row 4)) true :=
  @advanceFive (row 4) 55 digit4_through55 rfl rfl rfl rfl rfl

private theorem digit4_through65 : Eq (allBelow 65 (row 4)) true :=
  @advanceFive (row 4) 60 digit4_through60 rfl rfl rfl rfl rfl

private theorem digit4_through70 : Eq (allBelow 70 (row 4)) true :=
  @advanceFive (row 4) 65 digit4_through65 rfl rfl rfl rfl rfl

private theorem digit4_through75 : Eq (allBelow 75 (row 4)) true :=
  @advanceFive (row 4) 70 digit4_through70 rfl rfl rfl rfl rfl

private theorem digit4_through80 : Eq (allBelow 80 (row 4)) true :=
  @advanceFive (row 4) 75 digit4_through75 rfl rfl rfl rfl rfl

private theorem digit4_through85 : Eq (allBelow 85 (row 4)) true :=
  @advanceFive (row 4) 80 digit4_through80 rfl rfl rfl rfl rfl

private theorem digit4_through90 : Eq (allBelow 90 (row 4)) true :=
  @advanceFive (row 4) 85 digit4_through85 rfl rfl rfl rfl rfl

private theorem digit4_through95 : Eq (allBelow 95 (row 4)) true :=
  @advanceFive (row 4) 90 digit4_through90 rfl rfl rfl rfl rfl

private theorem digit4_through100 : Eq (allBelow 100 (row 4)) true :=
  @advanceFive (row 4) 95 digit4_through95 rfl rfl rfl rfl rfl

private theorem digit4_through105 : Eq (allBelow 105 (row 4)) true :=
  @advanceFive (row 4) 100 digit4_through100 rfl rfl rfl rfl rfl

private theorem digit4_through110 : Eq (allBelow 110 (row 4)) true :=
  @advanceFive (row 4) 105 digit4_through105 rfl rfl rfl rfl rfl

private theorem digit4_through115 : Eq (allBelow 115 (row 4)) true :=
  @advanceFive (row 4) 110 digit4_through110 rfl rfl rfl rfl rfl

private theorem digit4_through120 : Eq (allBelow 120 (row 4)) true :=
  @advanceFive (row 4) 115 digit4_through115 rfl rfl rfl rfl rfl

theorem digit4Certificate : Eq (digit 4) true :=
  @advanceFive (row 4) 120 digit4_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit5_through5 : Eq (allBelow 5 (row 5)) true :=
  @advanceFive (row 5) 0 rfl rfl rfl rfl rfl rfl

private theorem digit5_through10 : Eq (allBelow 10 (row 5)) true :=
  @advanceFive (row 5) 5 digit5_through5 rfl rfl rfl rfl rfl

private theorem digit5_through15 : Eq (allBelow 15 (row 5)) true :=
  @advanceFive (row 5) 10 digit5_through10 rfl rfl rfl rfl rfl

private theorem digit5_through20 : Eq (allBelow 20 (row 5)) true :=
  @advanceFive (row 5) 15 digit5_through15 rfl rfl rfl rfl rfl

private theorem digit5_through25 : Eq (allBelow 25 (row 5)) true :=
  @advanceFive (row 5) 20 digit5_through20 rfl rfl rfl rfl rfl

private theorem digit5_through30 : Eq (allBelow 30 (row 5)) true :=
  @advanceFive (row 5) 25 digit5_through25 rfl rfl rfl rfl rfl

private theorem digit5_through35 : Eq (allBelow 35 (row 5)) true :=
  @advanceFive (row 5) 30 digit5_through30 rfl rfl rfl rfl rfl

private theorem digit5_through40 : Eq (allBelow 40 (row 5)) true :=
  @advanceFive (row 5) 35 digit5_through35 rfl rfl rfl rfl rfl

private theorem digit5_through45 : Eq (allBelow 45 (row 5)) true :=
  @advanceFive (row 5) 40 digit5_through40 rfl rfl rfl rfl rfl

private theorem digit5_through50 : Eq (allBelow 50 (row 5)) true :=
  @advanceFive (row 5) 45 digit5_through45 rfl rfl rfl rfl rfl

private theorem digit5_through55 : Eq (allBelow 55 (row 5)) true :=
  @advanceFive (row 5) 50 digit5_through50 rfl rfl rfl rfl rfl

private theorem digit5_through60 : Eq (allBelow 60 (row 5)) true :=
  @advanceFive (row 5) 55 digit5_through55 rfl rfl rfl rfl rfl

private theorem digit5_through65 : Eq (allBelow 65 (row 5)) true :=
  @advanceFive (row 5) 60 digit5_through60 rfl rfl rfl rfl rfl

private theorem digit5_through70 : Eq (allBelow 70 (row 5)) true :=
  @advanceFive (row 5) 65 digit5_through65 rfl rfl rfl rfl rfl

private theorem digit5_through75 : Eq (allBelow 75 (row 5)) true :=
  @advanceFive (row 5) 70 digit5_through70 rfl rfl rfl rfl rfl

private theorem digit5_through80 : Eq (allBelow 80 (row 5)) true :=
  @advanceFive (row 5) 75 digit5_through75 rfl rfl rfl rfl rfl

private theorem digit5_through85 : Eq (allBelow 85 (row 5)) true :=
  @advanceFive (row 5) 80 digit5_through80 rfl rfl rfl rfl rfl

private theorem digit5_through90 : Eq (allBelow 90 (row 5)) true :=
  @advanceFive (row 5) 85 digit5_through85 rfl rfl rfl rfl rfl

private theorem digit5_through95 : Eq (allBelow 95 (row 5)) true :=
  @advanceFive (row 5) 90 digit5_through90 rfl rfl rfl rfl rfl

private theorem digit5_through100 : Eq (allBelow 100 (row 5)) true :=
  @advanceFive (row 5) 95 digit5_through95 rfl rfl rfl rfl rfl

private theorem digit5_through105 : Eq (allBelow 105 (row 5)) true :=
  @advanceFive (row 5) 100 digit5_through100 rfl rfl rfl rfl rfl

private theorem digit5_through110 : Eq (allBelow 110 (row 5)) true :=
  @advanceFive (row 5) 105 digit5_through105 rfl rfl rfl rfl rfl

private theorem digit5_through115 : Eq (allBelow 115 (row 5)) true :=
  @advanceFive (row 5) 110 digit5_through110 rfl rfl rfl rfl rfl

private theorem digit5_through120 : Eq (allBelow 120 (row 5)) true :=
  @advanceFive (row 5) 115 digit5_through115 rfl rfl rfl rfl rfl

theorem digit5Certificate : Eq (digit 5) true :=
  @advanceFive (row 5) 120 digit5_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit6_through5 : Eq (allBelow 5 (row 6)) true :=
  @advanceFive (row 6) 0 rfl rfl rfl rfl rfl rfl

private theorem digit6_through10 : Eq (allBelow 10 (row 6)) true :=
  @advanceFive (row 6) 5 digit6_through5 rfl rfl rfl rfl rfl

private theorem digit6_through15 : Eq (allBelow 15 (row 6)) true :=
  @advanceFive (row 6) 10 digit6_through10 rfl rfl rfl rfl rfl

private theorem digit6_through20 : Eq (allBelow 20 (row 6)) true :=
  @advanceFive (row 6) 15 digit6_through15 rfl rfl rfl rfl rfl

private theorem digit6_through25 : Eq (allBelow 25 (row 6)) true :=
  @advanceFive (row 6) 20 digit6_through20 rfl rfl rfl rfl rfl

private theorem digit6_through30 : Eq (allBelow 30 (row 6)) true :=
  @advanceFive (row 6) 25 digit6_through25 rfl rfl rfl rfl rfl

private theorem digit6_through35 : Eq (allBelow 35 (row 6)) true :=
  @advanceFive (row 6) 30 digit6_through30 rfl rfl rfl rfl rfl

private theorem digit6_through40 : Eq (allBelow 40 (row 6)) true :=
  @advanceFive (row 6) 35 digit6_through35 rfl rfl rfl rfl rfl

private theorem digit6_through45 : Eq (allBelow 45 (row 6)) true :=
  @advanceFive (row 6) 40 digit6_through40 rfl rfl rfl rfl rfl

private theorem digit6_through50 : Eq (allBelow 50 (row 6)) true :=
  @advanceFive (row 6) 45 digit6_through45 rfl rfl rfl rfl rfl

private theorem digit6_through55 : Eq (allBelow 55 (row 6)) true :=
  @advanceFive (row 6) 50 digit6_through50 rfl rfl rfl rfl rfl

private theorem digit6_through60 : Eq (allBelow 60 (row 6)) true :=
  @advanceFive (row 6) 55 digit6_through55 rfl rfl rfl rfl rfl

private theorem digit6_through65 : Eq (allBelow 65 (row 6)) true :=
  @advanceFive (row 6) 60 digit6_through60 rfl rfl rfl rfl rfl

private theorem digit6_through70 : Eq (allBelow 70 (row 6)) true :=
  @advanceFive (row 6) 65 digit6_through65 rfl rfl rfl rfl rfl

private theorem digit6_through75 : Eq (allBelow 75 (row 6)) true :=
  @advanceFive (row 6) 70 digit6_through70 rfl rfl rfl rfl rfl

private theorem digit6_through80 : Eq (allBelow 80 (row 6)) true :=
  @advanceFive (row 6) 75 digit6_through75 rfl rfl rfl rfl rfl

private theorem digit6_through85 : Eq (allBelow 85 (row 6)) true :=
  @advanceFive (row 6) 80 digit6_through80 rfl rfl rfl rfl rfl

private theorem digit6_through90 : Eq (allBelow 90 (row 6)) true :=
  @advanceFive (row 6) 85 digit6_through85 rfl rfl rfl rfl rfl

private theorem digit6_through95 : Eq (allBelow 95 (row 6)) true :=
  @advanceFive (row 6) 90 digit6_through90 rfl rfl rfl rfl rfl

private theorem digit6_through100 : Eq (allBelow 100 (row 6)) true :=
  @advanceFive (row 6) 95 digit6_through95 rfl rfl rfl rfl rfl

private theorem digit6_through105 : Eq (allBelow 105 (row 6)) true :=
  @advanceFive (row 6) 100 digit6_through100 rfl rfl rfl rfl rfl

private theorem digit6_through110 : Eq (allBelow 110 (row 6)) true :=
  @advanceFive (row 6) 105 digit6_through105 rfl rfl rfl rfl rfl

private theorem digit6_through115 : Eq (allBelow 115 (row 6)) true :=
  @advanceFive (row 6) 110 digit6_through110 rfl rfl rfl rfl rfl

private theorem digit6_through120 : Eq (allBelow 120 (row 6)) true :=
  @advanceFive (row 6) 115 digit6_through115 rfl rfl rfl rfl rfl

theorem digit6Certificate : Eq (digit 6) true :=
  @advanceFive (row 6) 120 digit6_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit7_through5 : Eq (allBelow 5 (row 7)) true :=
  @advanceFive (row 7) 0 rfl rfl rfl rfl rfl rfl

private theorem digit7_through10 : Eq (allBelow 10 (row 7)) true :=
  @advanceFive (row 7) 5 digit7_through5 rfl rfl rfl rfl rfl

private theorem digit7_through15 : Eq (allBelow 15 (row 7)) true :=
  @advanceFive (row 7) 10 digit7_through10 rfl rfl rfl rfl rfl

private theorem digit7_through20 : Eq (allBelow 20 (row 7)) true :=
  @advanceFive (row 7) 15 digit7_through15 rfl rfl rfl rfl rfl

private theorem digit7_through25 : Eq (allBelow 25 (row 7)) true :=
  @advanceFive (row 7) 20 digit7_through20 rfl rfl rfl rfl rfl

private theorem digit7_through30 : Eq (allBelow 30 (row 7)) true :=
  @advanceFive (row 7) 25 digit7_through25 rfl rfl rfl rfl rfl

private theorem digit7_through35 : Eq (allBelow 35 (row 7)) true :=
  @advanceFive (row 7) 30 digit7_through30 rfl rfl rfl rfl rfl

private theorem digit7_through40 : Eq (allBelow 40 (row 7)) true :=
  @advanceFive (row 7) 35 digit7_through35 rfl rfl rfl rfl rfl

private theorem digit7_through45 : Eq (allBelow 45 (row 7)) true :=
  @advanceFive (row 7) 40 digit7_through40 rfl rfl rfl rfl rfl

private theorem digit7_through50 : Eq (allBelow 50 (row 7)) true :=
  @advanceFive (row 7) 45 digit7_through45 rfl rfl rfl rfl rfl

private theorem digit7_through55 : Eq (allBelow 55 (row 7)) true :=
  @advanceFive (row 7) 50 digit7_through50 rfl rfl rfl rfl rfl

private theorem digit7_through60 : Eq (allBelow 60 (row 7)) true :=
  @advanceFive (row 7) 55 digit7_through55 rfl rfl rfl rfl rfl

private theorem digit7_through65 : Eq (allBelow 65 (row 7)) true :=
  @advanceFive (row 7) 60 digit7_through60 rfl rfl rfl rfl rfl

private theorem digit7_through70 : Eq (allBelow 70 (row 7)) true :=
  @advanceFive (row 7) 65 digit7_through65 rfl rfl rfl rfl rfl

private theorem digit7_through75 : Eq (allBelow 75 (row 7)) true :=
  @advanceFive (row 7) 70 digit7_through70 rfl rfl rfl rfl rfl

private theorem digit7_through80 : Eq (allBelow 80 (row 7)) true :=
  @advanceFive (row 7) 75 digit7_through75 rfl rfl rfl rfl rfl

private theorem digit7_through85 : Eq (allBelow 85 (row 7)) true :=
  @advanceFive (row 7) 80 digit7_through80 rfl rfl rfl rfl rfl

private theorem digit7_through90 : Eq (allBelow 90 (row 7)) true :=
  @advanceFive (row 7) 85 digit7_through85 rfl rfl rfl rfl rfl

private theorem digit7_through95 : Eq (allBelow 95 (row 7)) true :=
  @advanceFive (row 7) 90 digit7_through90 rfl rfl rfl rfl rfl

private theorem digit7_through100 : Eq (allBelow 100 (row 7)) true :=
  @advanceFive (row 7) 95 digit7_through95 rfl rfl rfl rfl rfl

private theorem digit7_through105 : Eq (allBelow 105 (row 7)) true :=
  @advanceFive (row 7) 100 digit7_through100 rfl rfl rfl rfl rfl

private theorem digit7_through110 : Eq (allBelow 110 (row 7)) true :=
  @advanceFive (row 7) 105 digit7_through105 rfl rfl rfl rfl rfl

private theorem digit7_through115 : Eq (allBelow 115 (row 7)) true :=
  @advanceFive (row 7) 110 digit7_through110 rfl rfl rfl rfl rfl

private theorem digit7_through120 : Eq (allBelow 120 (row 7)) true :=
  @advanceFive (row 7) 115 digit7_through115 rfl rfl rfl rfl rfl

theorem digit7Certificate : Eq (digit 7) true :=
  @advanceFive (row 7) 120 digit7_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit8_through5 : Eq (allBelow 5 (row 8)) true :=
  @advanceFive (row 8) 0 rfl rfl rfl rfl rfl rfl

private theorem digit8_through10 : Eq (allBelow 10 (row 8)) true :=
  @advanceFive (row 8) 5 digit8_through5 rfl rfl rfl rfl rfl

private theorem digit8_through15 : Eq (allBelow 15 (row 8)) true :=
  @advanceFive (row 8) 10 digit8_through10 rfl rfl rfl rfl rfl

private theorem digit8_through20 : Eq (allBelow 20 (row 8)) true :=
  @advanceFive (row 8) 15 digit8_through15 rfl rfl rfl rfl rfl

private theorem digit8_through25 : Eq (allBelow 25 (row 8)) true :=
  @advanceFive (row 8) 20 digit8_through20 rfl rfl rfl rfl rfl

private theorem digit8_through30 : Eq (allBelow 30 (row 8)) true :=
  @advanceFive (row 8) 25 digit8_through25 rfl rfl rfl rfl rfl

private theorem digit8_through35 : Eq (allBelow 35 (row 8)) true :=
  @advanceFive (row 8) 30 digit8_through30 rfl rfl rfl rfl rfl

private theorem digit8_through40 : Eq (allBelow 40 (row 8)) true :=
  @advanceFive (row 8) 35 digit8_through35 rfl rfl rfl rfl rfl

private theorem digit8_through45 : Eq (allBelow 45 (row 8)) true :=
  @advanceFive (row 8) 40 digit8_through40 rfl rfl rfl rfl rfl

private theorem digit8_through50 : Eq (allBelow 50 (row 8)) true :=
  @advanceFive (row 8) 45 digit8_through45 rfl rfl rfl rfl rfl

private theorem digit8_through55 : Eq (allBelow 55 (row 8)) true :=
  @advanceFive (row 8) 50 digit8_through50 rfl rfl rfl rfl rfl

private theorem digit8_through60 : Eq (allBelow 60 (row 8)) true :=
  @advanceFive (row 8) 55 digit8_through55 rfl rfl rfl rfl rfl

private theorem digit8_through65 : Eq (allBelow 65 (row 8)) true :=
  @advanceFive (row 8) 60 digit8_through60 rfl rfl rfl rfl rfl

private theorem digit8_through70 : Eq (allBelow 70 (row 8)) true :=
  @advanceFive (row 8) 65 digit8_through65 rfl rfl rfl rfl rfl

private theorem digit8_through75 : Eq (allBelow 75 (row 8)) true :=
  @advanceFive (row 8) 70 digit8_through70 rfl rfl rfl rfl rfl

private theorem digit8_through80 : Eq (allBelow 80 (row 8)) true :=
  @advanceFive (row 8) 75 digit8_through75 rfl rfl rfl rfl rfl

private theorem digit8_through85 : Eq (allBelow 85 (row 8)) true :=
  @advanceFive (row 8) 80 digit8_through80 rfl rfl rfl rfl rfl

private theorem digit8_through90 : Eq (allBelow 90 (row 8)) true :=
  @advanceFive (row 8) 85 digit8_through85 rfl rfl rfl rfl rfl

private theorem digit8_through95 : Eq (allBelow 95 (row 8)) true :=
  @advanceFive (row 8) 90 digit8_through90 rfl rfl rfl rfl rfl

private theorem digit8_through100 : Eq (allBelow 100 (row 8)) true :=
  @advanceFive (row 8) 95 digit8_through95 rfl rfl rfl rfl rfl

private theorem digit8_through105 : Eq (allBelow 105 (row 8)) true :=
  @advanceFive (row 8) 100 digit8_through100 rfl rfl rfl rfl rfl

private theorem digit8_through110 : Eq (allBelow 110 (row 8)) true :=
  @advanceFive (row 8) 105 digit8_through105 rfl rfl rfl rfl rfl

private theorem digit8_through115 : Eq (allBelow 115 (row 8)) true :=
  @advanceFive (row 8) 110 digit8_through110 rfl rfl rfl rfl rfl

private theorem digit8_through120 : Eq (allBelow 120 (row 8)) true :=
  @advanceFive (row 8) 115 digit8_through115 rfl rfl rfl rfl rfl

theorem digit8Certificate : Eq (digit 8) true :=
  @advanceFive (row 8) 120 digit8_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem digit9_through5 : Eq (allBelow 5 (row 9)) true :=
  @advanceFive (row 9) 0 rfl rfl rfl rfl rfl rfl

private theorem digit9_through10 : Eq (allBelow 10 (row 9)) true :=
  @advanceFive (row 9) 5 digit9_through5 rfl rfl rfl rfl rfl

private theorem digit9_through15 : Eq (allBelow 15 (row 9)) true :=
  @advanceFive (row 9) 10 digit9_through10 rfl rfl rfl rfl rfl

private theorem digit9_through20 : Eq (allBelow 20 (row 9)) true :=
  @advanceFive (row 9) 15 digit9_through15 rfl rfl rfl rfl rfl

private theorem digit9_through25 : Eq (allBelow 25 (row 9)) true :=
  @advanceFive (row 9) 20 digit9_through20 rfl rfl rfl rfl rfl

private theorem digit9_through30 : Eq (allBelow 30 (row 9)) true :=
  @advanceFive (row 9) 25 digit9_through25 rfl rfl rfl rfl rfl

private theorem digit9_through35 : Eq (allBelow 35 (row 9)) true :=
  @advanceFive (row 9) 30 digit9_through30 rfl rfl rfl rfl rfl

private theorem digit9_through40 : Eq (allBelow 40 (row 9)) true :=
  @advanceFive (row 9) 35 digit9_through35 rfl rfl rfl rfl rfl

private theorem digit9_through45 : Eq (allBelow 45 (row 9)) true :=
  @advanceFive (row 9) 40 digit9_through40 rfl rfl rfl rfl rfl

private theorem digit9_through50 : Eq (allBelow 50 (row 9)) true :=
  @advanceFive (row 9) 45 digit9_through45 rfl rfl rfl rfl rfl

private theorem digit9_through55 : Eq (allBelow 55 (row 9)) true :=
  @advanceFive (row 9) 50 digit9_through50 rfl rfl rfl rfl rfl

private theorem digit9_through60 : Eq (allBelow 60 (row 9)) true :=
  @advanceFive (row 9) 55 digit9_through55 rfl rfl rfl rfl rfl

private theorem digit9_through65 : Eq (allBelow 65 (row 9)) true :=
  @advanceFive (row 9) 60 digit9_through60 rfl rfl rfl rfl rfl

private theorem digit9_through70 : Eq (allBelow 70 (row 9)) true :=
  @advanceFive (row 9) 65 digit9_through65 rfl rfl rfl rfl rfl

private theorem digit9_through75 : Eq (allBelow 75 (row 9)) true :=
  @advanceFive (row 9) 70 digit9_through70 rfl rfl rfl rfl rfl

private theorem digit9_through80 : Eq (allBelow 80 (row 9)) true :=
  @advanceFive (row 9) 75 digit9_through75 rfl rfl rfl rfl rfl

private theorem digit9_through85 : Eq (allBelow 85 (row 9)) true :=
  @advanceFive (row 9) 80 digit9_through80 rfl rfl rfl rfl rfl

private theorem digit9_through90 : Eq (allBelow 90 (row 9)) true :=
  @advanceFive (row 9) 85 digit9_through85 rfl rfl rfl rfl rfl

private theorem digit9_through95 : Eq (allBelow 95 (row 9)) true :=
  @advanceFive (row 9) 90 digit9_through90 rfl rfl rfl rfl rfl

private theorem digit9_through100 : Eq (allBelow 100 (row 9)) true :=
  @advanceFive (row 9) 95 digit9_through95 rfl rfl rfl rfl rfl

private theorem digit9_through105 : Eq (allBelow 105 (row 9)) true :=
  @advanceFive (row 9) 100 digit9_through100 rfl rfl rfl rfl rfl

private theorem digit9_through110 : Eq (allBelow 110 (row 9)) true :=
  @advanceFive (row 9) 105 digit9_through105 rfl rfl rfl rfl rfl

private theorem digit9_through115 : Eq (allBelow 115 (row 9)) true :=
  @advanceFive (row 9) 110 digit9_through110 rfl rfl rfl rfl rfl

private theorem digit9_through120 : Eq (allBelow 120 (row 9)) true :=
  @advanceFive (row 9) 115 digit9_through115 rfl rfl rfl rfl rfl

theorem digit9Certificate : Eq (digit 9) true :=
  @advanceFive (row 9) 120 digit9_through120 rfl rfl rfl rfl rfl

end A087597.Replica

namespace A087597.Replica
private theorem firstFive : Eq (allBelow 5 digit) true :=
  @advanceFive digit 0 rfl digit0Certificate digit1Certificate digit2Certificate digit3Certificate digit4Certificate
private theorem allTen : Eq (allBelow 10 digit) true :=
  @advanceFive digit 5 firstFive digit5Certificate digit6Certificate digit7Certificate digit8Certificate digit9Certificate
theorem exact_cap {d a : Nat} (hd : LT.lt d 10) (ha : LT.lt a 125) (b : Nat) : LE.le (multiplicity d a b) (cap d a b) :=
  global_from_table allTen hd ha b

private theorem capLimit (flag : Bool) : LE.le (@Bool.rec (fun _ => Nat) 4 5 flag) 5 :=
  match flag with
  | false => Nat.le_succ 4
  | true => Nat.le_refl 5

theorem unconditional {d a : Nat} (hd : LT.lt d 10) (ha : LT.lt a 125) (b : Nat) :
    LE.le (multiplicity d a b) 5 :=
  Nat.le_trans (exact_cap hd ha b) (capLimit (exceptional d a b))

end A087597.Replica

#print axioms A087597.Replica.exact_cap
#print axioms A087597.Replica.unconditional
#print axioms A087597.Replica.exact_first
#print axioms A087597.Replica.exact_second
