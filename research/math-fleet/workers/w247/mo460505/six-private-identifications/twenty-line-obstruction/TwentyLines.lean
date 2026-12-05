prelude
import Init.Core

namespace W247.TwentyLines

abbrev OneOf13 (z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : Prop :=
  z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3 ∨ z = a4 ∨ z = a5 ∨ z = a6 ∨ z = a7 ∨ z = a8 ∨ z = a9 ∨ z = a10 ∨ z = a11 ∨ z = a12

abbrev Increasing (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : Prop :=
  a0 < a1 ∧ a1 < a2 ∧ a2 < a3 ∧ a3 < a4 ∧ a4 < a5 ∧ a5 < a6 ∧ a6 < a7 ∧ a7 < a8 ∧ a8 < a9 ∧ a9 < a10 ∧ a10 < a11 ∧ a11 < a12

abbrev Contains13 (Q : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat) : Prop :=
  Q a0 ∧ Q a1 ∧ Q a2 ∧ Q a3 ∧ Q a4 ∧ Q a5 ∧ Q a6 ∧ Q a7 ∧ Q a8 ∧ Q a9 ∧ Q a10 ∧ Q a11 ∧ Q a12

/-- A set of at most thirteen natural-number labels has the following saturation property. -/
def AtMost13 (Q : Nat → Prop) : Prop :=
  ∀ (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Nat), Increasing a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 → Contains13 Q a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 →
    ∀ z, Q z → OneOf13 z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12

def LineClosed (line : Nat → Nat → Nat → Prop) (Q : Nat → Prop) : Prop :=
  ∀ ⦃a b c⦄, line a b c →
    (Q a → Q b → Q c) ∧ (Q a → Q c → Q b) ∧ (Q b → Q c → Q a)

structure Rows (line : Nat → Nat → Nat → Prop) : Prop where
  r0 : line 0 3 4
  r1 : line 0 17 18
  r2 : line 3 17 45
  r3 : line 4 17 63
  r4 : line 0 45 46
  r5 : line 0 63 64
  r6 : line 3 46 59
  r7 : line 0 59 60
  r8 : line 4 53 59
  r9 : line 0 53 54
  r10 : line 1 6 17
  r11 : line 1 11 13
  r12 : line 6 11 83
  r13 : line 6 13 101
  r14 : line 1 26 83
  r15 : line 17 83 123
  r16 : line 1 48 101
  r17 : line 27 83 101
  r18 : line 13 26 53
  r19 : line 1 80 123

def HasSmallPlane (line : Nat → Nat → Nat → Prop) (a b c : Nat) : Prop :=
  Exists (fun R : Nat → Prop => LineClosed line R ∧ AtMost13 R ∧ R a ∧ R b ∧ R c)

/-- Two concrete triples cannot both lie in planes of size at most thirteen
if the twenty listed lines and the line through 17 and 53 are present. -/
theorem excludesTwenty (line : Nat → Nat → Nat → Prop)
    (throughCommonPair : Exists (fun c => c ≠ 17 ∧ c ≠ 53 ∧ line 17 53 c))
    (firstPlane : HasSmallPlane line 0 3 17)
    (secondPlane : HasSmallPlane line 1 6 11)
    (rows : Rows line) : False := by
  let ⟨P, clP, sizeP, p0, p3, p17⟩ := firstPlane
  have p4 : P 4 := (clP rows.r0).1 p0 p3
  have p18 : P 18 := (clP rows.r1).1 p0 p17
  have p45 : P 45 := (clP rows.r2).1 p3 p17
  have p63 : P 63 := (clP rows.r3).1 p4 p17
  have p46 : P 46 := (clP rows.r4).1 p0 p45
  have p64 : P 64 := (clP rows.r5).1 p0 p63
  have p59 : P 59 := (clP rows.r6).1 p3 p46
  have p60 : P 60 := (clP rows.r7).1 p0 p59
  have p53 : P 53 := (clP rows.r8).2.1 p4 p59
  have p54 : P 54 := (clP rows.r9).1 p0 p53
  let ⟨Q, clQ, sizeQ, q1, q6, q11⟩ := secondPlane
  have q17 : Q 17 := (clQ rows.r10).1 q1 q6
  have q13 : Q 13 := (clQ rows.r11).1 q1 q11
  have q83 : Q 83 := (clQ rows.r12).1 q6 q11
  have q101 : Q 101 := (clQ rows.r13).1 q6 q13
  have q26 : Q 26 := (clQ rows.r14).2.1 q1 q83
  have q123 : Q 123 := (clQ rows.r15).1 q17 q83
  have q48 : Q 48 := (clQ rows.r16).2.1 q1 q101
  have q27 : Q 27 := (clQ rows.r17).2.2 q83 q101
  have q53 : Q 53 := (clQ rows.r18).1 q13 q26
  have q80 : Q 80 := (clQ rows.r19).2.1 q1 q123
  let ⟨z, hz17, hz53, hz⟩ := throughCommonPair
  have hp := sizeP 0 3 4 17 18 45 46 53 54 59 60 63 64 (by decide +kernel) ⟨p0, p3, p4, p17, p18, p45, p46, p53, p54, p59, p60, p63, p64⟩ z ((clP hz).1 p17 p53)
  have hq := sizeQ 1 6 11 13 17 26 27 48 53 80 83 101 123 (by decide +kernel) ⟨q1, q6, q11, q13, q17, q26, q27, q48, q53, q80, q83, q101, q123⟩ z ((clQ hz).1 q17 q53)
  exact Or.elim hp (fun (e : z = 0) => (by decide +kernel : ¬ (OneOf13 0 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h1 =>
    Or.elim h1 (fun (e : z = 3) => (by decide +kernel : ¬ (OneOf13 3 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h2 =>
    Or.elim h2 (fun (e : z = 4) => (by decide +kernel : ¬ (OneOf13 4 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h3 =>
    Or.elim h3 (fun e => hz17 e) (fun h4 =>
    Or.elim h4 (fun (e : z = 18) => (by decide +kernel : ¬ (OneOf13 18 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h5 =>
    Or.elim h5 (fun (e : z = 45) => (by decide +kernel : ¬ (OneOf13 45 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h6 =>
    Or.elim h6 (fun (e : z = 46) => (by decide +kernel : ¬ (OneOf13 46 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h7 =>
    Or.elim h7 (fun e => hz53 e) (fun h8 =>
    Or.elim h8 (fun (e : z = 54) => (by decide +kernel : ¬ (OneOf13 54 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h9 =>
    Or.elim h9 (fun (e : z = 59) => (by decide +kernel : ¬ (OneOf13 59 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h10 =>
    Or.elim h10 (fun (e : z = 60) => (by decide +kernel : ¬ (OneOf13 60 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h11 =>
    Or.elim h11 (fun (e : z = 63) => (by decide +kernel : ¬ (OneOf13 63 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) (fun h12 =>
    (fun (e : z = 64) => (by decide +kernel : ¬ (OneOf13 64 1 6 11 13 17 26 27 48 53 80 83 101 123)) (e ▸ hq)) h12))))))))))))

#print axioms excludesTwenty

end W247.TwentyLines
