import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-! Finite Erdős–Szekeres signotope lemma. The reduction is due to @paulogeyer.
The chain lemmas and colex index follow the public sibling proof in PR #177692.
This certificate proves the asymmetric branch with g 5 6 8 = false. -/

namespace OMA.E107Joined44W108
private abbrev P := Fin 16
private abbrev Table := P → P → P → Bool
private abbrev Clause := Nat × Nat

private def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
  (g a b c = g a b d ∧ g a b d = g a c d) ∨
  (g a b c = g a b d ∧ g a c d = g b c d) ∨
  (g a b d = g a c d ∧ g a c d = g b c d)

private def NoMono5 (g : Table) : Prop := ∀ a b c d e : P,
  a < b → b < c → c < d → d < e → ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true)

private def NoMono6 (g : Table) : Prop := ∀ a b c d e f : P,
  a < b → b < c → c < d → d < e → e < f →
  ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false)

private def NoJoined44 (g : Table) : Prop := ∀ a b c d e f : P,
  a < c → c < d → d < b → a < e → e < f → f < b →
  ¬ (g a c d = true ∧ g c d b = true ∧ g a e f = false ∧ g e f b = false)

private def NoJoined53 (g : Table) : Prop := ∀ a b x d e f : P,
  a < x → x < b → a < d → d < e → e < f → f < b →
  ¬ (g a x b = true ∧ g a d e = false ∧ g d e f = false ∧ g e f b = false)

private def Anchors (g : Table) : Prop :=
  g 6 7 8 = true ∧ g 6 7 9 = true ∧ g 6 8 9 = false ∧ g 7 8 9 = false ∧ g 4 5 6 = false ∧ g 9 10 11 = false ∧ g 5 6 8 = false
private inductive T8 where
  | z
  | l (a b c d e f g h : Nat)
  | n (a b c d e f g h : T8)

private def T8.get (t : T8) (sh i : Nat) : Nat :=
  match t with
  | .z => 0
  | .l a b c d e f g h =>
    match i &&& 7 with
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | _ => h
  | .n a b c d e f g h =>
    let sh' := sh - 3
    match (i >>> sh) &&& 7 with
    | 0 => a.get sh' i | 1 => b.get sh' i | 2 => c.get sh' i | 3 => d.get sh' i
    | 4 => e.get sh' i | 5 => f.get sh' i | 6 => g.get sh' i | _ => h.get sh' i

private def c3 : Nat → Nat
  | 3 => 1 | 4 => 4 | 5 => 10 | 6 => 20 | 7 => 35 | 8 => 56 | 9 => 84
  | 10 => 120 | 11 => 165 | 12 => 220 | 13 => 286 | 14 => 364 | 15 => 455 | _ => 0

private def c2 : Nat → Nat
  | 2 => 1 | 3 => 3 | 4 => 6 | 5 => 10 | 6 => 15 | 7 => 21 | 8 => 28
  | 9 => 36 | 10 => 45 | 11 => 55 | 12 => 66 | 13 => 78 | 14 => 91 | 15 => 105 | _ => 0

private def tri (a b c : Nat) : Nat := c3 c + c2 b + a

open T8 in
private def triPacked : T8 := (n (l 0x148048238138038128028018567467367267167067457357257157057347247147047237137037127027017456356256156056346246146046236136036126026016345245145045235135035125025015234134034124024014123023013012 0x14a04a23a13a03a12a02a01a789689589489389289189089679579479379279179079569469369269169069459359259159059349249149049239139039129029019678578478378278178078568468368268168068458358258158058348248 0x57b47b37b27b17b07b56b46b36b26b16b06b45b35b25b15b05b34b24b14b04b23b13b03b12b02b01b89a79a69a59a49a39a29a19a09a78a68a58a48a38a28a18a08a67a57a47a37a27a17a07a56a46a36a26a16a06a45a35a25a15a05a34a24a 0x78c68c58c48c38c28c18c08c67c57c47c37c27c17c07c56c46c36c26c16c06c45c35c25c15c05c34c24c14c04c23c13c03c12c02c01c9ab8ab7ab6ab5ab4ab3ab2ab1ab0ab89b79b69b59b49b39b29b19b09b78b68b58b48b38b28b18b08b67b 0x58d48d38d28d18d08d67d57d47d37d27d17d07d56d46d36d26d16d06d45d35d25d15d05d34d24d14d04d23d13d03d12d02d01dabc9bc8bc7bc6bc5bc4bc3bc2bc1bc0bc9ac8ac7ac6ac5ac4ac3ac2ac1ac0ac89c79c69c59c49c39c29c19c09c 0x46e36e26e16e06e45e35e25e15e05e34e24e14e04e23e13e03e12e02e01ebcdacd9cd8cd7cd6cd5cd4cd3cd2cd1cd0cdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bd9ad8ad7ad6ad5ad4ad3ad2ad1ad0ad89d79d69d59d49d39d29d19d09d78d68d 0x5de4de3de2de1de0debceace9ce8ce7ce6ce5ce4ce3ce2ce1ce0ceabe9be8be7be6be5be4be3be2be1be0be9ae8ae7ae6ae5ae4ae3ae2ae1ae0ae89e79e69e59e49e39e29e19e09e78e68e58e48e38e28e18e08e67e57e47e37e27e17e07e56e 0x1bf0bf9af8af7af6af5af4af3af2af1af0af89f79f69f59f49f39f29f19f09f78f68f58f48f38f28f18f08f67f57f47f37f27f17f07f56f46f36f26f16f06f45f35f25f15f05f34f24f14f04f23f13f03f12f02f01fcdebdeade9de8de7de6de) (l 0xdefcefbefaef9ef8ef7ef6ef5ef4ef3ef2ef1ef0efcdfbdfadf9df8df7df6df5df4df3df2df1df0dfbcfacf9cf8cf7cf6cf5cf4cf3cf2cf1cf0cfabf9bf8bf7bf6bf5bf4bf3bf2bf 0 0 0 0 0 0 0) z z z z z z)

private def triCoord (i : Nat) : Nat := (triPacked.get 3 (i >>> 6) >>> ((i &&& 63) * 12)) &&& 0xFFF
private def triA (i : Nat) : Nat := (triCoord i >>> 8) &&& 15
private def triB (i : Nat) : Nat := (triCoord i >>> 4) &&& 15
private def triC (i : Nat) : Nat := triCoord i &&& 15

private def val (g : Table) (i : Nat) : Bool :=
  g (Fin.ofNat 16 (triA i)) (Fin.ofNat 16 (triB i)) (Fin.ofNat 16 (triC i))

private theorem tri_roundtrip :
    ∀ a b c : Fin 16, a < b → b < c →
      triA (tri a.val b.val c.val) = a.val ∧
      triB (tri a.val b.val c.val) = b.val ∧
      triC (tri a.val b.val c.val) = c.val := by
  decide +kernel

private theorem triCoord_valid :
    ∀ i : Fin 560, triA i.val < triB i.val ∧ triB i.val < triC i.val ∧ triC i.val < 16 ∧
      tri (triA i.val) (triB i.val) (triC i.val) = i.val := by
  decide +kernel

@[simp] private theorem val_tri (g : Table) (a b c : P) (ab : a < b) (bc : b < c) :
    val g (tri a.val b.val c.val) = g a b c := by
  have h := tri_roundtrip a b c ab bc
  unfold val
  rw [h.1, h.2.1, h.2.2]
  simp

private def pt (i : Nat) : Nat := Nat.shiftLeft 1 i

@[simp] private theorem testBit_pt (i j : Nat) : (pt i).testBit j = decide (i = j) := by
  simp [pt, Nat.shiftLeft_eq, Nat.testBit_two_pow]

private theorem and_15_lt (x : Nat) : x &&& 15 < 16 := by
  have h : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  omega

private theorem bne_zero_iff {x : Nat} (h : (x != 0) = true) : x ≠ 0 := by simpa using h

private def Holds (v : Nat → Bool) (c : Clause) : Prop :=
  ∃ i, (c.1.testBit i = true ∧ v i = true) ∨ (c.2.testBit i = true ∧ v i = false)

private def Extends (v : Nat → Bool) (s : Clause) : Prop :=
  (∀ i, s.1.testBit i = true → v i = true) ∧ (∀ i, s.2.testBit i = true → v i = false)

private def OptOk (v : Nat → Bool) : Option Clause → Prop
  | none => False
  | some s => Extends v s

private def AppOk (v : Nat → Bool) : Option (Option Clause) → Prop
  | none => True
  | some none => False
  | some (some s) => Extends v s

private def bindOpt (o : Option Clause) (f : Clause → Option Clause) : Option Clause :=
  match o with | none => none | some s => f s

private theorem bindOpt_sound {v : Nat → Bool} {o : Option Clause} {f : Clause → Option Clause}
    (ho : OptOk v o) (hf : ∀ s, Extends v s → OptOk v (f s)) : OptOk v (bindOpt o f) := by
  cases o with | none => exact ho | some s => exact hf s ho

private def clearBits (a b : Nat) : Nat := a ^^^ (a &&& b)
private def rem (c s : Clause) : Clause := (clearBits c.1 s.2, clearBits c.2 s.1)

private theorem rem_sound {v : Nat → Bool} {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : Holds v (rem c s) := by
  rcases hc with ⟨i, ⟨hi, hv⟩ | ⟨hi, hv⟩⟩
  · have hnot : s.2.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.2 i h
    exact ⟨i, Or.inl ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩
  · have hnot : s.1.testBit i = false := Bool.eq_false_iff.mpr fun h => by simpa [hv] using hs.1 i h
    exact ⟨i, Or.inr ⟨by simp [rem, clearBits, Nat.testBit_xor, hi, hnot], hv⟩⟩

private theorem not_holds_empty (v : Nat → Bool) : ¬ Holds v (0, 0) := by simp [Holds]

private theorem exists_bit_of_and_ne_zero {a b : Nat} (h : a &&& b ≠ 0) :
    ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  by_contra! hall
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff]
  cases ha : a.testBit i
  · exact Or.inl rfl
  · exact Or.inr (Bool.eq_false_iff.mpr (hall i ha))

private theorem extends_disjoint {v : Nat → Bool} {s : Clause}
    (hs : Extends v s) (h : s.1 &&& s.2 ≠ 0) : False := by
  obtain ⟨i, h1, h2⟩ := exists_bit_of_and_ne_zero h
  have e1 := hs.1 i h1; have e2 := hs.2 i h2; rw [e1] at e2; exact Bool.noConfusion e2

private def bitIndex10 (x : Nat) : Nat :=
  let (x, r) := if x >>> 512 != 0 then (x >>> 512, 512) else (x, 0)
  let (x, r) := if x >>> 256 != 0 then (x >>> 256, r + 256) else (x, r)
  let (x, r) := if x >>> 128 != 0 then (x >>> 128, r + 128) else (x, r)
  let (x, r) := if x >>> 64 != 0 then (x >>> 64, r + 64) else (x, r)
  let (x, r) := if x >>> 32 != 0 then (x >>> 32, r + 32) else (x, r)
  let (x, r) := if x >>> 16 != 0 then (x >>> 16, r + 16) else (x, r)
  let (x, r) := if x >>> 8 != 0 then (x >>> 8, r + 8) else (x, r)
  let (x, r) := if x >>> 4 != 0 then (x >>> 4, r + 4) else (x, r)
  let (x, r) := if x >>> 2 != 0 then (x >>> 2, r + 2) else (x, r)
  if x >>> 1 != 0 then r + 1 else r

private theorem pos_unit {v : Nat → Bool} {i : Nat} (h : Holds v (pt i, 0)) : v i = true := by simpa [Holds] using h
private theorem neg_unit {v : Nat → Bool} {i : Nat} (h : Holds v (0, pt i)) : v i = false := by simpa [Holds] using h

private theorem extends_or_pos {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = true) : Extends v (s.1 ||| pt i, s.2) := by
  refine ⟨fun j hj => ?_, hs.2⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.1 j) (fun e => e ▸ hi)

private theorem extends_or_neg {v : Nat → Bool} {s : Clause} {i : Nat}
    (hs : Extends v s) (hi : v i = false) : Extends v (s.1, s.2 ||| pt i) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  simp only [Nat.testBit_or, testBit_pt, Bool.or_eq_true, decide_eq_true_eq] at hj
  exact hj.elim (hs.2 j) (fun e => e ▸ hi)

private theorem extends_or_neg_mask {v : Nat → Bool} {s : Clause} {m : Nat}
    (hs : Extends v s) (hm : ∀ j, m.testBit j = true → v j = false) :
    Extends v (s.1, s.2 ||| m) := by
  refine ⟨hs.1, fun j hj => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true] at hj
  exact hj.elim (hs.2 j) (hm j)

private def tautClause : Clause := (1, 1)
private theorem holds_taut (v : Nat → Bool) : Holds v tautClause := by
  cases h : v 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

private def rule (tag : Nat) (a b c d e f : P) : Clause :=
  match tag with
  | 0 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val b.val d.val), pt (tri a.val b.val c.val) ||| pt (tri a.val c.val d.val)) else tautClause
  | 1 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val b.val c.val) ||| pt (tri a.val c.val d.val), pt (tri a.val b.val d.val)) else tautClause
  | 2 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val b.val d.val), pt (tri a.val b.val c.val) ||| pt (tri b.val c.val d.val)) else tautClause
  | 3 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val b.val c.val) ||| pt (tri b.val c.val d.val), pt (tri a.val b.val d.val)) else tautClause
  | 4 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val c.val d.val), pt (tri a.val b.val c.val) ||| pt (tri b.val c.val d.val)) else tautClause
  | 5 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val b.val c.val) ||| pt (tri b.val c.val d.val), pt (tri a.val c.val d.val)) else tautClause
  | 6 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val c.val d.val), pt (tri a.val b.val d.val) ||| pt (tri b.val c.val d.val)) else tautClause
  | 7 => if a < b ∧ b < c ∧ c < d then (pt (tri a.val b.val d.val) ||| pt (tri b.val c.val d.val), pt (tri a.val c.val d.val)) else tautClause
  | 8 => if a < b ∧ b < c ∧ c < d ∧ d < e then (0, pt (tri a.val b.val c.val) ||| pt (tri b.val c.val d.val) ||| pt (tri c.val d.val e.val)) else tautClause
  | 9 => if a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f then (pt (tri a.val b.val c.val) ||| pt (tri b.val c.val d.val) ||| pt (tri c.val d.val e.val) ||| pt (tri d.val e.val f.val), 0) else tautClause
  | 10 => if a < c ∧ c < d ∧ d < b ∧ a < e ∧ e < f ∧ f < b then (pt (tri a.val e.val f.val) ||| pt (tri e.val f.val b.val), pt (tri a.val c.val d.val) ||| pt (tri c.val d.val b.val)) else tautClause
  | 11 => if a < c ∧ c < b ∧ a < d ∧ d < e ∧ e < f ∧ f < b then (pt (tri a.val d.val e.val) ||| pt (tri d.val e.val f.val) ||| pt (tri e.val f.val b.val), pt (tri a.val c.val b.val)) else tautClause
  | 12 => (pt (tri 6 7 8), 0)
  | 13 => (pt (tri 6 7 9), 0)
  | 14 => (0, pt (tri 6 8 9))
  | 15 => (0, pt (tri 7 8 9))
  | 16 => (0, pt (tri 4 5 6))
  | 17 => (0, pt (tri 9 10 11))
  | 18 => (0, pt (tri 5 6 8))
  | _ => tautClause

private theorem rule_sound (g : Table) (hp : Packet g) (hm5 : NoMono5 g) (hm6 : NoMono6 g)
    (hj44 : NoJoined44 g) (hj53 : NoJoined53 g) (ha : Anchors g)
    (tag : Nat) (a b c d e f : P) : Holds (val g) (rule tag a b c d e f) := by
  match tag with
  | 0 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b c = true := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g a b d = false := by
        rw [← val_tri g a b d (by omega) (by omega)]
        cases hv : val g (tri a.val b.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h2 : g a c d = true := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 1 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b c = false := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h1 : g a b d = true := by
        rw [← val_tri g a b d (by omega) (by omega)]
        cases hv : val g (tri a.val b.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h2 : g a c d = false := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 2 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b c = true := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g a b d = false := by
        rw [← val_tri g a b d (by omega) (by omega)]
        cases hv : val g (tri a.val b.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h2 : g b c d = true := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 3 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b c = false := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h1 : g a b d = true := by
        rw [← val_tri g a b d (by omega) (by omega)]
        cases hv : val g (tri a.val b.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h2 : g b c d = false := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 4 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b c = true := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g a c d = false := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h2 : g b c d = true := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 5 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b c = false := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h1 : g a c d = true := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h2 : g b c d = false := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 6 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b d = true := by
        rw [← val_tri g a b d (by omega) (by omega)]
        cases hv : val g (tri a.val b.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g a c d = false := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h2 : g b c d = true := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 7 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd⟩
      by_contra hh
      have h0 : g a b d = false := by
        rw [← val_tri g a b d (by omega) (by omega)]
        cases hv : val g (tri a.val b.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h1 : g a c d = true := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h2 : g b c d = false := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      rcases hp a b c d hab hbc hcd with hh|hh|hh <;> simp_all
    · exact holds_taut _
  | 8 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd, hde⟩
      by_contra hh
      have h0 : g a b c = true := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g b c d = true := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h2 : g c d e = true := by
        rw [← val_tri g c d e (by omega) (by omega)]
        cases hv : val g (tri c.val d.val e.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      exact hm5 a b c d e hab hbc hcd hde ⟨h0, h1, h2⟩
    · exact holds_taut _
  | 9 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hab, hbc, hcd, hde, hef⟩
      by_contra hh
      have h0 : g a b c = false := by
        rw [← val_tri g a b c (by omega) (by omega)]
        cases hv : val g (tri a.val b.val c.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h1 : g b c d = false := by
        rw [← val_tri g b c d (by omega) (by omega)]
        cases hv : val g (tri b.val c.val d.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h2 : g c d e = false := by
        rw [← val_tri g c d e (by omega) (by omega)]
        cases hv : val g (tri c.val d.val e.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h3 : g d e f = false := by
        rw [← val_tri g d e f (by omega) (by omega)]
        cases hv : val g (tri d.val e.val f.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      exact hm6 a b c d e f hab hbc hcd hde hef ⟨h0, h1, h2, h3⟩
    · exact holds_taut _
  | 10 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hac, hcd, hdb, hae, hef, hfb⟩
      by_contra hh
      have h0 : g a c d = true := by
        rw [← val_tri g a c d (by omega) (by omega)]
        cases hv : val g (tri a.val c.val d.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g c d b = true := by
        rw [← val_tri g c d b (by omega) (by omega)]
        cases hv : val g (tri c.val d.val b.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h2 : g a e f = false := by
        rw [← val_tri g a e f (by omega) (by omega)]
        cases hv : val g (tri a.val e.val f.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h3 : g e f b = false := by
        rw [← val_tri g e f b (by omega) (by omega)]
        cases hv : val g (tri e.val f.val b.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      exact hj44 a b c d e f hac hcd hdb hae hef hfb ⟨h0, h1, h2, h3⟩
    · exact holds_taut _
  | 11 =>
    simp only [rule]
    split
    · rename_i hs
      rcases hs with ⟨hac, hcb, had, hde, hef, hfb⟩
      by_contra hh
      have h0 : g a c b = true := by
        rw [← val_tri g a c b (by omega) (by omega)]
        cases hv : val g (tri a.val c.val b.val)
        · exact (hh ⟨_, Or.inr ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
        · rfl
      have h1 : g a d e = false := by
        rw [← val_tri g a d e (by omega) (by omega)]
        cases hv : val g (tri a.val d.val e.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h2 : g d e f = false := by
        rw [← val_tri g d e f (by omega) (by omega)]
        cases hv : val g (tri d.val e.val f.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      have h3 : g e f b = false := by
        rw [← val_tri g e f b (by omega) (by omega)]
        cases hv : val g (tri e.val f.val b.val)
        · rfl
        · exact (hh ⟨_, Or.inl ⟨by simp [Nat.testBit_or], hv⟩⟩).elim
      exact hj53 a b c d e f hac hcb had hde hef hfb ⟨h0, h1, h2, h3⟩
    · exact holds_taut _
  | 12 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 6 7 8 (by decide) (by decide)
    exact ⟨_, Or.inl ⟨by simp [rule], hv.trans h0⟩⟩
  | 13 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 6 7 9 (by decide) (by decide)
    exact ⟨_, Or.inl ⟨by simp [rule], hv.trans h1⟩⟩
  | 14 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 6 8 9 (by decide) (by decide)
    exact ⟨_, Or.inr ⟨by simp [rule], hv.trans h2⟩⟩
  | 15 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 7 8 9 (by decide) (by decide)
    exact ⟨_, Or.inr ⟨by simp [rule], hv.trans h3⟩⟩
  | 16 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 4 5 6 (by decide) (by decide)
    exact ⟨_, Or.inr ⟨by simp [rule], hv.trans h4⟩⟩
  | 17 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 9 10 11 (by decide) (by decide)
    exact ⟨_, Or.inr ⟨by simp [rule], hv.trans h5⟩⟩
  | 18 =>
    rcases ha with ⟨h0, h1, h2, h3, h4, h5, h6⟩
    have hv := val_tri g 5 6 8 (by decide) (by decide)
    exact ⟨_, Or.inr ⟨by simp [rule], hv.trans h6⟩⟩
  | _ + 19 => exact holds_taut _

private def decodeRule (w : Nat) : Clause :=
  rule (w >>> 24)
    (Fin.ofNat 16 (w >>> 20)) (Fin.ofNat 16 (w >>> 16)) (Fin.ofNat 16 (w >>> 12))
    (Fin.ofNat 16 (w >>> 8)) (Fin.ofNat 16 (w >>> 4)) (Fin.ofNat 16 w)

private def extendUnit (c s : Clause) : Option Clause :=
  let r := rem c s
  if r.1 = 0 ∧ r.2 = 0 then none
  else if r.2 = 0 ∧ r.1 = pt (bitIndex10 r.1) then some (s.1 ||| pt (bitIndex10 r.1), s.2)
  else if r.1 = 0 ∧ r.2 = pt (bitIndex10 r.2) then some (s.1, s.2 ||| pt (bitIndex10 r.2))
  else some s

private theorem extendUnit_sound (v : Nat → Bool) {c s : Clause}
    (hc : Holds v c) (hs : Extends v s) : OptOk v (extendUnit c s) := by
  have hr := rem_sound hc hs
  unfold extendUnit
  generalize he : rem c s = r at hr ⊢
  obtain ⟨p,n⟩ := r
  dsimp only
  split
  · rename_i h; obtain ⟨rfl,rfl⟩ := h
    exact not_holds_empty _ hr
  · split
    · rename_i h
      have heq : (p,n) = (pt (bitIndex10 p), 0) := Prod.ext h.2 h.1
      have hr' := (congrArg (Holds v) heq).mp hr
      exact extends_or_pos hs (pos_unit hr')
    · split
      · rename_i h
        have heq : (p,n) = (0, pt (bitIndex10 n)) := Prod.ext h.1 h.2
        have hr' := (congrArg (Holds v) heq).mp hr
        exact extends_or_neg hs (neg_unit hr')
      · exact hs

private theorem swapped_extends {v : Nat → Bool} {c : Clause} (h : ¬ Holds v c) :
    Extends v (c.2,c.1) := by
  constructor
  · intro i hi
    cases e : v i
    · exact (h ⟨i, Or.inr ⟨hi,e⟩⟩).elim
    · rfl
  · intro i hi
    cases e : v i
    · rfl
    · exact (h ⟨i, Or.inl ⟨hi,e⟩⟩).elim

private def proofHints (original learned : Nat → Clause) (base ci : Nat) :
    Nat → Nat → Clause → Bool
  | 0, _, _ => false
  | fuel + 1, data, s =>
    let h := data &&& 16383
    if h = 0 then false else
    let k := h - 1
    if k < base + ci then
      let c := if k < base then original k else learned (k-base)
      match extendUnit c s with
      | none => true
      | some t => proofHints original learned base ci fuel (data >>> 14) t
    else false

private theorem proofHints_sound {v : Nat → Bool} (original learned : Nat → Clause)
    (base ci : Nat)
    (ho : ∀ j, Holds v (original j)) (hl : ∀ j < ci, Holds v (learned j)) :
    ∀ fuel data s, Extends v s → proofHints original learned base ci fuel data s = true → False := by
  intro fuel
  induction fuel with
  | zero => simp [proofHints]
  | succ fuel ih =>
    intro data s hs h; simp only [proofHints] at h
    split at h
    · contradiction
    · split at h
      · rename_i hlt
        let k := (data &&& 16383) - 1
        let c := if k < base then original k else learned (k-base)
        have hklt : k < base + ci := hlt
        have hc : Holds v c := by
          dsimp [c]; split
          · exact ho _
          · apply hl; omega
        have hk := extendUnit_sound v hc hs
        change (match extendUnit c s with | none => true | some t => proofHints original learned base ci fuel (data >>> 14) t) = true at h
        cases he : extendUnit c s with
        | none => rw [he] at hk; exact hk
        | some t => rw [he] at hk h; exact ih _ t hk h
      · contradiction

private def checkRows (o l : Nat → Clause) (ht : Nat → Nat) (base fuel : Nat) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => proofHints o l base i fuel (ht i) ((l i).2,(l i).1) && checkRows o l ht base fuel n (i+1)

private theorem rows_sound {v : Nat → Bool} (o l : Nat → Clause) (ht : Nat → Nat) (base fuel : Nat)
    (ho : ∀ j, Holds v (o j)) : ∀ n i, (∀ j < i, Holds v (l j)) →
      checkRows o l ht base fuel n i = true → ∀ j < i+n, Holds v (l j) := by
  intro n
  induction n with
  | zero =>
    intro i prev _ j hj
    exact prev j (by omega)
  | succ n ih =>
    intro i prev h j hj
    have hh := Bool.and_eq_true.mp h
    have hi : Holds v (l i) := by
      by_contra hnot
      exact proofHints_sound o l base i ho prev fuel _ _ (swapped_extends hnot) hh.1
    have prev' : ∀ k < i+1, Holds v (l k) := by
      intro k hk; rcases Nat.lt_or_eq_of_le (by omega : k ≤ i) with hk | rfl
      · exact prev k hk
      · exact hi
    exact ih (i+1) prev' hh.2 j (by omega)

private def decodeLearn : Nat → Nat → Clause → Clause
  | 0, _, s => s
  | k+1, u, s =>
    if u = 0 then s else
    let v := ((u &&& 2047) >>> 1) - 1
    let m := pt v
    let t := if u &&& 1 = 1 then (s.1 ||| m,s.2) else (s.1,s.2 ||| m)
    decodeLearn k (u >>> 11) t

end OMA.E107Joined44W108
