import Mathlib

/-! Reversal and color exchange for finite ordered triple colorings. -/

namespace OrderedTripleSymmetry

abbrev Coloring (n : Nat) := Fin n → Fin n → Fin n → Bool

def Packet {n : Nat} (g : Coloring n) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

def Mono {n : Nat} (g : Coloring n) (t : Bool) (k : Nat) : Prop :=
  ∃ S : Finset (Fin n), S.card = k ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t

def Chain {n : Nat} (g : Coloring n) (S : Finset (Fin n)) (t : Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
    (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t

def Joined {n : Nat} (g : Coloring n) (k l : Nat) : Prop :=
  ∃ lo hi : Fin n, ∃ A B : Finset (Fin n),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    Chain g A false ∧ Chain g B true ∧ A.card = k ∧ B.card = l

def reverseColor {n : Nat} (g : Coloring n) : Coloring n :=
  fun a b c => g c.rev b.rev a.rev

def exchange {n : Nat} (g : Coloring n) : Coloring n :=
  fun a b c => !(g a b c)

variable {n k l : Nat} {g : Coloring n} {t : Bool}

theorem reverse_twice (g : Coloring n) : reverseColor (reverseColor g) = g := by
  funext a b c
  simp [reverseColor]

theorem exchange_twice (g : Coloring n) : exchange (exchange g) = g := by
  funext a b c
  simp [exchange]

theorem packet_reverse (h : Packet g) : Packet (reverseColor g) := by
  intro a b c d ab bc cd
  have p := h d.rev c.rev b.rev a.rev (Fin.rev_lt_rev.mpr cd)
    (Fin.rev_lt_rev.mpr bc) (Fin.rev_lt_rev.mpr ab)
  rcases p with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · exact Or.inr (Or.inr ⟨y.symm, x.symm⟩)
  · exact Or.inr (Or.inl ⟨y.symm, x.symm⟩)
  · exact Or.inl ⟨y.symm, x.symm⟩

theorem packet_exchange (h : Packet g) : Packet (exchange g) := by
  intro a b c d ab bc cd
  rcases h a b c d ab bc cd with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩
  · exact Or.inl ⟨congrArg Bool.not x, congrArg Bool.not y⟩
  · exact Or.inr (Or.inl ⟨congrArg Bool.not x, congrArg Bool.not y⟩)
  · exact Or.inr (Or.inr ⟨congrArg Bool.not x, congrArg Bool.not y⟩)

def reverseSet (S : Finset (Fin n)) : Finset (Fin n) :=
  S.map Fin.revPerm.toEmbedding

theorem mem_reverseSet {S : Finset (Fin n)} {x : Fin n} : x ∈ reverseSet S ↔ x.rev ∈ S := by
  simp only [reverseSet, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_apply]

theorem rev_mem_reverseSet {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    x.rev ∈ reverseSet S :=
  mem_reverseSet.mpr (by simpa only [Fin.rev_rev] using hx)

theorem mono_reverse (h : Mono g t k) : Mono (reverseColor g) t k := by
  obtain ⟨S, card, onS⟩ := h
  refine ⟨reverseSet S, by simpa only [reverseSet, Finset.card_map] using card, ?_⟩
  intro a ha b hb c hc ab bc
  exact onS c.rev (mem_reverseSet.mp hc) b.rev (mem_reverseSet.mp hb) a.rev
    (mem_reverseSet.mp ha) (Fin.rev_lt_rev.mpr bc) (Fin.rev_lt_rev.mpr ab)

theorem mono_reverse_iff : Mono (reverseColor g) t k ↔ Mono g t k := by
  constructor
  · intro h
    simpa only [reverse_twice] using mono_reverse h
  · exact mono_reverse

theorem mono_exchange (h : Mono g t k) : Mono (exchange g) (!t) k := by
  obtain ⟨S, card, onS⟩ := h
  exact ⟨S, card, fun a ha b hb c hc ab bc => congrArg Bool.not (onS a ha b hb c hc ab bc)⟩

theorem mono_exchange_iff : Mono (exchange g) t k ↔ Mono g (!t) k := by
  constructor
  · intro h
    simpa only [exchange_twice] using mono_exchange h
  · intro h
    simpa using mono_exchange h

theorem chain_reverse {S : Finset (Fin n)} (h : Chain g S t) :
    Chain (reverseColor g) (reverseSet S) t := by
  intro a ha b hb c hc ab bc consecutive
  apply h c.rev (mem_reverseSet.mp hc) b.rev (mem_reverseSet.mp hb) a.rev (mem_reverseSet.mp ha)
    (Fin.rev_lt_rev.mpr bc) (Fin.rev_lt_rev.mpr ab)
  intro x hx cx xa
  have eq := consecutive x.rev (rev_mem_reverseSet hx) (Fin.lt_rev_iff.mp xa)
    (Fin.rev_lt_iff.mp cx)
  simpa only [Fin.rev_rev] using congrArg Fin.rev eq

theorem chain_exchange {S : Finset (Fin n)} (h : Chain g S t) : Chain (exchange g) S (!t) :=
  fun a ha b hb c hc ab bc consecutive => congrArg Bool.not (h a ha b hb c hc ab bc consecutive)

theorem joined_reverse (h : Joined g k l) : Joined (reverseColor g) k l := by
  obtain ⟨lo, hi, A, B, lt, la, lb, ha, hb, bounds, left, right, ca, cb⟩ := h
  refine ⟨hi.rev, lo.rev, reverseSet A, reverseSet B, Fin.rev_lt_rev.mpr lt,
    rev_mem_reverseSet ha, rev_mem_reverseSet hb, rev_mem_reverseSet la, rev_mem_reverseSet lb,
    ?_, chain_reverse left, chain_reverse right, ?_, ?_⟩
  · intro x hx
    have original : x.rev ∈ A ∪ B := Finset.mem_union.mpr <|
      (Finset.mem_union.mp hx).imp mem_reverseSet.mp mem_reverseSet.mp
    obtain ⟨low, high⟩ := bounds x.rev original
    exact ⟨Fin.rev_le_iff.mpr high, Fin.le_rev_iff.mpr low⟩
  · simpa only [reverseSet, Finset.card_map] using ca
  · simpa only [reverseSet, Finset.card_map] using cb

theorem joined_reverse_iff : Joined (reverseColor g) k l ↔ Joined g k l := by
  constructor
  · intro h
    simpa only [reverse_twice] using joined_reverse h
  · exact joined_reverse

theorem joined_exchange (h : Joined g k l) : Joined (exchange g) l k := by
  obtain ⟨lo, hi, A, B, lt, la, lb, ha, hb, bounds, left, right, ca, cb⟩ := h
  refine ⟨lo, hi, B, A, lt, lb, la, hb, ha, ?_, chain_exchange right, chain_exchange left, cb, ca⟩
  intro x hx
  exact bounds x (by simpa only [Finset.union_comm B A] using hx)

theorem joined_exchange_iff : Joined (exchange g) k l ↔ Joined g l k := by
  constructor
  · intro h
    simpa only [exchange_twice] using joined_exchange h
  · exact joined_exchange

end OrderedTripleSymmetry

#print axioms OrderedTripleSymmetry.reverse_twice
#print axioms OrderedTripleSymmetry.exchange_twice
#print axioms OrderedTripleSymmetry.packet_reverse
#print axioms OrderedTripleSymmetry.packet_exchange
#print axioms OrderedTripleSymmetry.mem_reverseSet
#print axioms OrderedTripleSymmetry.rev_mem_reverseSet
#print axioms OrderedTripleSymmetry.mono_reverse
#print axioms OrderedTripleSymmetry.mono_reverse_iff
#print axioms OrderedTripleSymmetry.mono_exchange
#print axioms OrderedTripleSymmetry.mono_exchange_iff
#print axioms OrderedTripleSymmetry.chain_reverse
#print axioms OrderedTripleSymmetry.chain_exchange
#print axioms OrderedTripleSymmetry.joined_reverse
#print axioms OrderedTripleSymmetry.joined_reverse_iff
#print axioms OrderedTripleSymmetry.joined_exchange
#print axioms OrderedTripleSymmetry.joined_exchange_iff
