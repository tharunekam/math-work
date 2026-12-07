import Mathlib

/-! Ordered triple colorings on finite sets and transport along increasing embeddings. -/

namespace E107Geometry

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


def Base (g : Coloring 16) : Prop :=
  g 6 7 8 = true ∧ g 7 8 9 = false ∧ g 6 7 9 = false ∧ g 6 8 9 = false ∧ g 4 5 6 = true

theorem complete_base (g : Coloring 16) (hp : Packet g)
    (one : g 6 7 8 = true) (two : g 6 7 9 = false) (three : g 4 5 6 = true) : Base g := by
  have neq : g 6 7 8 ≠ g 6 7 9 := by simp [one, two]
  rcases hp 6 7 8 9 (by decide) (by decide) (by decide) with bad | bad | ⟨h, k⟩
  · exact False.elim (neq bad.1)
  · exact False.elim (neq bad.1)
  · exact ⟨one, k.symm.trans (h.symm.trans two), two, h.symm.trans two, three⟩

def restrict {m n : Nat} (e : Fin m ↪o Fin n) (g : Coloring n) : Coloring m :=
  fun a b c => g (e a) (e b) (e c)

theorem packet_restrict {m n : Nat} (e : Fin m ↪o Fin n) {g : Coloring n} (hp : Packet g) :
    Packet (restrict e g) := by
  intro a b c d ab bc cd
  exact hp (e a) (e b) (e c) (e d) (e.strictMono ab) (e.strictMono bc) (e.strictMono cd)

theorem mono_of_restrict {m n k : Nat} (e : Fin m ↪o Fin n) {g : Coloring n} {t : Bool}
    (h : Mono (restrict e g) t k) : Mono g t k := by
  obtain ⟨S, card, constant⟩ := h
  refine ⟨S.map e.toEmbedding, (by simpa only [Finset.card_map] using card), ?_⟩
  intro u hu v hv w hw uv vw
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hw
  exact constant a ha b hb c hc (e.lt_iff_lt.mp uv) (e.lt_iff_lt.mp vw)

theorem chain_of_restrict {m n : Nat} (e : Fin m ↪o Fin n) {g : Coloring n} {t : Bool}
    {S : Finset (Fin m)} (h : Chain (restrict e g) S t) : Chain g (S.map e.toEmbedding) t := by
  intro u hu v hv w hw uv vw consecutive
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hw
  apply h a ha b hb c hc (e.lt_iff_lt.mp uv) (e.lt_iff_lt.mp vw)
  intro x hx ax xc
  exact e.injective (consecutive (e x) (Finset.mem_map.mpr ⟨x, hx, rfl⟩)
    (e.strictMono ax) (e.strictMono xc))

theorem joined_of_restrict {m n k l : Nat} (e : Fin m ↪o Fin n) {g : Coloring n}
    (h : Joined (restrict e g) k l) : Joined g k l := by
  obtain ⟨lo, hi, A, B, lt, la, lb, ha, hb, bounds, left, right, ca, cb⟩ := h
  refine ⟨e lo, e hi, A.map e.toEmbedding, B.map e.toEmbedding, e.strictMono lt,
    Finset.mem_map.mpr ⟨lo, la, rfl⟩, Finset.mem_map.mpr ⟨lo, lb, rfl⟩,
    Finset.mem_map.mpr ⟨hi, ha, rfl⟩, Finset.mem_map.mpr ⟨hi, hb, rfl⟩, ?_,
    chain_of_restrict e left, chain_of_restrict e right, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨a, ha', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨low, high⟩ := bounds a (Finset.mem_union_left _ ha')
      exact ⟨e.monotone low, e.monotone high⟩
    · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨low, high⟩ := bounds b (Finset.mem_union_right _ hb')
      exact ⟨e.monotone low, e.monotone high⟩
  · simpa only [Finset.card_map] using ca
  · simpa only [Finset.card_map] using cb

end E107Geometry

#print axioms E107Geometry.complete_base
#print axioms E107Geometry.packet_restrict
#print axioms E107Geometry.mono_of_restrict
#print axioms E107Geometry.chain_of_restrict
#print axioms E107Geometry.joined_of_restrict
