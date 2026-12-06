import Init

namespace Erdos66Digital

/-- A specified unique additive decomposition into the two digit components. -/
structure Decomposition (D E : Nat → Prop) where
  low : Nat → Nat
  high : Nat → Nat
  low_mem : ∀ n, D (low n)
  high_mem : ∀ n, E (high n)
  add_parts : ∀ n, low n + high n = n
  unique_parts : ∀ x y, D x → E y → low (x + y) = x ∧ high (x + y) = y

variable {D E C : Nat → Prop}

def mixedPair (D E C : Nat → Prop) (n : Nat) (p : Nat × Nat) : Prop :=
  D p.1 ∧ (∃ e c, E e ∧ C c ∧ p.2 = e + c) ∧ p.1 + p.2 = n

def encode (t : Decomposition D E) (n c : Nat) : Nat × Nat :=
  (t.low (n - c), t.high (n - c) + c)

/-- Each available shift produces a mixed representation. -/
theorem encode_mem (t : Decomposition D E) (n c : Nat) (hc : C c) (hcn : c ≤ n) :
    mixedPair D E C n (encode t n c) := by
  refine ⟨t.low_mem _, ⟨_, c, t.high_mem _, hc, rfl⟩, ?_⟩
  change t.low (n-c) + (t.high (n-c) + c) = n
  rw [← Nat.add_assoc, t.add_parts, Nat.sub_add_cancel hcn]

/-- Disjoint translates make the shift-to-representation map injective. -/
theorem encode_injective (t : Decomposition D E)
    (disjoint : ∀ e f c d, E e → E f → C c → C d → e + c = f + d → c = d)
    (n c d : Nat) (hc : C c) (hd : C d) (h : encode t n c = encode t n d) : c = d := by
  exact disjoint _ _ c d (t.high_mem _) (t.high_mem _) hc hd (congrArg Prod.snd h)

/-- Every mixed representation comes from an available shift. -/
theorem encode_surjective (t : Decomposition D E) (n : Nat) (p : Nat × Nat)
    (hp : mixedPair D E C n p) : ∃ c, C c ∧ c ≤ n ∧ encode t n c = p := by
  rcases p with ⟨x,y⟩
  rcases hp with ⟨hx, ⟨e,c,he,hc,hy⟩, hn⟩
  change y = e + c at hy
  change x + y = n at hn
  subst y
  subst n
  have hsplit := t.unique_parts x e hx he
  have hsub : x + (e + c) - c = x + e := by rw [← Nat.add_assoc, Nat.add_sub_cancel]
  refine ⟨c, hc, ?_, ?_⟩
  · rw [← Nat.add_assoc]
    exact Nat.le_add_left _ _
  · unfold encode
    rw [hsub, hsplit.1, hsplit.2]

end Erdos66Digital

#print axioms Erdos66Digital.encode_mem
#print axioms Erdos66Digital.encode_injective
#print axioms Erdos66Digital.encode_surjective
