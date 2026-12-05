import Std

namespace Ramsey552

/-- The largest even degree strictly below the natural-number threshold. -/
def scheduledDegree (scale loss : Nat) : Nat := 2 * ((scale - loss - 1) / 2)

theorem scheduled_bounds {s c d : Nat} (large : c + 3 ≤ s)
    (lower : s ≤ d+c) (upper : d ≤ s+1) :
    0 < scheduledDegree s c ∧ scheduledDegree s c < d ∧
    d ≤ scheduledDegree s c + (c+3) ∧ s ≤ scheduledDegree s c + (c+2) := by
  unfold scheduledDegree
  omega

/-- A given even degree occurs at exactly two consecutive values of the
integer square-root scale, once that scale is larger than the loss. -/
theorem degree_band {s c k : Nat} (hscale : c + 1 ≤ s) (heven : k % 2 = 0) :
    scheduledDegree s c = k ↔ s = k + c + 1 ∨ s = k + c + 2 := by
  unfold scheduledDegree
  omega

/-- The paper regular-factor implication is an explicit hypothesis. At each
sufficiently large order the conclusion prescribes a single even degree
depending only on that order and the common loss. -/
theorem prescribed_degrees_iff
    (scale : Nat → Nat) (attain regular : Nat → Nat → Prop)
    (grows : ∀ m, ∃ n0, ∀ n ≥ n0, m ≤ scale n)
    (moore : ∀ n d, attain n d → d ≤ scale n + 1)
    (of_regular : ∀ n k, regular n k → attain n k)
    (factor : ∀ c b, ∃ n0, ∀ n ≥ n0, ∀ d k,
      attain n d → scale n ≤ d+c → 0 < k → k < d →
      k % 2 = 0 → d ≤ k+b → regular n k) :
    (∃ c n0, ∀ n ≥ n0, ∃ d, attain n d ∧ scale n ≤ d+c) ↔
    (∃ c n0, ∀ n ≥ n0, regular n (scheduledDegree (scale n) c)) := by
  constructor
  · rintro ⟨c, n0, h⟩
    obtain ⟨m0, hm⟩ := grows (c+3)
    obtain ⟨p0, hp⟩ := factor c (c+3)
    refine ⟨c, max n0 (max m0 p0), ?_⟩
    intro n hn
    obtain ⟨d, hd, lower⟩ := h n (by omega)
    obtain ⟨pos, lt, gap, _⟩ :=
      scheduled_bounds (hm n (by omega)) lower (moore n d hd)
    apply hp n (by omega) d (scheduledDegree (scale n) c) hd lower pos lt _ gap
    unfold scheduledDegree
    omega
  · rintro ⟨c, n0, h⟩
    obtain ⟨m0, hm⟩ := grows (c+3)
    refine ⟨c+2, max n0 m0, ?_⟩
    intro n hn
    refine ⟨_, of_regular _ _ (h n (by omega)), ?_⟩
    have bound := hm n (by omega)
    unfold scheduledDegree
    omega

/-- Even-degree descent comes from a 2-factorization of an even-regular graph.
The variable scale is the integer square root in the graph application. -/
theorem all_larger_orders_iff (scale : Nat → Nat) (regular : Nat → Nat → Prop)
    (bounded : ∀ n, scale n ≤ n)
    (grows : ∀ m, ∃ n0, ∀ n ≥ n0, m ≤ scale n)
    (descend : ∀ n k j, k % 2 = 0 → j % 2 = 0 → k ≤ j → regular n j → regular n k) :
    (∃ c n0, ∀ n ≥ n0, regular n (scheduledDegree (scale n) c)) ↔
    (∃ c k0, ∀ k ≥ k0, k % 2 = 0 → ∀ n, k+c+1 ≤ scale n → regular n k) := by
  constructor
  · rintro ⟨c, n0, h⟩
    refine ⟨c, n0, ?_⟩
    intro k hk he n hn
    have lim := bounded n
    have hj := h n (by omega)
    apply descend n k (scheduledDegree (scale n) c) he _ _ hj <;>
      unfold scheduledDegree <;> omega
  · rintro ⟨c, k0, h⟩
    obtain ⟨n0,hn0⟩ := grows (k0+c+2)
    refine ⟨c, n0, ?_⟩
    intro n hn
    have lim := hn0 n hn
    apply h (scheduledDegree (scale n) c) _ _ n <;>
      unfold scheduledDegree <;> omega

end Ramsey552

#print axioms Ramsey552.scheduled_bounds
#print axioms Ramsey552.degree_band
#print axioms Ramsey552.prescribed_degrees_iff
#print axioms Ramsey552.all_larger_orders_iff
