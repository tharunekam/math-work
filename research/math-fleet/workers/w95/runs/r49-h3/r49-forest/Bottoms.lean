import BridgeStandalone
import RatioForest
import TailWeights
import Rows

open Finset

namespace OMA.W95.SimplePart

def internals (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X.filter fun x => ((children z x) ∩ X).Nonempty

def bottoms (z : ℕ) (X : Finset ℕ) : Finset ℕ := X \ internals z X

def charged (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (bottoms z X).filter fun x => (children z x).Nonempty

private def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

private theorem pick_mem {s : Finset ℕ} (hs : s.Nonempty) : pick s ∈ s := by
  simpa only [pick, dif_pos hs] using s.min'_mem hs

private theorem child_inj {z : ℕ} (C : OMA.W95.SimplePart z) {S : Finset ℕ}
    (sub : S ⊆ C.primes) (f : ℕ → ℕ) (choice : ∀ x ∈ S, f x ∈ children z x) :
    Set.InjOn f (↑S : Set ℕ) := by
  intro x hx y hy he
  have a := C.child_spec (sub hx) (choice x hx)
  have b := C.child_spec (sub hy) (choice y hy)
  have hq := C.elementary (f x) a.1
  have hqz : f x ≠ z := by
    intro eq
    exact C.disjoint (eq ▸ a.1)
  exact C.unique_parent hq.1 hq.2 hqz (sub hx) (sub hy) a.2.2.1 (he ▸ b.2.2.1)

theorem remainder_product {z : ℕ} (C : OMA.W95.SimplePart z) (X : Finset ℕ)
    (sub : X ⊆ C.primes) :
    ∏ x ∈ X, (1+1/(x:ℚ)) ≤ ∏ x ∈ bottoms z X, ((x+1:ℚ)/(x-1:ℚ)) := by
  let f := fun x => pick ((children z x) ∩ X)
  have hi : internals z X ⊆ X := filter_subset _ _
  have choice (x : ℕ) (hx : x ∈ internals z X) : f x ∈ children z x ∩ X :=
    pick_mem (mem_filter.mp hx).2
  apply Phantom167772161.forest_ratio_bound X (internals z X) hi f
  · exact fun x hx => (mem_inter.mp (choice x hx)).2
  · exact C.child_inj (hi.trans sub) f (fun x hx => (mem_inter.mp (choice x hx)).1)
  · exact fun x hx => (C.elementary _ (sub hx)).1.one_lt
  · intro x hx
    have a := C.child_spec (sub (hi hx)) (mem_inter.mp (choice x hx)).1
    have q := C.elementary (f x) a.1
    have p := C.elementary x (sub (hi hx))
    exact OMA.W95.two_mul_le q.1 q.2 p.1 p.2 a.2.2.1

/-- Each bottom with a simple child occupies a different root of the prefix. -/
theorem charged_card {z : ℕ} (C : OMA.W95.SimplePart z) (P : Finset ℕ)
    (hp : P ⊆ C.primes) : (charged z (C.primes \ P)).card ≤ (roots P).card := by
  let X := C.primes \ P
  let S := charged z X
  have parts (x : ℕ) (hx : x ∈ S) : x ∈ X ∧ x ∉ internals z X ∧ (children z x).Nonempty := by
    obtain ⟨hb, hn⟩ := mem_filter.mp hx
    exact ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2,hn⟩
  have ss : S ⊆ C.primes := fun x hx => (mem_sdiff.mp (parts _ hx).1).1
  let f := fun x => pick (children z x)
  have choice (x : ℕ) (hx : x ∈ S) : f x ∈ children z x := pick_mem (parts _ hx).2.2
  apply card_le_card_of_injOn f _ (C.child_inj ss f choice)
  intro x hx
  have hx' := parts x hx
  have a := C.child_spec (ss hx) (choice x hx)
  have hfP : f x ∈ P := by
    by_contra h
    exact hx'.2.1 (mem_filter.mpr ⟨hx'.1, ⟨f x, mem_inter.mpr ⟨choice x hx,
      mem_sdiff.mpr ⟨a.1,h⟩⟩⟩⟩)
  apply mem_filter.mpr
  refine ⟨hfP, ?_⟩
  intro t ht hd
  have q := C.elementary (f x) a.1
  have qz : f x ≠ z := by
    intro e
    exact C.disjoint (by simpa only [← e] using a.1)
  have xt := C.unique_parent q.1 q.2 qz (ss hx) (hp ht) a.2.2.1 hd
  exact (mem_sdiff.mp hx'.1).2 (xt ▸ ht)

theorem phantom_shape {z : ℕ} (C : OMA.W95.SimplePart z) (hz : z ≠ 2)
    {X : Finset ℕ} (sub : X ⊆ C.primes) {x : ℕ}
    (hx : x ∈ bottoms z X \ charged z X) :
    1 ≤ (x+1).factorization 2 ∧
    x+1 = 2^(x+1).factorization 2 * z^(x+1).factorization z := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hx
  have hempty : children z x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hy
    exact hu (mem_filter.mpr ⟨hb, hy⟩)
  simpa [hempty] using C.factor_children hz (sub (mem_sdiff.mp hb).1)

end OMA.W95.SimplePart

#print axioms OMA.W95.SimplePart.remainder_product
#print axioms OMA.W95.SimplePart.charged_card
#print axioms OMA.W95.SimplePart.phantom_shape
