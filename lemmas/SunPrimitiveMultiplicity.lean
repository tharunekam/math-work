prelude
import Init.Classical
import Init.Omega
import Init.Data.List.Count
import Init.Data.List.Nat
import Init.Data.Nat.Mod
import Init.Data.Fin

/-! Bounds on collisions between restricted offsets on the 7 modulo 8 stratum. -/
namespace SunPrimitiveMultiplicity

/-- Squared roots with dyadic exponent zero or one. -/
def Layer (g x : Nat) : Prop := ∃ i : Nat, x = g^i ∨ x = 4*g^i

private theorem separated_blocks {i j g : Nat} (hg : 9 ≤ g) (h : i < j) :
    8*g^i < g^j := by
  have hpos : 0 < g^i := Nat.pow_pos (by omega)
  have hs := Nat.mul_lt_mul_of_pos_right (show 8 < g by omega) hpos
  have hm := Nat.pow_le_pow_right (show 0 < g by omega) (show i+1 ≤ j by omega)
  rw [Nat.pow_succ, Nat.mul_comm (g^i) g] at hm
  omega

/-- Distinct elements are separated by more than a factor of two. -/
theorem separated {g x y : Nat} (hg : 9 ≤ g) (hx : Layer g x) (hy : Layer g y)
    (hlt : x < y) : 2*x < y := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  have hpi : 0 < g^i := Nat.pow_pos (by omega)
  by_cases hij : i = j
  · subst j
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> omega
  · by_cases h : i < j
    · have hgap := separated_blocks hg h
      rcases hi with hi|hi <;> rcases hj with hj|hj <;> omega
    · have hgap := separated_blocks hg (show j < i by omega)
      rcases hi with hi|hi <;> rcases hj with hj|hj <;> omega

private theorem dominant {g x y u v : Nat} (hg : 9 ≤ g)
    (hx : Layer g x) (hu : Layer g u) (hs : x+y=u+v) (hy : y≤x) (hv : v≤u) :
    x=u := by
  by_cases h : x<u
  · have := separated hg hx hu h
    omega
  · by_cases h' : u<x
    · have := separated hg hu hx h'
      omega
    · omega

/-- We include both mixed shapes. The unused pair of two even restricted roots
also satisfies the same multiplicity bound. -/
def Decomposition (s : Nat) (z : Nat × Nat) : Prop :=
  Layer 9 z.1 ∧ Layer 25 z.2 ∧ z.1+z.2=s

def firstDominates (z : Nat × Nat) : Bool := decide (z.2 ≤ z.1)

/-- Fixing the side carrying the larger summand determines both summands. -/
theorem unique_on_side {s : Nat} {z w : Nat × Nat} (hz : Decomposition s z)
    (hw : Decomposition s w) (hs : firstDominates z = firstDominates w) : z=w := by
  obtain ⟨zx, zy, zs⟩ := hz
  obtain ⟨wx, wy, ws⟩ := hw
  by_cases h : z.2 ≤ z.1
  · have hw' : w.2 ≤ w.1 := by simpa [firstDominates, h] using hs.symm
    have h1 := dominant (by decide : 9≤9) zx wx (by omega) h hw'
    exact Prod.ext h1 (by omega)
  · have hw' : ¬w.2 ≤ w.1 := by simpa [firstDominates, h] using hs.symm
    have h2 := dominant (y := z.1) (v := w.1) (by decide : 9≤25) zy wy (by omega) (by omega) (by omega)
    exact Prod.ext (by omega) h2

/-- Three decompositions of the same offset contain a repeated pair. -/
theorem collision {s : Nat} {x y z : Nat × Nat} (hx : Decomposition s x)
    (hy : Decomposition s y) (hz : Decomposition s z) : x=y ∨ x=z ∨ y=z := by
  by_cases hxy : firstDominates x = firstDominates y
  · exact Or.inl (unique_on_side hx hy hxy)
  by_cases hxz : firstDominates x = firstDominates z
  · exact Or.inr (Or.inl (unique_on_side hx hz hxz))
  have h : firstDominates y = firstDominates z := by
    cases ex : firstDominates x <;> cases ey : firstDominates y <;>
      cases ez : firstDominates z <;> simp_all
  exact Or.inr (Or.inr (unique_on_side hy hz h))

/-- The entire primitive grid has at most two distinct pairs above any offset. -/
theorem fiber_length (s : Nat) (xs : List (Nat × Nat)) (hn : xs.Nodup)
    (h : ∀ z ∈ xs, Decomposition s z) : xs.length ≤ 2 := by
  match xs with
  | [] | [_] | [_,_] => simp
  | x::y::z::zs =>
    have hc := collision (h x (by simp)) (h y (by simp)) (h z (by simp))
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    rcases hc with hxy | hxz | hyz
    · exact False.elim (hn.1.1 hxy)
    · exact False.elim (hn.1.2.1 hxz)
    · exact False.elim (hn.2.1.1 hyz)

end SunPrimitiveMultiplicity
