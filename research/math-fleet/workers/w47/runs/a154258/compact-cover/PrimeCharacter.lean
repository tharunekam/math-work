module

public import FiniteCharacter
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section
namespace A154258.Compact

/-- A configured odd prime and its chosen residue. -/
def Hits (a : Nat × Nat) (x : Nat) : Prop := 0 < a.1 ∧ x % a.1 = a.2

def PrimeConfig (k : Nat) (D : Finset (Nat × Nat)) : Prop :=
  D.card ≤ k ∧ (∀ a ∈ D, a.1.Prime ∧ Odd a.1) ∧
    ∀ a ∈ D, ∀ b ∈ D, a.1 = b.1 → a = b

private def edgeBounds (x y : Nat) : Finset (Nat × Nat) :=
  let s := Finset.range (max x y + 1)
  s.product s

private theorem pair_in_bounds {x y : Nat} {a : Nat × Nat} (hne : x ≠ y)
    (hx : Hits a x) (hy : Hits a y) : a ∈ edgeBounds x y := by
  have h : a.1 ≤ max x y := by
    by_contra! large
    have xlt := lt_of_le_of_lt (le_max_left x y) large
    have ylt := lt_of_le_of_lt (le_max_right x y) large
    exact hne (((Nat.mod_eq_of_lt xlt).symm.trans hx.2).trans
      (hy.2.symm.trans (Nat.mod_eq_of_lt ylt)))
  have hr : a.2 < a.1 := hx.2 ▸ Nat.mod_lt x hx.1
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩

theorem finite_prime_character (k : Nat) (S : Set Nat)
    (loc : ∀ W : Finset Nat, (W : Set Nat) ⊆ S →
      ∃ D, PrimeConfig k D ∧ Covers Hits D W) :
    ∃ D, PrimeConfig k D ∧ Covers Hits D S :=
  finite_character Hits edgeBounds (fun h hx hy => pair_in_bounds h hx hy)
    k {D | PrimeConfig k D} S (fun _D h => h.1) loc

/-- If there is no global cover with k odd primes, one finite set of shifts
forces every sufficiently large input to defeat every k-prime divisor cover. -/
theorem eventual_no_divisor_cover (k : Nat) (S : Set Nat)
    (noCover : ¬ ∃ D, PrimeConfig k D ∧ Covers Hits D S) :
    ∃ W : Finset Nat, (W : Set Nat) ⊆ S ∧ ∃ N : Nat, ∀ n ≥ N,
      ∀ P : Finset Nat, P.card ≤ k → (∀ p ∈ P, p.Prime ∧ Odd p) →
      ∃ x ∈ W, x + 3 ≤ n ∧ ∀ p ∈ P, ¬p ∣ n - x := by
  classical
  have bad : ∃ W : Finset Nat, (W : Set Nat) ⊆ S ∧
      ¬∃ D, PrimeConfig k D ∧ Covers Hits D W := by
    by_contra! good
    exact noCover (finite_prime_character k S good)
  obtain ⟨W,hsub,hbad⟩ := bad
  refine ⟨W,hsub,W.sup id + 3,?_⟩
  intro n hn P hcard hp
  let f (p : Nat) := (p,n % p)
  let D := P.image f
  have hc : PrimeConfig k D := by
    refine ⟨le_trans Finset.card_image_le hcard,?_,?_⟩
    · intro a ha
      obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp ha
      exact hp p hp'
    · intro a ha b hb he
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hb
      exact congrArg f he
  by_contra! all_hit
  apply hbad
  refine ⟨D,hc,?_⟩
  intro x hx
  have hsmall : x ≤ W.sup id := Finset.le_sup (f := id) hx
  have hx3 : x + 3 ≤ n := by omega
  obtain ⟨p,hp',hd⟩ := all_hit x hx hx3
  refine ⟨f p,Finset.mem_image_of_mem f hp',(hp p hp').1.pos,?_⟩
  exact (Nat.modEq_iff_dvd' (by omega : x ≤ n)).mpr hd

end A154258.Compact

#print axioms A154258.Compact.finite_prime_character
#print axioms A154258.Compact.eventual_no_divisor_cover
