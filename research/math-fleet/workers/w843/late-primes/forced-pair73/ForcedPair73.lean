prelude
import Tail73
import Joker73Cases
import Shape73Cases
import Init.Omega

/-! Every length-189 covering at prime 73 deletes exactly one of two possible pairs. -/

namespace Fleet687.ForcedPair73

def ListedCover (a : Nat → Nat) : Prop :=
  ∀ n : Nat, 1 ≤ n → n ≤ 189 → ∃ p ∈ oldPrimes ++ [73], n % p = a p % p

theorem two_required : TwoRequired := by
  classical
  intro a r
  apply Classical.byContradiction
  intro denied
  apply Fleet687.Joker73.no_cover_from_primes
  refine ⟨fun p => if p = 191 then r else a p, ?_⟩
  intro n lo hi
  change n ≤ 189 at hi
  by_cases hit : ∃ p ∈ oldPrimes, n % p = a p % p
  · obtain ⟨p, hp, eq⟩ := hit
    have small : ∀ q ∈ oldPrimes, q ≠ 191 := by decide +kernel
    refine ⟨p, ?_, ?_⟩
    · change p ∈ oldPrimes ++ [191]
      exact List.mem_append.mpr (Or.inl hp)
    · simpa [small p hp] using eq
  · have old : OldSite a n := ⟨lo, hi, fun p hp e => hit ⟨p, hp, e⟩⟩
    have must : n % 191 = r % 191 := by
      apply Classical.byContradiction
      intro miss
      exact denied ⟨n, old, miss⟩
    exact ⟨191, by decide, by simpa using must⟩

theorem required_final_residue (a : Nat → Nat) (cover : ListedCover a) :
    a 73 % 73 = 10 ∨ a 73 % 73 = 34 := by
  classical
  apply Classical.byContradiction
  intro excluded
  have allowed : Fleet687.Restricted73.Admissible a := by
    intro p
    by_cases e : p = 73
    · subst p
      exact Or.inr ⟨fun h => excluded (Or.inl h), fun h => excluded (Or.inr h)⟩
    · exact Or.inl e
  exact Fleet687.Shape73.no_cover_from_primes ⟨a, allowed, cover⟩

theorem extremal_pairs (a : Nat → Nat) (cover : ListedCover a) :
    (∀ n : Nat, OldSite a n ↔ n = 10 ∨ n = 156) ∨
    (∀ n : Nat, OldSite a n ↔ n = 34 ∨ n = 180) := by
  have tail : ∀ n : Nat, OldSite a n → n % 73 = a 73 % 73 := by
    intro n hn
    obtain ⟨p, hp, eq⟩ := cover n hn.1 hn.2.1
    rcases List.mem_append.mp hp with old | final
    · exact False.elim ((hn.2.2 p old) eq)
    · have e : p = 73 := by simpa using final
      subst p
      exact eq
  obtain ⟨i, j, gap, all_sites⟩ := exact_pair_of_obstruction two_required a (a 73) tail
  have hi := (all_sites i).mpr (Or.inl rfl)
  have hj := (all_sites j).mpr (Or.inr rfl)
  have jbound := hj.2.1
  have small : i < 73 := by omega
  have eq : i = a 73 % 73 := by simpa only [Nat.mod_eq_of_lt small] using tail i hi
  rcases required_final_residue a cover with left | right
  · have ix := eq.trans left
    have jx : j = 156 := by omega
    exact Or.inl (by simpa only [ix, jx] using all_sites)
  · have ix := eq.trans right
    have jx : j = 180 := by omega
    exact Or.inr (by simpa only [ix, jx] using all_sites)

end Fleet687.ForcedPair73

#print axioms Fleet687.ForcedPair73.two_required
#print axioms Fleet687.ForcedPair73.required_final_residue
#print axioms Fleet687.ForcedPair73.extremal_pairs
