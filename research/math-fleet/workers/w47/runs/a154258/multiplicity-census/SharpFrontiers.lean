module
public import FrontierExceptions

@[expose] public section
namespace A154258.Bits.Multiplicity.Frontier

theorem exact65535 (i : Fin 6) (lower : Nat) :
    (∀ n, lower ≤ n → n ≤ 65535 → HasWitnesses (i.val+1) n) ↔ Bound65535.lower i ≤ lower := by
  have pos : ∀ j : Fin 6, 0 < Bound65535.lower j := by decide
  have upper : ∀ j : Fin 6, Bound65535.lower j ≤ 65535 := by decide
  apply frontier_iff (B := 65535) (k := i.val+1) (cut := Bound65535.lower i)
    (pos i) (upper i) (short_witnesses i)
  obtain ⟨j,hj⟩ := i
  have casesj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases casesj with h | h | h | h | h | h
  · subst j
    change ¬ HasWitnesses 1 4
    exact fail4 (k := 1) (by decide)
  · subst j
    change ¬ HasWitnesses 2 6
    exact fail6 (k := 2) (by decide)
  · subst j
    change ¬ HasWitnesses 3 11
    exact fail11 (k := 3) (by decide)
  · subst j
    change ¬ HasWitnesses 4 60
    exact fail60 (k := 4) (by decide)
  · subst j
    change ¬ HasWitnesses 5 420
    exact fail420 (k := 5) (by decide)
  · subst j
    change ¬ HasWitnesses 6 52341
    exact fail52341 (k := 6) (by decide)

theorem exact1000000 (i : Fin 6) (lower : Nat) :
    (∀ n, lower ≤ n → n ≤ 1000000 → HasWitnesses (i.val+1) n) ↔ Bound1000000.lower i ≤ lower := by
  have pos : ∀ j : Fin 6, 0 < Bound1000000.lower j := by decide
  have upper : ∀ j : Fin 6, Bound1000000.lower j ≤ 1000000 := by decide
  apply frontier_iff (B := 1000000) (k := i.val+1) (cut := Bound1000000.lower i)
    (pos i) (upper i) (million_witnesses i)
  obtain ⟨j,hj⟩ := i
  have casesj : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by omega
  rcases casesj with h | h | h | h | h | h
  · subst j
    change ¬ HasWitnesses 1 4
    exact fail4 (k := 1) (by decide)
  · subst j
    change ¬ HasWitnesses 2 6
    exact fail6 (k := 2) (by decide)
  · subst j
    change ¬ HasWitnesses 3 11
    exact fail11 (k := 3) (by decide)
  · subst j
    change ¬ HasWitnesses 4 136931
    exact fail136931 (k := 4) (by decide)
  · subst j
    change ¬ HasWitnesses 5 136931
    exact fail136931 (k := 5) (by decide)
  · subst j
    change ¬ HasWitnesses 6 850941
    exact fail850941 (k := 6) (by decide)

end A154258.Bits.Multiplicity.Frontier
#print axioms A154258.Bits.Multiplicity.Frontier.exact65535
#print axioms A154258.Bits.Multiplicity.Frontier.exact1000000
