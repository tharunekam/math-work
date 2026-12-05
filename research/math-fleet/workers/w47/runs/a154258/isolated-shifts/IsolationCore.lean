module

prelude
public import Init.Data.Nat.Dvd
public import Init.Omega
import Init.RCases
import Init.ByCases

public section
namespace A154258.Isolated.Core

/-- Composite neighbors from the two modular divisibilities. -/
theorem neighborhood {D M p : Nat} (hpB : 2*M+3*D+10 < p)
    (hm : 6 ≤ M) (hm2 : 2 ∣ M) (d1 : M ∣ p-1) (d2 : M-1 ∣ p-2)
    (ds : ∀ j : Nat, 0 < j → j ≤ D+1 → j ∣ p-1) :
    ∀ q : Nat, (∀ u : Nat, u ∣ q → u=1 ∨ u=q) → q ≤ p+D → p ≤ q+D → q=p := by
  intro q hq hupper hlower
  have exclude {u : Nat} (hd : u ∣ q) (h2 : 2 ≤ u) (hlt : u < q) : False := by
    rcases hq u hd with h | h <;> omega
  rcases Nat.lt_trichotomy q p with hleft | hequal | hright
  · let j := p-q
    have hj : 0 < j := by dsimp [j]; omega
    have hjD : j ≤ D := by dsimp [j]; omega
    have hqj : q = p-j := by dsimp [j]; omega
    by_cases h1 : j=1
    · have hd : 2 ∣ q := by rw [hqj,h1]; exact Nat.dvd_trans hm2 d1
      exact (exclude hd (by decide) (by omega)).elim
    by_cases h2 : j=2
    · have hd : M-1 ∣ q := by simpa only [hqj,h2] using d2
      exact (exclude hd (by omega) (by omega)).elim
    have hd : j-1 ∣ q := by
      rw [show q=(p-1)-(j-1) by omega]
      exact Nat.dvd_sub (ds (j-1) (by omega) (by omega)) (Nat.dvd_refl _)
    exact (exclude hd (by omega) (by omega)).elim
  · exact hequal
  · let j := q-p
    have hj : 0 < j := by dsimp [j]; omega
    have hjD : j ≤ D := by dsimp [j]; omega
    have heq : q = (p-1)+(j+1) := by dsimp [j]; omega
    have hd : j+1 ∣ q := by
      rw [heq]
      exact Nat.dvd_add (ds (j+1) (by omega) (by omega)) (Nat.dvd_refl _)
    exact (exclude hd (by omega) (by omega)).elim

end A154258.Isolated.Core

#print axioms A154258.Isolated.Core.neighborhood
