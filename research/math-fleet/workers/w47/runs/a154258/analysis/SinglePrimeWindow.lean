import PrimeOffsetIsolation
import Mathlib.Data.Nat.Fib.Basic

namespace A154258.PrimeOffsets

/-- A specified reduced offset is the only prime in a fixed finite interval infinitely often. -/
theorem single_prime_window (Q a H j : Nat) (pos : 0 < Q) (inside : j ≤ H)
    (unit : (a+j).Coprime Q) (B : Nat) :
    ∃ y > B, y ≡ a [MOD Q] ∧ (y+j).Prime ∧ Odd (y+j) ∧
      ∀ d ≤ H, (y+d).Prime ↔ d=j := by
  let drop := (List.range (H+1)).filter (fun d => decide (d ≠ j))
  have memdrop (d : Nat) : d ∈ drop ↔ d ≤ H ∧ d ≠ j := by
    simp [drop]
  have prepared := isolate Q a H pos [j]
    (by
      intro u hu
      have eqn : u=j := by simpa using hu
      exact eqn.symm ▸ inside)
    (by
      intro u hu
      have eqn : u=j := by simpa using hu
      exact eqn.symm ▸ unit) drop
    (by
      intro d hd
      obtain ⟨lim,ne⟩ := (memdrop d).mp hd
      exact ⟨lim,by simpa using ne⟩)
  obtain ⟨G,b,hG,div,base,keep,ruled⟩ := prepared
  obtain ⟨y,large,cong,prime,odd,excluded⟩ :=
    retained_prime hG (keep j (by simp)) drop ruled B
  refine ⟨y,large,(cong.of_dvd div).trans base,prime,odd,?_⟩
  intro d hd
  constructor
  · intro hdprime
    by_contra ne
    exact excluded d ((memdrop d).mpr ⟨hd,ne⟩) hdprime
  · rintro rfl
    exact prime

/-- Local coprimality exactly characterizes recurring isolated prime offsets in an AP. -/
theorem single_prime_window_iff (Q a H j : Nat) (pos : 0 < Q) (inside : j ≤ H) :
    (∀ B, ∃ y > B, y ≡ a [MOD Q] ∧ (y+j).Prime ∧ Odd (y+j) ∧
        ∀ d ≤ H, (y+d).Prime ↔ d=j) ↔ (a+j).Coprime Q := by
  constructor
  · intro occurs
    obtain ⟨y,large,eqn,prime,_,_⟩ := occurs Q
    have cop : (y+j).Coprime Q := prime.coprime_iff_not_dvd.mpr (by
      intro divides
      have := Nat.le_of_dvd pos divides
      omega)
    exact (eqn.add_right j).gcd_eq.symm.trans cop
  · exact fun unit B => single_prime_window Q a H j pos inside unit B

/-- For any eligible shift and reduced prime residue, the largest prime at most n
can give precisely that shift, with any fixed composite interval continuing above n. -/
theorem largest_prime_gives_witness (Q r s t D B : Nat) (pos : 0 < Q)
    (unit : r.Coprime Q) (hs : 1 < s) (ht : 1 < t)
    (eligible : Odd (Nat.fib s) ∨ Odd (Nat.fib t)) :
    ∃ n p : Nat, B < p ∧ p ≤ n ∧ n ≡ r + (Nat.fib s + Nat.fib t^2) [MOD Q] ∧
      p.Prime ∧ Odd p ∧ 1 < s ∧ 1 < t ∧ (Odd (Nat.fib s) ∨ Odd (Nat.fib t)) ∧
      p + Nat.fib s + Nat.fib t^2 = n ∧
      ∀ u : Nat, p < u → u ≤ n+D → ¬u.Prime := by
  let h := Nat.fib s + Nat.fib t^2
  obtain ⟨p,large,cong,prime,odd,only⟩ :=
    single_prime_window Q r (h+D) 0 pos (Nat.zero_le _) (by simpa using unit) B
  refine ⟨p+h,p,large,by omega,cong.add_right h,by simpa using prime,
    by simpa using odd,hs,ht,eligible,Nat.add_assoc _ _ _,?_⟩
  intro u greater upper hp
  have pr : (p+(u-p)).Prime := by simpa only [Nat.add_sub_of_le greater.le] using hp
  have eqn : u-p=0 := (only (u-p) (by omega)).mp pr
  omega

end A154258.PrimeOffsets

#print axioms A154258.PrimeOffsets.single_prime_window
#print axioms A154258.PrimeOffsets.largest_prime_gives_witness

#print axioms A154258.PrimeOffsets.single_prime_window_iff
