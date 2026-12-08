import Repeated41TailOddMultiplier

namespace Repeated41TailRows
open Repeated41TailOddMultiplier

/-- The usual divisor characterization of a prime. -/
def PrimeDivisors (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d=1 ∨ d=p

def trialPrime (p : Nat) : Bool :=
  let b := p.sqrt+1
  decide (2 ≤ p ∧ p < b*b) && (List.range b).all (fun t => decide (t<2 ∨ p%t≠0))

theorem trialPrime_sound {p : Nat} (h : trialPrime p = true) : PrimeDivisors p := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hb⟩, ht⟩ := h
  refine ⟨hp, ?_⟩
  intro d hd
  obtain ⟨k, hk⟩ := hd
  by_cases hd1 : d=1
  · exact Or.inl hd1
  by_cases hk1 : k=1
  · exact Or.inr (by simpa [hk1] using hk.symm)
  have small (x : Nat) (hx : x ∣ p) (h1 : x≠1) : p.sqrt+1 ≤ x := by
    have hx0 : x ≠ 0 := by
      intro e
      subst x
      simp at hx
      omega
    by_cases hlt : x < p.sqrt+1
    · have hcase := ht x hlt
      have hmod := Nat.mod_eq_zero_of_dvd hx
      omega
    · omega
  have hprod := Nat.mul_le_mul (small d ⟨k,hk⟩ hd1) (small k ⟨d,by rw [Nat.mul_comm]; exact hk⟩ hk1)
  omega

def anchors : List Nat := [2,41,8191,3,5,7,13,127,163,1303,3301,3361]

def Admissible (p : Nat) : Prop := PrimeDivisors p ∧ p ∉ anchors

def admissibleB (p : Nat) : Bool := trialPrime p && decide (p ∉ anchors)

theorem admissible_sound {p : Nat} (h : admissibleB p = true) : Admissible p := by
  simp only [admissibleB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨trialPrime_sound h.1,h.2⟩

def chainB (q : Nat) : List Nat → Bool
  | [] => decide (q ≤ 18128)
  | p :: ps => admissibleB p && decide ((q+1)%p = 0) && chainB p ps

private theorem chain_sound {q : Nat} {tail : List Nat} (h : chainB q tail = true) :
    Chain Admissible (fun p => p ≤ 18128) q tail := by
  induction tail generalizing q with
  | nil => simpa [chainB, Chain] using h
  | cons p ps ih =>
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨admissible_sound h.1.1, Nat.dvd_of_mod_eq_zero h.1.2, ih h.2⟩

def rowB (row : Nat × List Nat) : Bool :=
  match row with
  | (_, []) => false
  | (d, q :: tail) => admissibleB q && decide ((4^d+1)%q=0) && chainB q tail

theorem row_excludes {supported : Nat → Prop} {u : Nat} (hu : u%2=1)
    (seed : ∀ p, Admissible p → p ∣ 2^(2*u)+1 → supported p)
    (child : ∀ a b, supported a → Admissible b → b ∣ a+1 → supported b)
    (forbidden : ∀ p, p ≤ 18128 → ¬ supported p)
    (row : Nat × List Nat) (hr : rowB row = true) : ¬ row.1 ∣ u := by
  obtain ⟨d, qs⟩ := row
  cases qs with
  | nil => simp [rowB] at hr
  | cons q tail =>
    simp only [rowB, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact excludes_divisor seed child forbidden (Nat.dvd_of_mod_eq_zero hr.1.2) hu
      (admissible_sound hr.1.1) (chain_sound hr.2)

end Repeated41TailRows
