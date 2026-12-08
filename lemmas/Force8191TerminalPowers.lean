module
prelude
public import Init.Data.Nat.Dvd
public import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Lemmas
import Init.Omega
import Init.RCases
import Init.Classical
import Init.ByCases

public section

namespace Force8191TerminalPowers

/-- A natural prime, specified by its positive divisors. -/
@[expose] def PrimeByDivisors (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem existsPrimeDivisor (m : Nat) (hm : 1 < m) :
    ∃ p, PrimeByDivisors p ∧ p ∣ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hp : PrimeByDivisors m
    · exact ⟨m, hp, Nat.dvd_refl m⟩
    · have witness : ∃ d : Nat, d ∣ m ∧ d ≠ 1 ∧ d ≠ m := by
        apply Classical.byContradiction
        intro none
        apply hp
        refine ⟨hm, ?_⟩
        intro d hd
        by_cases one : d = 1
        · exact Or.inl one
        · exact Or.inr (Classical.byContradiction fun different =>
            none ⟨d, hd, one, different⟩)
      obtain ⟨d, hd, hn, hne⟩ := witness
      have hle := Nat.le_of_dvd (by omega : 0 < m) hd
      have hzero : d ≠ 0 := by
        intro h
        subst d
        simp at hd
        omega
      obtain ⟨p, prime, hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p, prime, Nat.dvd_trans hpd hd⟩

/-- Extract every copy of a chosen factor, without assuming primality. -/
private theorem splitPower (q : Nat) (hq : 1 < q) (n : Nat) (hn : 0 < n) :
    ∃ e t : Nat, n = q^e * t ∧ 0 < t ∧ ¬ q ∣ t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hd : q ∣ n
    · obtain ⟨u, hu⟩ := hd
      have up : 0 < u := by
        apply Classical.byContradiction
        intro h
        have : u = 0 := by omega
        simp [this] at hu
        omega
      have lt : u < n := by
        rw [hu]
        simpa using Nat.mul_lt_mul_of_pos_right hq up
      obtain ⟨e, t, ht, pos, nd⟩ := ih u lt up
      refine ⟨e+1,t,?_,pos,nd⟩
      rw [hu,ht,Nat.pow_succ]
      simp only [Nat.mul_left_comm, Nat.mul_comm]
    · exact ⟨0,n,by simp,hn,hd⟩

/-- Remove a possible simple factor, remembering which of the two multipliers occurred. -/
private theorem splitSimple (q m : Nat) (hm : 0 < m) (simple : ¬ q*q ∣ m) :
    ∃ u t, (u = 1 ∨ u = q) ∧ m = u*t ∧ 0 < t ∧ ¬q ∣ t := by
  by_cases hd : q ∣ m
  · obtain ⟨t, ht⟩ := hd
    refine ⟨q,t,Or.inr rfl,ht,?_,?_⟩
    · apply Classical.byContradiction
      intro h
      have : t = 0 := by omega
      simp [this] at ht
      omega
    · intro h
      apply simple
      rw [ht]
      exact Nat.mul_dvd_mul (Nat.dvd_refl _) h
  · exact ⟨1,m,Or.inl rfl,by simp,hm,hd⟩

@[expose] def caps : List Nat :=
  [1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]

/-- All possible terminal factors of an outside leaf, with positive binary exponent.
The inputs express only divisibility in the original successor. -/
theorem classify (m : Nat) (pos : 0 < m) (evenM : 2 ∣ m)
    (support : ∀ q : Nat, PrimeByDivisors q → q ∣ m →
      q = 2 ∨ q = 41 ∨ q = 1303 ∨ q = 3301 ∨ q = 3361)
    (s1 : ¬1303*1303 ∣ m) (s2 : ¬3301*3301 ∣ m) (s3 : ¬3361*3361 ∣ m) :
    ∃ b c C : Nat, 1 ≤ b ∧ C ∈ caps ∧ m = 2^b*41^c*C := by
  obtain ⟨b,v0,h0,pos0,nd0⟩ := splitPower 2 (by decide) m pos
  have bp : 1 ≤ b := by
    apply Classical.byContradiction
    intro h
    have hz : b = 0 := by omega
    have same : m = v0 := by simpa [hz] using h0
    exact nd0 (same ▸ evenM)
  obtain ⟨c,v1,h1,pos1,nd1⟩ := splitPower 41 (by decide) v0 pos0
  have d0 : v0 ∣ m := ⟨2^b, by rw [h0, Nat.mul_comm]⟩
  have d1 : v1 ∣ v0 := ⟨41^c, by rw [h1, Nat.mul_comm]⟩
  obtain ⟨u,v2,hU,h2,pos2,nd2⟩ :=
    splitSimple 1303 v1 pos1 (fun h => s1 (Nat.dvd_trans h (Nat.dvd_trans d1 d0)))
  have d2 : v2 ∣ v1 := ⟨u, by rw [h2,Nat.mul_comm]⟩
  obtain ⟨v,v3,hV,h3,pos3,nd3⟩ :=
    splitSimple 3301 v2 pos2 (fun h => s2 (Nat.dvd_trans h (Nat.dvd_trans d2 (Nat.dvd_trans d1 d0))))
  have d3 : v3 ∣ v2 := ⟨v, by rw [h3,Nat.mul_comm]⟩
  obtain ⟨w,v4,hW,h4,pos4,nd4⟩ :=
    splitSimple 3361 v3 pos3 (fun h => s3 (Nat.dvd_trans h (Nat.dvd_trans d3
      (Nat.dvd_trans d2 (Nat.dvd_trans d1 d0)))))
  have d4 : v4 ∣ v3 := ⟨w, by rw [h4,Nat.mul_comm]⟩
  have endval : v4 = 1 := by
    apply Classical.byContradiction
    intro ne
    obtain ⟨q, prime, e4⟩ := existsPrimeDivisor v4 (by omega)
    have e3 := Nat.dvd_trans e4 d4
    have e2 := Nat.dvd_trans e3 d3
    have e1 := Nat.dvd_trans e2 d2
    have e0 := Nat.dvd_trans e1 d1
    rcases support q prime (Nat.dvd_trans e0 d0) with rfl | rfl | rfl | rfl | rfl
    · exact nd0 e0
    · exact nd1 e1
    · exact nd2 e2
    · exact nd3 e3
    · exact nd4 e4
  refine ⟨b,c,u*v*w,bp,?_,?_⟩
  · rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;>
      rcases hW with rfl | rfl <;> decide
  · rw [h0,h1,h2,h3,h4,endval,Nat.mul_one]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

end Force8191TerminalPowers
