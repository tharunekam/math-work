import Mathlib

namespace OMA.S_mo_489584

/-- `M` is a representation of `n` as a sum of elements of `S`. -/
def IsRep (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ x ∈ M, x ∈ S) ∧ M.sum = n

/-- Every positive integer has an SSR, unique up to permutation. -/
def UniqueSSR (S : Set ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ M : Multiset ℕ, IsRep S n M ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M ≤ Multiset.card M') ∧
    (∀ M' : Multiset ℕ, IsRep S n M' → Multiset.card M' = Multiset.card M → M' = M)

end OMA.S_mo_489584

namespace OMA.R_mo_489584_R1
open OMA.S_mo_489584
/-- A common sum of two genuinely different pairs must itself be a coin. -/
theorem pair_forces {S : Set ℕ} (h : UniqueSSR S) {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hp : 0 < a+b) (he : a+b = c+d) (hnc : a ≠ c) (hnd : a ≠ d) :
    a+b ∈ S := by
  have rep {r s : ℕ} (hr : r ∈ S) (hs : s ∈ S) :
      IsRep S (r+s) (r ::ₘ {s}) := by
    constructor
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl <;> assumption
    · simp
  have left := rep ha hb
  have right : IsRep S (a+b) (c ::ₘ {d}) := he ▸ rep hc hd
  obtain ⟨M,hm,hmin,hu⟩ := h (a+b) hp
  have hcard : M.card ≤ 2 := by simpa using hmin _ left
  have hsum := hm.2
  have h0 : M.card ≠ 0 := by
    intro hz
    rw [Multiset.card_eq_zero.mp hz,Multiset.sum_zero] at hsum
    omega
  have h2 : M.card ≠ 2 := by
    intro hz
    have hfirst := hu _ left (by simp [hz])
    have hother := hu _ right (by simp [hz])
    have mem : a ∈ (c ::ₘ {d} : Multiset ℕ) :=
      (hfirst.trans hother.symm) ▸ Multiset.mem_cons_self a {b}
    simp [hnc,hnd] at mem
  obtain ⟨r,hr⟩ := Multiset.card_eq_one.mp (show M.card = 1 by omega)
  rw [hr,Multiset.sum_singleton] at hsum
  rw [← hsum]
  exact hm.1 r (by simp [hr])


end OMA.R_mo_489584_R1


/-!
# Reusable interfaces for MO 489584

These are auxiliary lemmas, not a solution of the root conjecture.
The equal-length shortening argument is already used inside upstream R1 and R3.
The repeated-difference propagation argument is extracted from upstream R2's
private `no_three_equal_steps`; R2 attributes it to JetfiRex and to the detailed
argument in @abjiang22's OMA handoff #463690.
-/

namespace OMA.CoinResearch489584

open OMA.S_mo_489584

/-- A shortest representation, without asserting uniqueness. -/
def IsShortest (S : Set ℕ) (n : ℕ) (M : Multiset ℕ) : Prop :=
  IsRep S n M ∧ ∀ N : Multiset ℕ, IsRep S n N → M.card ≤ N.card

/-- Distinct equal-length representations force a strictly shorter representation.
No growth, positivity-of-coins, or gap hypothesis is needed. -/
theorem shorter_of_equal_length {S : Set ℕ} (hu : UniqueSSR S)
    {n : ℕ} (hn : 1 ≤ n) {L R : Multiset ℕ}
    (hL : IsRep S n L) (hR : IsRep S n R)
    (hcard : L.card = R.card) (hne : L ≠ R) :
    ∃ M : Multiset ℕ, IsShortest S n M ∧ M.card < L.card := by
  obtain ⟨M, hM, hmin, huniq⟩ := hu n hn
  refine ⟨M, ⟨hM, hmin⟩, ?_⟩
  have hle := hmin L hL
  by_contra! hnot
  have hLM : L.card = M.card := by omega
  have hRM : R.card = M.card := hcard.symm.trans hLM
  exact hne ((huniq L hL hLM).trans (huniq R hR hRM).symm)

/-- Any two shortest representations coincide under `UniqueSSR`. -/
theorem eq_of_shortest {S : Set ℕ} (hu : UniqueSSR S)
    {n : ℕ} (hn : 1 ≤ n) {L R : Multiset ℕ}
    (hL : IsShortest S n L) (hR : IsShortest S n R) : L = R := by
  obtain ⟨M, hM, hmin, huniq⟩ := hu n hn
  have hLM : L.card = M.card := Nat.le_antisymm (hL.2 M hM) (hmin L hL.1)
  have hRM : R.card = M.card := Nat.le_antisymm (hR.2 M hM) (hmin R hR.1)
  exact (huniq L hL.1 hLM).trans (huniq R hR.1 hRM).symm

/-- Every portion of a shortest representation is shortest for its own sum.
Thus any equal-length collision inside a representation obstructs minimality. -/
theorem shortest_part {S : Set ℕ} {n : ℕ} {U V : Multiset ℕ}
    (h : IsShortest S n (U + V)) : IsShortest S U.sum U := by
  refine ⟨⟨fun x hx => h.1.1 x (Multiset.mem_add.mpr (Or.inl hx)), rfl⟩, ?_⟩
  intro T hT
  have hTV : IsRep S n (T + V) := by
    constructor
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hT.1 x hx
      · exact h.1.1 x (Multiset.mem_add.mpr (Or.inr hx))
    · calc
        (T + V).sum = U.sum + V.sum := by rw [Multiset.sum_add, hT.2]
        _ = n := by simpa only [Multiset.sum_add] using h.1.2
  have hc := h.2 (T + V) hTV
  simp only [Multiset.card_add] at hc
  omega

/-- Three distinct pairs at the same positive distance generate an infinite
arithmetic progression of pairs. This is the constructive core of upstream
R2's private `no_three_equal_steps`. -/
theorem three_equal_steps_progression {S : Set ℕ} (hu : UniqueSSR S)
    {d x y z : ℕ} (hd : 0 < d)
    (hx : x ∈ S) (hxd : x + d ∈ S)
    (hy : y ∈ S) (hyd : y + d ∈ S)
    (hz : z ∈ S) (hzd : z + d ∈ S) (hxy : x < y) (hyz : y < z) :
    ∀ n : ℕ, z + n * (x + y + d) ∈ S ∧ z + n * (x + y + d) + d ∈ S := by
  let P := x + y + d
  intro n
  change z + n * P ∈ S ∧ z + n * P + d ∈ S
  induction n with
  | zero => simpa using And.intro hz hzd
  | succ n ih =>
    let t := z + n * P
    have ht : y < t := by dsimp [t]; omega
    have au : t + (x + d) ∈ S :=
      OMA.R_mo_489584_R1.pair_forces hu ih.1 hxd ih.2 hx
        (by omega) (show t + (x + d) = (t + d) + x by omega)
        (by omega) (by omega)
    have av : t + (y + d) ∈ S :=
      OMA.R_mo_489584_R1.pair_forces hu ih.1 hyd ih.2 hy
        (by omega) (show t + (y + d) = (t + d) + y by omega)
        (by omega) (by omega)
    have nxt : (t + (x + d)) + y ∈ S :=
      OMA.R_mo_489584_R1.pair_forces hu au hy av hx
        (by omega) (show (t + (x + d)) + y = (t + (y + d)) + x by omega)
        (by omega) (by omega)
    have nxt' : (t + (x + d)) + (y + d) ∈ S :=
      OMA.R_mo_489584_R1.pair_forces hu au hyd av hxd
        (by omega)
        (show (t + (x + d)) + (y + d) = (t + (y + d)) + (x + d) by omega)
        (by omega) (by omega)
    simp only [Nat.succ_mul, ← Nat.add_assoc]
    change t + P ∈ S ∧ t + P + d ∈ S
    simpa only [P, show t + (x + y + d) = t + (x + d) + y by omega,
      show t + (x + d) + y + d = t + (x + d) + (y + d) by omega]
      using And.intro nxt nxt'

/-- The repeated-difference criterion supplies the exact bounded-gap conclusion
needed by both branches of upstream R3. No growth hypothesis is used here. -/
theorem bounded_gaps_of_three_equal_steps {S : Set ℕ} (hu : UniqueSSR S)
    {d x y z : ℕ} (hd : 0 < d)
    (hx : x ∈ S) (hxd : x + d ∈ S)
    (hy : y ∈ S) (hyd : y + d ∈ S)
    (hz : z ∈ S) (hzd : z + d ∈ S) (hxy : x < y) (hyz : y < z) :
    ∃ D : ℕ, ∀ a ∈ S, ∃ b ∈ S, a < b ∧ b ≤ a + D := by
  let P := x + y + d
  have hP : 0 < P := by dsimp [P]; omega
  have prog := three_equal_steps_progression hu hd hx hxd hy hyd hz hzd hxy hyz
  refine ⟨z + P, ?_⟩
  intro a _ha
  have hsum := Nat.div_add_mod a P
  have hrem := Nat.mod_lt a hP
  have he : z + (a / P + 1) * P = z + P * (a / P) + P := by ring
  refine ⟨z + (a / P + 1) * P, (prog (a / P + 1)).1, ?_, ?_⟩ <;>
    rw [he] <;> omega

/-- Consequently unbounded gaps forbid three pairs with the same difference. -/
theorem no_three_equal_steps {S : Set ℕ} (hu : UniqueSSR S)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c)
    {d x y z : ℕ} (hd : 0 < d)
    (hx : x ∈ S) (hxd : x + d ∈ S)
    (hy : y ∈ S) (hyd : y + d ∈ S)
    (hz : z ∈ S) (hzd : z + d ∈ S) (hxy : x < y) (hyz : y < z) : False := by
  obtain ⟨D, hD⟩ := bounded_gaps_of_three_equal_steps hu hd hx hxd hy hyd hz hzd hxy hyz
  obtain ⟨a, ha, hlarge⟩ := hg D
  obtain ⟨b, hb, hab, hbound⟩ := hD a ha
  exact (Nat.not_lt_of_ge hbound) (hlarge b hb hab)

end OMA.CoinResearch489584

#print axioms OMA.CoinResearch489584.shorter_of_equal_length
#print axioms OMA.CoinResearch489584.shortest_part
#print axioms OMA.CoinResearch489584.bounded_gaps_of_three_equal_steps
