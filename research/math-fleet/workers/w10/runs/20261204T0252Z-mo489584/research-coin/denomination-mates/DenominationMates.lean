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

namespace OMA.CoinMates489584

open OMA.S_mo_489584

private def pair (a b : ℕ) : Multiset ℕ := a ::ₘ b ::ₘ 0

private theorem pair_rep {S : Set ℕ} {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    IsRep S (a + b) (pair a b) := by
  refine ⟨?_, by simp [pair]⟩
  intro x hx
  have h : x = a ∨ x = b := by simpa [pair] using hx
  rcases h with rfl | rfl
  · exact ha
  · exact hb

private theorem coin_of_short_rep {S : Set ℕ} (M : Multiset ℕ) :
    ∀ {n : ℕ}, 0 < n → IsRep S n M → M.card ≤ 1 → n ∈ S := by
  induction M using Multiset.induction_on with
  | empty =>
    intro n hn hrep _
    have hz : 0 = n := by simpa using hrep.2
    omega
  | @cons a T _ =>
    intro n _ hrep hc
    simp only [Multiset.card_cons] at hc
    have ht : T = 0 := Multiset.card_eq_zero.mp (by omega)
    subst T
    have ha : a = n := by simpa using hrep.2
    exact ha ▸ hrep.1 a (Multiset.mem_cons_self _ _)

/-- Distinct unordered two-coin representations of one positive amount force
that amount itself to be a denomination. -/
theorem coin_of_pair_collision {S : Set ℕ} (hu : UniqueSSR S)
    {a b c e : ℕ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (he : e ∈ S)
    (hn : 0 < a + b) (hs : a + b = c + e) (hac : a ≠ c) (hae : a ≠ e) :
    a + b ∈ S := by
  have hL := pair_rep ha hb
  have hR : IsRep S (a + b) (pair c e) := hs.symm ▸ pair_rep hc he
  obtain ⟨M, hM, hmin, huniq⟩ := hu (a + b) hn
  by_cases hsmall : M.card ≤ 1
  · exact coin_of_short_rep M hn hM hsmall
  · have hle : M.card ≤ 2 := by simpa [pair] using hmin _ hL
    have htwo : M.card = 2 := by omega
    have heq : pair a b = pair c e :=
      (huniq _ hL (by simp [pair, htwo])).trans (huniq _ hR (by simp [pair, htwo])).symm
    have haL : a ∈ pair a b := Multiset.mem_cons_self _ _
    have haR : a ∈ pair c e := heq ▸ haL
    simp [pair, hac, hae] at haR

private theorem propagate_pair {S : Set ℕ} (hu : UniqueSSR S)
    {d u x : ℕ} (hd : d ∈ S) (hu0 : u ∈ S) (hud : u + d ∈ S)
    (hx : x ∈ S) (hxd : x + d ∈ S) (hdpos : 0 < d) (hupos : 0 < u) (hux : u < x) :
    x + (u + d) ∈ S ∧ x + (u + d) + d ∈ S := by
  have hw : u + (x + d) ∈ S :=
    coin_of_pair_collision hu hu0 hxd hud hx (by omega) (by omega) (by omega) (by omega)
  have hwd : d + (u + (x + d)) ∈ S :=
    coin_of_pair_collision hu hd hw hud hxd (by omega) (by omega) (by omega) (by omega)
  constructor
  · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hw
  · simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hwd

/-- A denomination occurring as two distinct positive coin differences
forces a whole arithmetic progression of denominations. -/
theorem progression_of_two_mates {S : Set ℕ} (hu : UniqueSSR S)
    {d u v : ℕ} (hd : d ∈ S) (hu0 : u ∈ S) (hud : u + d ∈ S)
    (hv : v ∈ S) (hvd : v + d ∈ S) (hdpos : 0 < d) (hupos : 0 < u) (huv : u < v) :
    ∀ t : ℕ, v + t * (u + d) ∈ S ∧ v + t * (u + d) + d ∈ S := by
  intro t
  induction t with
  | zero => simpa using And.intro hv hvd
  | succ t ih =>
    have hstep := propagate_pair hu hd hu0 hud ih.1 ih.2 hdpos hupos
      (show u < v + t * (u + d) by omega)
    simpa only [Nat.succ_mul, Nat.add_assoc] using hstep

private theorem no_two_mates {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ a ∈ S, 0 < a)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c)
    {d u v : ℕ} (hd : d ∈ S) (hu0 : u ∈ S) (hud : u + d ∈ S)
    (hv : v ∈ S) (hvd : v + d ∈ S) (huv : u < v) : False := by
  have hL : 0 < u + d := by have := hp u hu0; omega
  obtain ⟨a, _, hgap⟩ := hg (v + (u + d))
  let t := a / (u + d) + 1
  have hid := Nat.mod_add_div a (u + d)
  have hmod := Nat.mod_lt a hL
  have ht : t * (u + d) = (u + d) * (a / (u + d)) + (u + d) := by
    dsimp [t]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a / (u + d)) (u + d)]
  have hmem := (progression_of_two_mates hu hd hu0 hud hv hvd (hp d hd) (hp u hu0) huv t).1
  have hgt : a < v + t * (u + d) := by omega
  have hlarge := hgap _ hmem hgt
  omega

/-- A denomination is a positive difference of denominations in at most one
way. This uses precisely positivity, unbounded gaps, and uniqueness of SSRs. -/
theorem denomination_difference_unique {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ a ∈ S, 0 < a)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c)
    {d u v : ℕ} (hd : d ∈ S) (hu0 : u ∈ S) (hud : u + d ∈ S)
    (hv : v ∈ S) (hvd : v + d ∈ S) : u = v := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact no_two_mates hu hp hg hd hu0 hud hv hvd hlt
  · exact no_two_mates hu hp hg hd hv hvd hu0 hud hgt

/-- When a denomination and its double are denominations, the only
denomination that can be added to it to produce a denomination is itself. -/
theorem partner_eq_of_double {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ a ∈ S, 0 < a)
    (hg : ∀ D : ℕ, ∃ a ∈ S, ∀ c ∈ S, a < c → a + D < c)
    {d a : ℕ} (hd : d ∈ S) (hdd : 2 * d ∈ S) (ha : a ∈ S)
    (had : a + d ∈ S) : a = d := by
  exact denomination_difference_unique hu hp hg hd ha had hd (by simpa [two_mul] using hdd)

end OMA.CoinMates489584

#check OMA.CoinMates489584.progression_of_two_mates
#print axioms OMA.CoinMates489584.progression_of_two_mates
#check OMA.CoinMates489584.denomination_difference_unique
#print axioms OMA.CoinMates489584.denomination_difference_unique
#check OMA.CoinMates489584.partner_eq_of_double
#print axioms OMA.CoinMates489584.partner_eq_of_double
