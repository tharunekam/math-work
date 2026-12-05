import OMAStatements.S_oeis_a401119

/-! A separation of the arithmetic enumeration of the classical power orbits from
their positive and negative derivative-moment tests. The four families are the
inverse map, Gold, Kasami and Bracken–Leander, including Frobenius rotations and
compositional inverses. Numeric exponents are taken modulo 2^n−1. -/

namespace OMA.R_oeis_a401119_R1

open Classical OMA.S_oeis_a401119
open scoped BigOperators

/-- Universal moment criterion for finite binary fields, valid at each nonzero increment. -/
def H1 : Prop := ∀ (K : Type) [Field K] [CharP K 2] [Fintype K] (d : ℕ)
    (a : K) (_ : a ≠ 0),
    (let m : K → ℤ := fun b => (Set.ncard {x : K | (x+a)^d+x^d=b} : ℤ);
    (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2)) ↔
      ∀ b : K, Set.ncard {x : K | (x+a)^d+x^d=b} ≤ 4

/-- Arithmetic count of the distinct classical orbits. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    let std : ℕ → Prop := fun d => ∃ e : ℕ, (e = (2^n-1)-1 ∨
          (n%4=2 ∧ ∃ k < n, Nat.gcd k n=2 ∧
            (e=2^k+1 ∨ e=2^(2*k)-2^k+1)) ∨
          (n%8=4 ∧ e=2^(2*(n/4))+2^(n/4)+1)) ∧
        ∃ s < n, (d*2^s)%(2^n-1)=e%(2^n-1) ∨ (d*e)%(2^n-1)=2^s%(2^n-1)
    (((Finset.Icc 1 (2^n-2)).filter (fun d => Nat.gcd d (2^n-1)=1 ∧ std d)).image
      (orbit n)).card = (if n%4=2 then 2*Nat.totient (n/2)+1 else if n%8=4 then 3 else 1)

/-- Differential moments vanish in the required combination on every classical
    unit orbit, and at least one derivative fiber reaches the lower bound. -/
def H3 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    let std : ℕ → Prop := fun d => ∃ e : ℕ, (e = (2^n-1)-1 ∨
          (n%4=2 ∧ ∃ k < n, Nat.gcd k n=2 ∧
            (e=2^k+1 ∨ e=2^(2*k)-2^k+1)) ∨
          (n%8=4 ∧ e=2^(2*(n/4))+2^(n/4)+1)) ∧
        ∃ s < n, (d*2^s)%(2^n-1)=e%(2^n-1) ∨ (d*e)%(2^n-1)=2^s%(2^n-1)
    ∀ d ∈ Finset.Icc 1 (2^n-2), Nat.gcd d (2^n-1)=1 → std d →
      (∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
        4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b}) ∧
      (∀ a : GaloisField 2 n, a ≠ 0 → (let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
    (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2)))

/-- A nonclassical unit with a fiber of size at least four gives a nonzero excess moment.
    This asks for a local obstruction to each individual exponent. -/
def H4 : Prop := ∀ n : ℕ, 12 ≤ n → Even n →
    letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
    let std : ℕ → Prop := fun d => ∃ e : ℕ, (e = (2^n-1)-1 ∨
          (n%4=2 ∧ ∃ k < n, Nat.gcd k n=2 ∧
            (e=2^k+1 ∨ e=2^(2*k)-2^k+1)) ∨
          (n%8=4 ∧ e=2^(2*(n/4))+2^(n/4)+1)) ∧
        ∃ s < n, (d*2^s)%(2^n-1)=e%(2^n-1) ∨ (d*e)%(2^n-1)=2^s%(2^n-1)
    ∀ d ∈ Finset.Icc 1 (2^n-2), Nat.gcd d (2^n-1)=1 → ¬std d →
      (∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
        4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b}) →
      ∃ a : GaloisField 2 n, a ≠ 0 ∧ ¬(let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
    (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2))

private theorem card_le_uniformity (n d : ℕ) (a b : GaloisField 2 n) (ha : a ≠ 0) :
    Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ diffUnif n d := by
  unfold diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

private theorem uniformity_le (n d c : ℕ)
    (h : ∀ a : GaloisField 2 n, a ≠ 0 → ∀ b : GaloisField 2 n,
      Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ c) :
    diffUnif n d ≤ c := by
  unfold diffUnif
  apply csSup_le
  · exact ⟨_, 1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    exact h a ha b

private theorem four_attained (n d : ℕ) (hu : diffUnif n d = 4) :
    ∃ a : GaloisField 2 n, a ≠ 0 ∧ ∃ b : GaloisField 2 n,
      4 ≤ Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} := by
  by_contra hnone
  have hsmall : diffUnif n d ≤ 3 := by
    apply uniformity_le
    intro a ha b
    by_contra hlt
    exact hnone ⟨a, ha, b, by omega⟩
  omega

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a401119.main := by
  intro h1 h2 h3 h4 n hn he
  classical
  letI : Fintype (GaloisField 2 n) := Fintype.ofFinite _
  let std : ℕ → Prop := fun d => ∃ e : ℕ, (e = (2^n-1)-1 ∨
          (n%4=2 ∧ ∃ k < n, Nat.gcd k n=2 ∧
            (e=2^k+1 ∨ e=2^(2*k)-2^k+1)) ∨
          (n%8=4 ∧ e=2^(2*(n/4))+2^(n/4)+1)) ∧
        ∃ s < n, (d*2^s)%(2^n-1)=e%(2^n-1) ∨ (d*e)%(2^n-1)=2^s%(2^n-1)
  let mom (d : ℕ) (a : GaloisField 2 n) : Prop := let m : GaloisField 2 n → ℤ := fun b => (Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} : ℤ);
    (∑ b, (m b)^3) + 8*(∑ b, m b) = 6*(∑ b, (m b)^2)
  have bridge (d : ℕ) (a : GaloisField 2 n) (ha : a ≠ 0) :
      mom d a ↔ ∀ b : GaloisField 2 n,
        Set.ncard {x : GaloisField 2 n | (x+a)^d+x^d=b} ≤ 4 := h1 _ d a ha
  have classify (d : ℕ) (hd : d ∈ Finset.Icc 1 (2^n-2)) (hu : Nat.gcd d (2^n-1)=1) :
      diffUnif n d=4 ↔ std d := by
    constructor
    · intro hun
      by_contra hns
      obtain ⟨a, ha, hbad⟩ := h4 n hn he d hd hu hns (four_attained n d hun)
      apply hbad
      exact (bridge d a ha).mpr fun b => (card_le_uniformity n d a b ha).trans hun.le
    · intro hstd
      obtain ⟨⟨a, ha, b, hl⟩, hgood⟩ := h3 n hn he d hd hu hstd
      apply le_antisymm
      · exact uniformity_le n d 4 (fun u h => (bridge d u h).mp (hgood u h))
      · exact hl.trans (card_le_uniformity n d a b ha)
  have hset : (Finset.Icc 1 (2^n-2)).filter (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4) =
      (Finset.Icc 1 (2^n-2)).filter (fun d => Nat.gcd d (2^n-1)=1 ∧ std d) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd, hu, hp⟩
      exact ⟨hd, hu, (classify d hd hu).mp hp⟩
    · rintro ⟨hd, hu, hp⟩
      exact ⟨hd, hu, (classify d hd hu).mpr hp⟩
  have hc : a n = (if n%4=2 then 2*Nat.totient (n/2)+1 else if n%8=4 then 3 else 1) := by
    unfold a
    rw [hset]
    exact h2 n hn he
  refine ⟨?_,?_,?_⟩
  · intro hr
    simpa only [hr, if_true] using hc
  · intro hr
    have hn4 : n%4≠2 := by omega
    simpa only [hn4,hr,if_false,if_true] using hc
  · intro hr
    have hn4 : n%4≠2 := by omega
    have hn8 : n%8≠4 := by omega
    simpa only [hn4,hn8,if_false] using hc

end OMA.R_oeis_a401119_R1
