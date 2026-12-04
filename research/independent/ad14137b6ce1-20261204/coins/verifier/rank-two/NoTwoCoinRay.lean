import CoinDifferenceBound
import SidonThin

namespace IndependentCoins489584.RankTwo

open Finset OMA.S_mo_489584

private theorem sums_two {S : Set ℕ} {X n : ℕ} {R : Multiset ℕ}
    (rep : IsRep S n R) (small : R.card≤2) (hn : n<X) :
    ∃ x∈insert 0 (below S X), ∃ y∈insert 0 (below S X), x+y=n := by
  rcases eq_or_lt_of_le small with two|lt
  · obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp two
    have hx := rep.1 x (by simp)
    have hy := rep.1 y (by simp)
    have sm : x+y=n := by simpa using rep.2
    exact ⟨x,mem_insert_of_mem (mem_below.mpr ⟨by omega,hx⟩),
      y,mem_insert_of_mem (mem_below.mpr ⟨by omega,hy⟩),sm⟩
  · rcases Nat.eq_zero_or_pos R.card with zero|pos
    · obtain rfl := Multiset.card_eq_zero.mp zero
      have sm : 0=n := by simpa using rep.2
      exact ⟨0,mem_insert_self ..,0,mem_insert_self ..,sm⟩
    · obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show R.card=1 by omega)
      have hx := rep.1 x (by simp)
      have sm : x=n := by simpa using rep.2
      exact ⟨x,mem_insert_of_mem (mem_below.mpr ⟨by omega,hx⟩),
        0,mem_insert_self ..,by omega⟩

/-- Every full positive-step progression contains a total that cannot be paid
with at most two coins. The initial term may be zero. -/
theorem no_two_coin_ray {S : Set ℕ} (hp : ∀ a∈S, 0<a)
    (gap : ∀ D : ℕ, ∃ a∈S, ∀ c∈S, a<c → a+D<c) (hu : UniqueSSR S)
    (c q : ℕ) (hq : 0<q)
    (ray : ∀ t : ℕ, ∃ R : Multiset ℕ, IsRep S (c+t*q) R ∧ R.card≤2) : False := by
  classical
  have d2 : DiffTwo S := fun _ hd F hF => difference_card_le_two hp gap hu hd F hF
  let C := c+4*q+2
  apply not_square_lower d2 (C := C) (by dsimp [C]; omega)
  intro z hz
  let X := (C*z)^2
  let W := (z+1)^2
  let A := insert 0 (below S X)
  have bound (t : ℕ) (ht : t<W) : c+t*q<X := by
    have wbd : W≤4*z^2 := calc
      _ ≤ (2*z)^2 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
    have cc : c≤c*z^2 := by
      simpa using Nat.mul_le_mul_left c (show 1≤z^2 from pow_pos hz _)
    calc
      c+t*q ≤ c*z^2+(4*z^2)*q := Nat.add_le_add cc (Nat.mul_le_mul_right q (ht.le.trans wbd))
      _ = (c+4*q)*z^2 := by ring
      _ < C^2*z^2 := Nat.mul_lt_mul_of_pos_right (by dsimp [C]; nlinarith) (pow_pos hz _)
      _ = X := by simp [X,mul_pow]
  let val (t : ℕ) := c+t*q
  have inject : Function.Injective val := by
    intro t u eq
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel eq)
  have included : (range W).image val ⊆ (A×ˢA).image (fun p => p.1+p.2) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    obtain ⟨R,hR,len⟩ := ray t
    obtain ⟨x,hx,y,hy,eq⟩ := sums_two hR len (bound t (mem_range.mp ht))
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,eq⟩
  have cards := (card_le_card included).trans card_image_le
  rw [card_image_of_injective _ inject,card_range,card_product] at cards
  have grow := card_insert_le 0 (below S X)
  change A.card≤(below S X).card+1 at grow
  have mid : (z+1)^2≤((below S X).card+1)^2 := by
    calc
      _ ≤ A.card^2 := by simpa [W,sq] using cards
      _ ≤ _ := Nat.pow_le_pow_left grow _
  change z≤(below S X).card
  by_contra! bad
  have reverse : ((below S X).card+1)^2<(z+1)^2 :=
    Nat.pow_lt_pow_left (by omega) (by decide)
  omega

end IndependentCoins489584.RankTwo

#print axioms IndependentCoins489584.RankTwo.no_two_coin_ray
