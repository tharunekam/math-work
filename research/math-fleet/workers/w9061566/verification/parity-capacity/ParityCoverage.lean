import CollisionBudgets

/-! Sharper parity capacities for finite additive bases and their lower prefixes. -/

open Finset

namespace Erdos28.ParityCoverage

def evenPart (T : Finset ℕ) := T.filter (fun x => x%2=0)
def oddPart (T : Finset ℕ) := T.filter (fun x => ¬x%2=0)

/-- Odd targets require an even and an odd summand. Pairs with both summands
strictly above half the target interval are unavailable. -/
theorem odd_capacity (T : Finset ℕ) (L : ℕ)
    (cov : ∀ s ≤ L, ∃ a ∈ T, ∃ b ∈ T, a+b=s) :
    (L+1)/2 + ((evenPart T).filter (L < 2*·)).card *
      ((oddPart T).filter (L < 2*·)).card ≤ (evenPart T).card * (oddPart T).card := by
  classical
  let E := evenPart T
  let O := oddPart T
  let E' := E.filter (L < 2*·)
  let O' := O.filter (L < 2*·)
  let U := (Finset.range ((L+1)/2)).image (fun j : ℕ => 2*j+1)
  let P := (E ×ˢ O) \ (E' ×ˢ O')
  let add (p : ℕ × ℕ) := p.1+p.2
  have hu : U.card=(L+1)/2 := by
    rw [show U.card=(Finset.range ((L+1)/2)).card from
      Finset.card_image_of_injective _ (fun a b (h : 2*a+1=2*b+1) => by omega)]
    simp
  have hmem (a b : ℕ) (ha : a ∈ T) (hb : b ∈ T) (he : a%2=0)
      (ho : ¬b%2=0) (sum : a+b≤L) : (a,b) ∈ P := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨ha,he⟩, Finset.mem_filter.mpr ⟨hb,ho⟩⟩,?_⟩
    intro high
    obtain ⟨ax,bx⟩ := Finset.mem_product.mp high
    have h1 : L<2*a := (Finset.mem_filter.mp ax).2
    have h2 : L<2*b := (Finset.mem_filter.mp bx).2
    omega
  have hcover : U ⊆ P.image add := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    have lt := Finset.mem_range.mp hj
    have hn' : 2*j+1 ≤ L := by omega
    obtain ⟨a,ha,b,hb,hs⟩ := cov _ hn'
    by_cases he : a%2=0
    · exact Finset.mem_image.mpr ⟨(a,b),hmem a b ha hb he (by omega) (by omega),hs⟩
    · exact Finset.mem_image.mpr ⟨(b,a),hmem b a hb ha (by omega) he (by omega),
        by change b+a=2*j+1; omega⟩
  have sub : E' ×ˢ O' ⊆ E ×ˢ O := by
    intro p hp
    obtain ⟨e,o⟩ := Finset.mem_product.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp e).1,(Finset.mem_filter.mp o).1⟩
  have count := (Finset.card_le_card hcover).trans Finset.card_image_le
  rw [hu] at count
  have avail := Finset.card_sdiff_add_card_eq_card sub
  change P.card + (E' ×ˢ O').card = (E ×ˢ O).card at avail
  rw [Finset.card_product,Finset.card_product] at avail
  change (L+1)/2 + E'.card * O'.card ≤ E.card * O.card
  omega

theorem four_mul_odd_target_count (S : Finset ℕ) (L : ℕ)
    (cov : ∀ s ≤ L, ∃ a ∈ S, ∃ b ∈ S, a+b=s) :
    4*((L+1)/2) ≤ (S.filter (· ≤ L)).card^2 := by
  classical
  let T := S.filter (· ≤ L)
  have ct : ∀ s ≤ L, ∃ a ∈ T, ∃ b ∈ T, a+b=s := by
    intro s hs
    obtain ⟨a,ha,b,hb,he⟩ := cov s hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,by omega⟩,b,Finset.mem_filter.mpr ⟨hb,by omega⟩,he⟩
  have h := odd_capacity T L ct
  have upper : (L+1)/2 ≤ (evenPart T).card*(oddPart T).card := by omega
  have split : (evenPart T).card + (oddPart T).card = T.card :=
    Finset.card_filter_add_card_filter_not _
  have amgm (e o : ℕ) : 4*(e*o) ≤ (e+o)^2 := by
    have v : 4*((e:ℤ)*o) ≤ ((e:ℤ)+o)^2 := by nlinarith [sq_nonneg ((e:ℤ)-o)]
    exact_mod_cast v
  change 4*((L+1)/2) ≤ T.card^2
  rw [←split]
  exact (Nat.mul_le_mul_left 4 upper).trans (amgm _ _)

theorem bounds_at_164_and_657 (S : Finset ℕ)
    (cov : ∀ s ≤ 657, ∃ a ∈ S, ∃ b ∈ S, a+b=s) :
    19 ≤ (S.filter (· ≤ 164)).card ∧ 37 ≤ S.card := by
  have h1 := four_mul_odd_target_count S 164 (fun n hn => cov n (by omega))
  have h2 := four_mul_odd_target_count S 657 cov
  have hs : (S.filter (· ≤ 657)).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
  norm_num at h1 h2
  constructor
  · by_contra! h
    have q := Nat.pow_le_pow_left (show (S.filter (· ≤ 164)).card ≤ 18 by omega) 2
    omega
  · by_contra! h
    have q := Nat.pow_le_pow_left (show (S.filter (· ≤ 657)).card ≤ 36 by omega) 2
    omega

end Erdos28.ParityCoverage

#print axioms Erdos28.ParityCoverage.odd_capacity
#print axioms Erdos28.ParityCoverage.bounds_at_164_and_657
