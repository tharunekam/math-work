/- Append after LowAmountsSuffix. This supplies the initial states in the
original, undivided currency used by pure_rich_offsets_shadow_bound. -/
namespace OMA.CoinAmountCount489584

open OMA.S_mo_489584 OMA.CoinAnalytic489584

def scaledInitial (R : ℕ → Multiset ℕ) (p X q : ℕ) : Finset ℕ :=
  ((Finset.range (X+1)).filter (fun n => (R (p*n)).card ≤ q)).image (p*·)

theorem mem_scaledInitial {R : ℕ → Multiset ℕ} {p X q s b : ℕ} (hp : 0 < p)
    (hs : p ∣ s) (hb : p ∣ b) (hX : s ≤ p*X) (hr : (R (s-b)).card ≤ q) :
    s-b ∈ scaledInitial R p X q := by
  obtain ⟨u,rfl⟩ := hs
  obtain ⟨v,rfl⟩ := hb
  have hu : u ≤ X := Nat.le_of_mul_le_mul_left hX hp
  refine Finset.mem_image.mpr ⟨u-v,Finset.mem_filter.mpr ⟨?_,?_⟩,Nat.mul_sub p u v⟩
  · exact Finset.mem_range.mpr (by omega)
  · simpa only [Nat.mul_sub] using hr

theorem card_scaledInitial {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n)) (p A X q : ℕ) (hp : 0 < p)
    (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s) :
    (scaledInitial R p X q).card ≤ (A+(denomPrefix {s | p*s ∈ S} X).card+1)^q :=
  Finset.card_image_le.trans (card_low_amounts p A X q hp hdiv R hR)

/-- Perfect H-th power cutoffs in the final contradiction require only
integer powers, regardless of the scale used to obtain the global bound. -/
theorem card_scaledInitial_at_power {S : Set ℕ} (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n)) (p A H C q Y : ℕ) (hp : 0 < p)
    (hH : 0 < H) (hY : 0 < Y) (hdiv : ∀ s ∈ S, A ≤ s → p ∣ s)
    (hcrit : ∀ X, (denomPrefix {s | p*s ∈ S} X).card^H ≤ C*(X+1)) :
    (scaledInitial R p (Y^H) q).card ≤ (A+2*C+2)^q*Y^q := by
  let m := (denomPrefix {s | p*s ∈ S} (Y^H)).card
  have hyp : 0 < Y^H := Nat.pow_pos hY
  have hc : 2*C ≤ (2*C+1)^H :=
    (Nat.le_succ _).trans (Nat.le_self_pow (by omega : H ≠ 0) _)
  have hm : m^H ≤ ((2*C+1)*Y)^H := calc
    _ ≤ C*(Y^H+1) := hcrit _
    _ ≤ C*(2*Y^H) := Nat.mul_le_mul_left _ (by omega)
    _ = (2*C)*Y^H := by ring
    _ ≤ (2*C+1)^H*Y^H := Nat.mul_le_mul_right _ hc
    _ = _ := (mul_pow _ _ _).symm
  have hm' : m ≤ (2*C+1)*Y := (Nat.pow_le_pow_iff_left (by omega : H ≠ 0)).mp hm
  have hA : A+1 ≤ (A+1)*Y := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (A+1) (show 1 ≤ Y by omega)
  have hb : A+m+1 ≤ (A+2*C+2)*Y := calc
    _ = (A+1)+m := by omega
    _ ≤ (A+1)*Y+(2*C+1)*Y := Nat.add_le_add hA hm'
    _ = _ := by ring
  calc
    _ ≤ (A+m+1)^q := card_scaledInitial R hR p A _ q hp hdiv
    _ ≤ ((A+2*C+2)*Y)^q := Nat.pow_le_pow_left hb _
    _ = _ := mul_pow _ _ _

end OMA.CoinAmountCount489584

#print axioms OMA.CoinAmountCount489584.mem_scaledInitial
#print axioms OMA.CoinAmountCount489584.card_scaledInitial
#print axioms OMA.CoinAmountCount489584.card_scaledInitial_at_power
