import IndependentRankBlocks
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

set_option autoImplicit false

namespace A154258.ModularGap.RankBlocks

open Nat A154258.ModularGap.Arithmetic

/-- If a prime b occurs in rank block l, its finite state space imposes l ≤ b². -/
theorem rank_le_factor_square {b l : ℕ} (hb : b.Prime) (hl : l.Prime) (hsix : 6<l)
    (hd : b ∣ fib (2*l)) : l ≤ b^2 := by
  let _ : NeZero b := ⟨hb.ne_zero⟩
  let state (i : Fin l) : ZMod b × ZMod b :=
    ((fib (0+12*(i:ℕ)):ZMod b),(fib (0+12*(i:ℕ)+1):ZMod b))
  have rank (d : ℕ) (h : b ∣ fib d) := double_prime_index_dvd_of_common_zero hb hl hd h
  have inj : Function.Injective state := by
    intro i j eq
    by_contra ne
    have ine : (i:ℕ) ≠ (j:ℕ) := fun he => ne (Fin.ext he)
    have h0 := congrArg Prod.fst eq
    have h1 := congrArg Prod.snd eq
    have ih := i.isLt
    have jh := j.isLt
    rcases lt_or_gt_of_ne ine with ij | ji
    · exact distinct_twelve_states hl hsix rank 0 i j ij (by omega) ⟨h0,h1⟩
    · exact distinct_twelve_states hl hsix rank 0 j i ji (by omega) ⟨h0.symm,h1.symm⟩
  have h := Fintype.card_le_of_injective state inj
  simpa only [Fintype.card_fin,Fintype.card_prod,ZMod.card,pow_two] using h

/-- Each fixed set of residues has at most one copy in each consecutive block
of length l.  The inequality is valid also for l=0. -/
theorem range_modulus_card (X l : ℕ) (bad : Finset ℕ) :
    ((Finset.range X).filter (fun j => j%l ∈ bad)).card ≤ (X/l+1)*bad.card := by
  let f (j : ℕ) := (j/l,j%l)
  have maps : Set.MapsTo f (↑((Finset.range X).filter (fun j => j%l ∈ bad)) : Set ℕ)
      (↑((Finset.range (X/l+1)) ×ˢ bad) : Set (ℕ×ℕ)) := by
    intro j hj
    obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hj
    have le : j/l ≤ X/l := Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp hx))
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show j/l<X/l+1 by omega),hm⟩
  have inj : Set.InjOn f (↑((Finset.range X).filter (fun j => j%l ∈ bad)) : Set ℕ) := by
    intro i _ j _ heq
    have hd : i/l=j/l := congrArg Prod.fst heq
    have hr : i%l=j%l := congrArg Prod.snd heq
    calc
      i = i%l+l*(i/l) := (Nat.mod_add_div i l).symm
      _ = j%l+l*(j/l) := by rw [hd,hr]
      _ = j := Nat.mod_add_div j l
  have h := Finset.card_le_card_of_injOn f maps inj
  simpa only [Finset.card_product,Finset.card_range] using h

/-- Consecutive indices twelve apart have distinct Fibonacci values,
so at most one exact zero is discarded in any residual range. -/
theorem twelve_fib_injective (a : ℕ) : Function.Injective (fun j : ℕ => fib (a+12*j)) := by
  apply StrictMono.injective
  apply strictMono_nat_of_lt_succ
  intro j
  have positive := Nat.fib_pos.mpr (show 0<a+12*j+1 by omega)
  have step : fib (a+12*j)<fib (a+12*j+2) := by
    rw [Nat.fib_add_two]
    omega
  exact step.trans_le (Nat.fib_mono (by omega : a+12*j+2≤a+12*(j+1)))

#print axioms rank_le_factor_square
#print axioms range_modulus_card
#print axioms twelve_fib_injective

end A154258.ModularGap.RankBlocks
