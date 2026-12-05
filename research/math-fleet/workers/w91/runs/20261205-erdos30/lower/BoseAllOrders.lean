import BoseShortCoverage
import BoseFiniteMargin
import FiniteSidonSpacing

namespace W91.BoseAllOrders

open W91.SingerCyclicLags W91.BoseShortCoverage

/-- All positive prime-power orders above two give an actual Bose ruler.
It represents every nonmultiple of q+1 and has a gap greater than
1.5001 times its mean spacing in the same cyclic labeling. -/
theorem prime_power_gap {q : ℕ} (hq : IsPrimePow q) (hgt : 2<q) :
    ∃ S : Finset (ZMod (q^2-1)), IsSidon (S : Set (ZMod (q^2-1))) ∧ S.card=q ∧ covers S q ∧
      ∃ p : ZMod q → ZMod (q^2-1), ordered p ∧ Set.range p=(S : Set (ZMod (q^2-1))) ∧
        ∃ i, 15001*(q^2-1)<10000*q*distance p i 1 := by
  let : NeZero q := ⟨by omega⟩
  have hsq : 1<q^2 := by nlinarith only [Nat.mul_le_mul (show 2≤q by omega) (show 2≤q by omega)]
  let : NeZero (q^2-1) := ⟨by omega⟩
  obtain ⟨a,e,ha,he,heq⟩ := (isPrimePow_nat_iff q).mp hq
  have hs : ∃ S : Finset (ZMod (q^2-1)), IsSidon (S : Set (ZMod (q^2-1))) ∧ S.card=q ∧ covers S q := by
    have hgt' : 2<a^e := by rwa [heq]
    simpa only [heq] using prime_power_ruler a e (q^2-1) ha he.ne' hgt' (by rw [heq])
  obtain ⟨S,hS,hc,hrep⟩ := hs
  refine ⟨S,hS,hc,hrep,?_⟩
  by_cases small : q≤10000000
  · obtain ⟨p,hp,hr⟩ := exists_ordered_labels S hc
    have hs' : IsSidon (Set.range p) := by rwa [hr]
    exact ⟨p,hp,hr,W91.BoseFiniteMargin.bose_finite hgt small hp hs' (ordered_rep hr hrep)⟩
  · have hmean : 10000000*q≤q^2-1 := by
      have hm := Nat.mul_le_mul_right q (show 10000001≤q by omega)
      rw [show 10000001*q=10000000*q+q by ring] at hm
      rw [pow_two]
      omega
    exact W91.FiniteSidonSpacing.finite_sidon_gap S hc hS (by omega) (Nat.sub_le _ _) hmean

end W91.BoseAllOrders
