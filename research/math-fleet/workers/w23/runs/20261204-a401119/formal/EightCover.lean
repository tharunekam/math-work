import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def eightResidual (i : Fin 4) : ℕ := ![7,11,13,43] i

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem eight_unit_cover : ∀ d : Fin 255, d.val.gcd 255=1 →
    (∃ j : Fin 4, d.val%15=2^j.val) ∨ orbit 8 d.val = orbit 8 254 ∨
    ∃ i : Fin 4, ∃ j : Fin 8,
      d.val=(2^j.val*eightResidual i)%255 ∨ (d.val*eightResidual i)%255=2^j.val := by
  decide +kernel

theorem eight_symmetry_preserves_du {d r j : ℕ} (hd : d≠0) (hr : r≠0) (hj : j < 8)
    (h : d=(2^j*r)%255 ∨ (d*r)%255=2^j) : diffUnif 8 d=diffUnif 8 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 8 r j (by decide) hr hd
  · have hs : j+(8-j)=8 := by omega
    have hp : (d*(2^(8-j)*r))%255=1 := by
      calc
        (d*(2^(8-j)*r))%255=((d*r)*2^(8-j))%255 := by ac_rfl
        _ = (((d*r)%255)*2^(8-j))%255 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h,←pow_add,hs]; decide
    exact (diffUnif_eq_of_mod_inverse 8 d (2^(8-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2:ℕ)≠0)) hr) hp).trans
        (diffUnif_frobenius 8 r (8-j))

theorem eight_orbit_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43)
    {d : ℕ} (hd : d ∈ Finset.Icc 1 254) (hu : d.gcd 255=1) (hf : diffUnif 8 d=4) :
    orbit 8 d=orbit 8 254 := by
  have hbounds := Finset.mem_Icc.mp hd
  have hlt : d<255 := by omega
  have hd0 : d≠0 := by omega
  obtain h | h | h := eight_unit_cover ⟨d,hlt⟩ hu
  · obtain ⟨j,hj⟩ := h
    have hbad := frobenius_subfield_obstruction (t:=4) (n:=8) (d:=d) (j:=j.val)
      (by decide) (by decide) (by decide) hd0 hj
    omega
  · exact h
  · obtain ⟨i,j,h⟩ := h
    have hp : ∀ k : Fin 4, eightResidual k ≠ 0 := by decide +kernel
    have hex : 4 < diffUnif 8 (eightResidual i) := by
      fin_cases i <;> first | exact h7 | exact h11 | exact h13 | exact h43
    have hs := eight_symmetry_preserves_du hd0 (hp i) j.isLt h
    omega

theorem eight_upper_of_four_witnesses (h7 : 4 < diffUnif 8 7) (h11 : 4 < diffUnif 8 11)
    (h13 : 4 < diffUnif 8 13) (h43 : 4 < diffUnif 8 43) : a 8 ≤ 1 := by
  classical
  let S := ((Finset.Icc 1 (2^8-2)).filter
    (fun d => Nat.gcd d (2^8-1)=1 ∧ diffUnif 8 d=4)).image (orbit 8)
  have hs : S ⊆ {orbit 8 254} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_singleton.mpr (eight_orbit_of_four_witnesses h7 h11 h13 h43 hr hc hf)
  change S.card ≤ 1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

end MathFleet.W23.A401119
