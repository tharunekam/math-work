import FormalConjectures.ErdosProblems.«203»
import AffineFiber
import SeventhPower

/-! A sufficient finite hybrid covering criterion for the canonical Erdős 203 declaration. -/

namespace Erdos203Work.WholeCover

open PeriodicDiagonal

private theorem fourth_grid (x D k l : ℕ) (hx : 5 ≤ x) (hD : 0 < D)
    (h4 : 4 ∣ D) (hk : k % 4 = 2) (hl : 4 ∣ l) :
    ¬ (2 ^ k * 3 ^ l * x ^ D + 1).Prime := by
  let y := 2 ^ (k / 4) * 3 ^ (l / 4) * x ^ (D / 4)
  have hD4 : 1 ≤ D / 4 := Nat.div_pos (Nat.le_of_dvd hD h4) (by decide)
  have hy2 : 2 ≤ y := by
    have h1 : 1 ≤ (2 : ℕ) ^ (k/4) * 3 ^ (l/4) :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
    have h2 := Nat.le_self_pow (show D/4 ≠ 0 by omega) x
    dsimp [y]; nlinarith
  have h2k : (2 : ℕ)^k = 4 * (2 ^ (k / 4)) ^ 4 := by
    conv_lhs => rw [show k = 4*(k/4)+2 by omega]
    rw [pow_add, mul_comm 4, pow_mul]; ring
  have h3l : (3 : ℕ)^l = (3 ^ (l / 4)) ^ 4 := by rw [← pow_mul, Nat.div_mul_cancel hl]
  have hxD : x^D = (x ^ (D / 4)) ^ 4 := by rw [← pow_mul, Nat.div_mul_cancel h4]
  have he : 2^k * 3^l * x^D + 1 = 4*y^4+1 := by
    simp only [y, mul_pow, h2k,h3l,hxD]; ring
  have hsub : 2*y+2 ≤ 2*y^2 := by nlinarith
  have hfac : 4*y^4+1 = (2*y^2-2*y+1)*(2*y^2+2*y+1) := by
    zify [show 2*y ≤ 2*y^2 by omega]; ring
  have hlt : 2*y^2-2*y+1 < 4*y^4+1 := by
    have : 2*y^2 < 4*y^4 := by nlinarith
    omega
  rw [he]
  intro hp
  have hd : 2*y^2-2*y+1 ∣ 4*y^4+1 := ⟨2*y^2+2*y+1,hfac⟩
  rcases hp.eq_one_or_self_of_dvd _ hd with h | h <;> omega

/-- The alternatives evaluated by the finite hybrid-cover search. -/
abbrev Alternative (D i j : ℕ) (rs : List AffineFiber) : Prop :=
  (∃ q : ℕ, 1 < q ∧ Odd q ∧ q ∣ D ∧ q ∣ i ∧ q ∣ j) ∨
  (4 ∣ D ∧ i % 4 = 2 ∧ 4 ∣ j) ∨ (∃ r ∈ rs, r.Hit i j)

/-- A complete finite table proves exactly the upstream assertion. Character
fibers are permitted to be oblique in the two exponent coordinates. -/
theorem exact_target_of_hybrid_torus (T D A x : ℕ) (rs : List AffineFiber)
    (hT : 0 < T) (hD : 0 < D) (hDT : D ∣ T) (hx : 5 ≤ x) (hcop : x.Coprime 6)
    (valid : ∀ r ∈ rs, r.Valid A (x ^ D) ∧ r.n ∣ T)
    (cover : ∀ i j : Fin T, Alternative D i.val j.val rs) : type_of% @Erdos203.erdos_203 := by
  refine ⟨x ^ D, hcop.pow_left D, ?_⟩
  intro k l
  let i : Fin T := ⟨k%T, Nat.mod_lt _ hT⟩
  let j : Fin T := ⟨l%T, Nat.mod_lt _ hT⟩
  have hki : k ≡ i.val [MOD T] := by simp [i,Nat.ModEq]
  have hlj : l ≡ j.val [MOD T] := by simp [j,Nat.ModEq]
  rcases cover i j with ⟨q,hq,ho,hqD,hqi,hqj⟩ | ⟨h4D,hki4,hlj4⟩ | ⟨r,hr,hphase⟩
  · have hqT := dvd_trans hqD hDT
    have hk : q ∣ k := (Nat.ModEq.dvd_iff (Nat.ModEq.of_dvd hqT hki) (dvd_refl _)).2 hqi
    have hl : q ∣ l := (Nat.ModEq.dvd_iff (Nat.ModEq.of_dvd hqT hlj) (dvd_refl _)).2 hqj
    obtain ⟨e,he⟩ := hqD
    have hepos : e ≠ 0 := by intro hz; rw [hz,Nat.mul_zero] at he; omega
    have hx2 : 2 ≤ x^e := (show 2 ≤ x by omega).trans (Nat.le_self_pow hepos x)
    have hpow : x^D = (x^e)^q := by rw [← pow_mul, he, Nat.mul_comm q e]
    rw [hpow]
    exact odd_power_grid (x^e) hx2 q hq ho k l hk hl
  · have h4T := dvd_trans h4D hDT
    have hk : k%4=2 := by
      calc
        k % 4 = i.val % 4 := Nat.ModEq.of_dvd h4T hki
        _ = 2 := hki4
    have hl : 4∣l := (Nat.ModEq.dvd_iff (Nat.ModEq.of_dvd h4T hlj) (dvd_refl _)).2 hlj4
    exact fourth_grid x D k l hx hD h4D hk hl
  · obtain ⟨hv,hn⟩ := valid r hr
    have he := ((Nat.ModEq.of_dvd hn hki).mul_left r.a).add ((Nat.ModEq.of_dvd hn hlj).mul_left r.b)
    exact (r.protected_of_hit hv (he.trans hphase)).nonprime (by positivity)

end Erdos203Work.WholeCover
