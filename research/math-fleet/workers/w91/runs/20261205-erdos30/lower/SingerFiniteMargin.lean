import SingerElementaryInterval
import SingerGapProfile
import SingerTriangularBlocks

/-! The short-gap profile supplies the finite strict spacing margin. -/

namespace W91.SingerFiniteMargin

open W91.SingerCyclicLags W91.SingerShortGapPairs W91.SingerGapProfile W91.SingerTriangularBlocks
open scoped BigOperators

/-- Apply the block sum to the actual counts of short gaps in an ordered cycle. -/
theorem represented_margin {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (m B : ℕ) (hl : 2≤m) (hu : m≤5000000) (hM : 2*m<M)
    (hB : m+1≤B) (hrep : ∀ d, 0<d → d≤m → ∃ i b : ZMod k, p (b+1)=p i+(d:ZMod M)) :
    (2*m)^2+5002*(2*m) < 10000*lowMass p B := by
  let f (h : ℕ) := (shortIndices p h).card
  have hcap (h : ℕ) (hh : h≤m) : 2*h≤f h*(f h+1) := by
    have hc := triangular hp h (by omega) (fun d hd hdh => hrep d hd (hdh.trans hh))
    rw [Nat.choose_two_right,Nat.add_sub_cancel] at hc
    have hz := (Nat.le_div_iff_mul_le (by decide : 0<2)).mp hc
    calc
      2*h = h*2 := Nat.mul_comm _ _
      _ ≤ (f h+1)*f h := hz
      _ = _ := Nat.mul_comm _ _
  have hb := finite_margin f m hl hu hcap
  have hsum : mass f m ≤ lowMass p B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hB) (fun _ _ _ => Nat.zero_le _)
  exact hb.trans_le (Nat.mul_le_mul_left 10000 hsum)

/-- Every ordered Singer ruler has the strict factor 15001/10000
through order ten million, including the parity endpoints and orders 2 and 3. -/
theorem singer_finite {q : ℕ} (hq : 2≤q) (hhi : q≤10000000)
    {p : ZMod (q+1) → ZMod (q^2+q+1)} (hp : ordered p) (hs : IsSidon (Set.range p)) :
    ∃ i, 15001*(q^2+q+1) < 10000*(q+1)*distance p i 1 := by
  classical
  obtain ⟨i,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun i => distance p i 1) Finset.univ_nonempty
  let G := distance p i 1
  have hcap (j : ZMod (q+1)) : distance p j 1≤G := hmax j (Finset.mem_univ _)
  obtain ⟨w,hw⟩ := W91.SingerElementaryInterval.singer_gap (by omega : 0<q) hp hs
  have hG := hcap w
  refine ⟨i,?_⟩
  change 15001*(q^2+q+1) < 10000*(q+1)*G
  by_cases small : q<4
  · rcases (show q=2 ∨ q=3 by omega) with rfl | rfl <;> omega
  let m := q/2
  let B := G+1-(q+1)
  let Q := lowMass p B
  have hm : 2≤m := by dsimp [m]; omega
  have hmhi : m≤5000000 := by dsimp [m]; omega
  have hband : q≤2*m+1 := by dsimp [m]; omega
  have hfloor : 2*m≤q := by dsimp [m]; omega
  have hB : m+1≤B := by dsimp [B,m]; omega
  have hsq : q≤q^2 := by simpa only [pow_two] using Nat.le_mul_self q
  have hsize : (q+1)*((q+1)-1)=(q^2+q+1)-1 := by simp only [Nat.add_sub_cancel]; ring
  have hmQ := represented_margin hp m B hm hmhi (by omega) hB (fun d hd hdm =>
    all_distances hp hs (by omega) hsize d hd (by omega))
  have hpol : q^2+q+1+5000≤(2*m)^2+5002*(2*m) := by
    have hb := Nat.pow_le_pow_left hband 2
    nlinarith only [hb,hband,hm]
  have hmargin : q^2+q+1+5000 < 10000*Q := hpol.trans_lt hmQ
  have hc0 := cap_with_profile hp hs (by omega) G hcap
  have hc : 2*((q^2+q+1)+Q)+(q+1)*q ≤ 2*((q+1)*G) := by
    simpa only [Nat.add_sub_cancel] using hc0
  have hcZ : 2*((q:ℤ)^2+q+1+Q)+(q+1)*q ≤ 2*((q+1)*(G:ℤ)) := by exact_mod_cast hc
  have hmZ : (q:ℤ)^2+q+1+5000 < 10000*(Q:ℤ) := by exact_mod_cast hmargin
  have hZ := W91.UniformSpacingBridge.singer_of_count (r := (q:ℤ)) (Q := (Q:ℤ)) (G := (G:ℤ))
    (by nlinarith only [hcZ]) (by nlinarith only [hmZ])
  have hn : 15001*(q*q+q+1)<10000*(q+1)*G := by exact_mod_cast hZ
  simpa only [pow_two] using hn

/-- A prime-power Singer ruler realizes the strict-ratio crop throughout the finite range. -/
theorem prime_power_interval_finite {q : ℕ} (hq : IsPrimePow q) (hhi : q≤10000000) :
    q+1 ≤ Finset.maxSidonSubsetCard
      (Finset.Icc 1 ((q^2+q+1)-15001*(q^2+q+1)/(10000*(q+1)))) := by
  obtain ⟨S,hc,hs⟩ := W91.Singer707Interval.prime_power_modular_ruler hq
  obtain ⟨p,hp,he⟩ := exists_ordered_labels S hc
  have hs' : IsSidon (Set.range p) := by rwa [he]
  obtain ⟨i,hi⟩ := singer_finite hq.two_le hhi hp hs'
  exact W91.CyclicGapInterval.ratio_crop S hc hs hp he i hi

end W91.SingerFiniteMargin
