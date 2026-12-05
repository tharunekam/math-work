import Singer707Ruler
import CyclicGapCropCore
import CanonicalLindstrom
import PrimePowerIntervals

/-! An all-orders Singer interval bound from the sum of distinct cyclic gaps. -/

namespace W91.SingerElementaryInterval

open W91.SingerCyclicLags
open scoped BigOperators

/-- The k distinct positive complementary gap lengths have sum at least k(k+1)/2. -/
theorem constant_cap {k M : ℕ} [NeZero k] [NeZero M] {p : ZMod k → ZMod M}
    (hp : ordered p) (hS : IsSidon (Set.range p)) (hk : 1 < k) (C : ℕ)
    (hc : ∀ i, distance p i 1 ≤ C) :
    k*(k+1)+2*M ≤ 2*(k*(C+1)) := by
  classical
  let g (i : ZMod k) := distance p i 1
  let f (i : ZMod k) := C+1-g i
  have hg : Function.Injective g := by
    intro i j h
    have he : (i,(0 : Fin 1))=(j,(0 : Fin 1)) := (lag_injective hp hS 1 hk) h
    exact congrArg Prod.fst he
  have hf : Function.Injective f := by
    intro i j h
    have hi : g i ≤ C := hc i
    have hj : g j ≤ C := hc j
    dsimp only [f] at h
    exact hg (by omega)
  have htri := W91.CanonicalLindstrom.sum_ge_tri (Finset.univ.image f) (fun x hx => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have hi : g i ≤ C := hc i
    dsimp only [f]
    omega)
  rw [Finset.card_image_of_injective _ hf,Finset.card_univ,ZMod.card,
    Finset.sum_image (fun _ _ _ _ h => hf h)] at htri
  have hmean : (∑ i : ZMod k, g i)=M := by
    simpa only [g,Nat.one_mul] using sum_distance hp 1 hk
  have hsum : (∑ i : ZMod k, f i) + (∑ i : ZMod k, g i) = k*(C+1) := calc
    _ = ∑ i : ZMod k, (f i+g i) := Finset.sum_add_distrib.symm
    _ = ∑ _i : ZMod k, (C+1) := Finset.sum_congr rfl (fun i _ => by
      have hi : g i ≤ C := hc i
      dsimp only [f]
      omega)
    _ = k*(C+1) := by simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  rw [hmean] at hsum
  omega

/-- Every Singer ruler, including the small prime-power orders, has a gap strictly
larger than three halves of its order q. -/
theorem singer_gap {q : ℕ} (hq : 0 < q) {p : ZMod (q+1) → ZMod (q^2+q+1)}
    (hp : ordered p) (hs : IsSidon (Set.range p)) :
    ∃ i, 3*q < 2*distance p i 1 := by
  by_contra! hall
  let C := 3*q/2
  have hc : ∀ i, distance p i 1 ≤ C := by
    intro i
    have h := hall i
    dsimp only [C]
    omega
  have htri := constant_cap hp hs (by omega) C hc
  have hdiv : 2*C ≤ 3*q := by dsimp only [C]; omega
  have hupper : 2*((q+1)*(C+1)) ≤ (q+1)*(3*q+2) := calc
    _ = (q+1)*(2*C+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left (q+1) (by omega)
  nlinarith only [htri,hupper]

/-- For every prime power q the integer interval [1,q²−⌊q/2⌋+1] contains a Sidon
set of q+1 marks. The witness is the merged upstream Singer difference set for Erdős 707. -/
theorem prime_power_interval {q : ℕ} (hq : IsPrimePow q) :
    q+1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 (q^2-q/2+1)) := by
  obtain ⟨S,hc,hs⟩ := W91.Singer707Interval.prime_power_modular_ruler hq
  obtain ⟨p,hp,he⟩ := exists_ordered_labels S hc
  have hpos : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) hq.two_le
  have hs' : IsSidon (Set.range p) := by rwa [he]
  obtain ⟨i,hi⟩ := singer_gap hpos hp hs'
  have hcrop := W91.CyclicGapInterval.crop_at_gap S hs hp he i
  rw [hc] at hcrop
  have hsq : q ≤ q^2 := by simpa only [pow_two] using Nat.le_mul_self q
  exact hcrop.trans (W38.PrimePowerIntervals.max_interval_mono (by omega))

end W91.SingerElementaryInterval
