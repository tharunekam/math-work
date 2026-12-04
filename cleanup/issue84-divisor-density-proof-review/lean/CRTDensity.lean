import CRTCells
import DensityMedian

/-! Exact independent densities for predicates of coprime periods. -/

open Filter
open scoped Topology

namespace A071324.CRT

noncomputable section

attribute [local instance] Classical.propDecidable

theorem periodCount_cast (q : ℕ) [NeZero q] (R : ZMod q → Prop) :
    A071324.Density.periodCount (fun k : ℕ => R (k : ZMod q)) q =
      Fintype.card {x : ZMod q // R x} := by
  classical
  unfold A071324.Density.periodCount
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun k _ => (k : ZMod q)) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  · intro k hk l hl he
    have hkq := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hlq := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    have hv := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt hkq, ZMod.val_natCast_of_lt hlq] using hv
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.val_lt,
      by simpa only [ZMod.natCast_zmod_val] using (Finset.mem_filter.mp hx).2⟩

theorem periodMean_cast (q : ℕ) [NeZero q] (R : ZMod q → Prop) :
    A071324.Density.periodMean (fun k : ℕ => R (k : ZMod q)) q =
      cellDensity q R := by
  simp only [A071324.Density.periodMean, periodCount_cast, cellDensity]

theorem periodic_cast (q : ℕ) (R : ZMod q → Prop) :
    Function.Periodic (fun k : ℕ => R (k : ZMod q)) q := by
  intro k
  simp

theorem tendsto_freq_cast (q : ℕ) (hq : 0 < q) (R : ZMod q → Prop) :
    letI : NeZero q := ⟨hq.ne'⟩
    Tendsto (A071324.Density.freq (fun k : ℕ => R (k : ZMod q))) atTop
      (𝓝 (cellDensity q R)) := by
  letI : NeZero q := ⟨hq.ne'⟩
  simpa only [periodMean_cast] using
    A071324.Density.tendsto_freq_periodic hq (periodic_cast q R)

theorem lift_periodic {P : ℕ → Prop} {q : ℕ} (hp : Function.Periodic P q) :
    (fun k : ℕ => P (k : ZMod q).val) = P := by
  funext k
  rw [ZMod.val_natCast, hp.map_mod_nat]

theorem cellDensity_lift {P : ℕ → Prop} {q : ℕ} [NeZero q]
    (hp : Function.Periodic P q) :
    cellDensity q (fun x : ZMod q => P x.val) =
      A071324.Density.periodMean P q := by
  rw [← periodMean_cast, lift_periodic hp]

theorem tendsto_freq_inter {P Q : ℕ → Prop} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : Function.Periodic P m)
    (hq : Function.Periodic Q n) (hc : m.Coprime n) :
    Tendsto (A071324.Density.freq (fun k => P k ∧ Q k)) atTop
      (𝓝 (A071324.Density.periodMean P m * A071324.Density.periodMean Q n)) := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let R : ZMod (m * n) → Prop := fun x =>
    P (ZMod.chineseRemainder hc x).1.val ∧ Q (ZMod.chineseRemainder hc x).2.val
  have he : (fun k : ℕ => R (k : ZMod (m*n))) = fun k => P k ∧ Q k := by
    funext k
    dsimp only [R]
    rw [cells_natCast]
    simp only [ZMod.val_natCast, hp.map_mod_nat, hq.map_mod_nat]
  have hd : cellDensity (m*n) R =
      A071324.Density.periodMean P m * A071324.Density.periodMean Q n := by
    change cellDensity (m*n) (fun x =>
      (fun y : ZMod m => P y.val) (ZMod.chineseRemainder hc x).1 ∧
      (fun y : ZMod n => Q y.val) (ZMod.chineseRemainder hc x).2) = _
    rw [cellDensity_mul hc, cellDensity_lift hp, cellDensity_lift hq]
  have h := tendsto_freq_cast (m*n) (Nat.mul_pos hm hn) R
  simpa only [he, hd] using h

end

end A071324.CRT
