import WilsonLoopTransport
import WilsonOneLinkTranslation

noncomputable section
namespace W9061591.WilsonOrdered

open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open WilsonLocalEnergy

private theorem site_same {l : ℕ+} (x : Site l) (i : Axis) (k : ℕ) :
    stripSite x i k i = x i + (k : ZMod l.val) := by
  induction k with
  | zero => simp [stripSite]
  | succ k ih => simp [stripSite, Pi.add_apply, ih, add_assoc]

private theorem site_other {l : ℕ+} (x : Site l) {i j : Axis} (different : j ≠ i) (k : ℕ) :
    stripSite x i k j = x j := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stripSite, Pi.add_apply, different, ih]

private theorem first_link_separate {l : ℕ+} (x : Site l) (i : Axis) (k : ℕ) (hk : 0 < k)
    (small : k < l.val) : stripSite x i k i ≠ x i := by
  rw [site_same]
  intro e
  have z : (k : ZMod l.val) = 0 := add_left_cancel (a := x i) (by simpa only [add_zero] using e)
  exact (not_le_of_gt small) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k l.val).mp z))

private theorem prefix_agree {G : Type*} [Monoid G] (f v : ℕ → G) (m : ℕ)
    (agree : ∀ k < m, f k = v k) : «prefix» f m = «prefix» v m := by
  rw [← word_prefix f m, ← word_prefix v m]
  apply congrArg (word m)
  funext i
  exact agree i.val i.isLt

private theorem prefix_one_translation {G : Type*} [Monoid G] (a : G) (f v : ℕ → G)
    (m : ℕ) (pos : 0 < m) (first : f 0 = a * v 0)
    (rest : ∀ k, 0 < k → k < m → f k = v k) : «prefix» f m = a * «prefix» v m := by
  cases m with
  | zero => omega
  | succ k =>
    rw [← word_prefix f (k+1), ← word_prefix v (k+1)]
    change f 0 * word k (fun i => f i.succ.val) = a * (v 0 * word k (fun i => v i.succ.val))
    have tail : (fun i : Fin k => f i.succ.val) = (fun i : Fin k => v i.succ.val) :=
      funext fun i => rest i.succ.val (by simp) i.succ.isLt
    rw [first, tail, mul_assoc]

/-- With a fresh initial link, translating precisely that variable left translates the complete contour. -/
theorem rectangle_translate {g : GaugeGroup} {l : ℕ+} (x : Site l) (d : Directions)
    (w h : ℕ) (wp : 0 < w) (wle : w ≤ l.val) (hp : 0 < h) (hlt : h < l.val)
    (a : g.image) (U : Configuration g l) :
    rectangle x d w h (WilsonLocalEnergy.translate (x,d.val.1) a U) = a * rectangle x d w h U := by
  let V := WilsonLocalEnergy.translate (x,d.val.1) a U
  let top := stripSite x d.val.2 h
  have dirs : d.val.2 ≠ d.val.1 := ne_of_gt d.property
  have bottom : forward x d.val.1 w V = a * forward x d.val.1 w U := by
    apply prefix_one_translation _ _ _ _ wp
    · simp [stripSite,V,WilsonLocalEnergy.translate]
    · intro k kp kw
      have ne : (stripSite x d.val.1 k,d.val.1) ≠ (x,d.val.1) := fun e =>
        first_link_separate x d.val.1 k kp (kw.trans_le wle) (congrArg (fun z : Site l × Axis => z.1 d.val.1) e)
      simp only [V,WilsonLocalEnergy.translate,if_neg ne,one_mul]
  have across : forward top d.val.1 w V = forward top d.val.1 w U := by
    apply prefix_agree
    intro k _
    have ne : (stripSite top d.val.1 k,d.val.1) ≠ (x,d.val.1) := by
      intro e
      have ey := congrArg (fun z : Site l × Axis => z.1 d.val.2) e
      change stripSite top d.val.1 k d.val.2 = x d.val.2 at ey
      rw [site_other top dirs k] at ey
      exact first_link_separate x d.val.2 h hp hlt ey
    simp only [V,WilsonLocalEnergy.translate,if_neg ne,one_mul]
  have side (z : Site l) : forward z d.val.2 h V = forward z d.val.2 h U := by
    apply prefix_agree
    intro k _
    have ne : (stripSite z d.val.2 k,d.val.2) ≠ (x,d.val.1) := fun e => dirs (congrArg Prod.snd e)
    simp only [V,WilsonLocalEnergy.translate,if_neg ne,one_mul]
  change rectangle x d w h V = _
  rw [rectangle_sides,rectangle_sides, bottom, across, side, side]
  simp only [top,mul_assoc]

end W9061591.WilsonOrdered
end
