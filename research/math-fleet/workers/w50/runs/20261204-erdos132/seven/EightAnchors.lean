import RhombusGeometry
import CenteredTriangleCode
import AnchorRatios
import ScaledSquare
import ThreeReindex

namespace Erdos132.Seven
open Erdos132.PlanarGram
open scoped Classical

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
/-- No four distinct codes of the unit rhombus can have all distances
bounded by the diameter. The two compatible triples are the two arms. -/
theorem rhombus_no_four_codes :
    ∀ i j k l : Fin 6, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator i l≤48 → rhombusNumerator j k≤48 →
      rhombusNumerator j l≤48 → rhombusNumerator k l≤48 → False := by
  decide

/-- Unit rhombus with four further sites: exact code obstruction.
No multiplicity or finite-board hypothesis is needed. -/
theorem unit_rhombus_eight_impossible (o u v w : Plane) (p : Fin 4 → Plane)
    (pi : Function.Injective p) {y : ℝ} (hy : 3<y)
    (hou : sqDist o u=1) (hov : sqDist o v=1) (huv : sqDist u v=1)
    (how : sqDist o w=1) (huw : sqDist u w=1) (hvw : sqDist v w=3)
    (codes : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)=1 ∨ sqDist q (p i)=3 ∨ sqDist q (p i)=y)
    (diam : ∀ i j, i≠j → sqDist (p i) (p j)≤y) : False := by
  let U (z : Plane) := sqDist o z-sqDist u z+1
  let V (z : Plane) := sqDist w z-sqDist v z
  have metric (z t : Plane) : 3*(U z-U t)^2+(V z-V t)^2=12*sqDist z t :=
    rhombus_chart_metric o u v w z t hou hov huv how huw hvw
  have code (i : Fin 4) : y=4 ∧ ∃ j : Fin 6,
      U (p i)=(rhombusX j : ℝ) ∧ V (p i)=(rhombusY j : ℝ) := by
    have hm := rhombus_chart_moments o u v w (p i) hou hov huv how huw hvw
    obtain ⟨h4,ht⟩ := rhombus_code_table y _ _ _ _ hy
      (codes i o (by simp)) (codes i u (by simp))
      (codes i v (by simp)) (codes i w (by simp)) hm.1 hm.2
    exact ⟨h4,rhombus_code_chart _ _ _ _ ht⟩
  have hy4 := (code 0).1
  choose idx hx hv using fun i => (code i).2
  have ii : Function.Injective idx := by
    intro i j h
    have hU := (hx i).trans ((congrArg (fun n => (rhombusX n : ℝ)) h).trans (hx j).symm)
    have hV := (hv i).trans ((congrArg (fun n => (rhombusY n : ℝ)) h).trans (hv j).symm)
    have hm := metric (p i) (p j)
    rw [hU,hV] at hm
    have hz : sqDist (p i) (p j)=0 := by linarith
    exact pi (dist_eq_zero.mp ((sq_eq_zero_iff).mp hz))
  have bound (i j : Fin 4) (h : i≠j) : rhombusNumerator (idx i) (idx j)≤48 := by
    have hm := metric (p i) (p j)
    rw [hx i,hx j,hv i,hv j] at hm
    have hd := diam i j h
    rw [hy4] at hd
    have hle : (rhombusNumerator (idx i) (idx j) : ℝ)≤48 := by
      simp only [rhombusNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      linarith
    exact_mod_cast hle
  exact rhombus_no_four_codes _ _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
    (ii.ne (by decide)) (ii.ne (by decide)) (ii.ne (by decide)) (ii.ne (by decide))
    (bound 0 1 (by decide)) (bound 0 2 (by decide)) (bound 0 3 (by decide))
    (bound 1 2 (by decide)) (bound 1 3 (by decide)) (bound 2 3 (by decide))

/-- A two-length triangle with two equal sides of squared length a and
third side 3a determines every point by its three distances. -/
theorem centered_anchor_unique (o u v z t : Plane) {a : ℝ}
    (ha : 0<a) (hou : sqDist o u=a) (hov : sqDist o v=a) (huv : sqDist u v=3*a)
    (h0 : sqDist o z=sqDist o t) (h1 : sqDist u z=sqDist u t)
    (h2 : sqDist v z=sqDist v t) : z=t := by
  have h := pair_residual o u v z t
  rw [hou,hov,huv,h0,h1,h2] at h
  simp only [residual,ipCode,sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,
    zero_mul,zero_add,add_zero,sub_zero,zero_sub,neg_eq_zero] at h
  have hp : 0<4*a*a-(a+a-3*a)^2 := by nlinarith
  have hz : sqDist z t=0 := (mul_eq_zero.mp h).resolve_left hp.ne'
  exact dist_eq_zero.mp ((sq_eq_zero_iff).mp hz)

/-- Only three codes can extend a centered equilateral triangle.
The code index is a finite pigeonhole certificate, independent of the
distances between the four proposed extensions. -/
theorem centered_eight_impossible (o u v w : Plane) (p : Fin 4 → Plane)
    (pi : Function.Injective p) {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (hou : sqDist o u=a) (hov : sqDist o v=a) (how : sqDist o w=a)
    (huv : sqDist u v=3*a) (huw : sqDist u w=3*a) (hvw : sqDist v w=3*a)
    (codes : ∀ i, ∀ q ∈ ([o,u,v,w] : List Plane),
      sqDist q (p i)/a=1 ∨ sqDist q (p i)/a=3 ∨ sqDist q (p i)/a=y) :
    False := by
  classical
  let U (j : Fin 3) : ℝ := if j=2 then y else 1
  let V (j : Fin 3) : ℝ := if j=1 then y else 1
  have code (i : Fin 4) : ∃ j : Fin 3,
      sqDist o (p i)/a=1 ∧ sqDist u (p i)/a=U j ∧ sqDist v (p i)/a=V j := by
    have hm := scaled_centered_triangle_moments o u v w (p i) ha hou hov how huv huw hvw
    obtain ⟨ht,_,h⟩ := centered_triangle_code y _ _ _ _ hy
      (codes i o (by simp)) (codes i u (by simp)) (codes i v (by simp))
      (codes i w (by simp)) hm.1 hm.2
    rcases h with ⟨hd,he,hf⟩|⟨hd,he,hf⟩|⟨hd,he,hf⟩
    · exact ⟨0,ht,by simpa [U] using hd,by simpa [V] using he⟩
    · exact ⟨1,ht,by simpa [U] using hd,by simpa [V] using he⟩
    · exact ⟨2,ht,by simpa [U] using hd,by simpa [V] using he⟩
  choose idx h0 h1 h2 using code
  have ii : Function.Injective idx := by
    intro i j h
    have eqdist (q : Plane) (c : ℝ)
        (hi : sqDist q (p i)/a=c) (hj : sqDist q (p j)/a=c) :
        sqDist q (p i)=sqDist q (p j) :=
      ((div_eq_iff ha.ne').mp hi).trans ((div_eq_iff ha.ne').mp hj).symm
    have eo := eqdist o 1 (h0 i) (h0 j)
    have eu := eqdist u (U (idx i)) (h1 i) (by rw [h]; exact h1 j)
    have ev := eqdist v (V (idx i)) (h2 i) (by rw [h]; exact h2 j)
    exact pi (centered_anchor_unique o u v (p i) (p j) ha hou hov huv eo eu ev)
  have hc := Fintype.card_le_of_injective idx ii
  norm_num at hc

/-- Four anchors omitting the largest distance cannot coexist with four
other points of the same three-distance spectrum. This is independent of
multiplicity and is the local geometric part of the eight-site proof. -/
theorem four_anchor_eight_impossible (q p : Fin 4 → Plane)
    {a x y : ℝ} (ha : 0 < a) (hx : 1 < x) (hy : x < y)
    (pi : Function.Injective p)
    (anchor : ∀ i j, i ≠ j → sqDist (q i) (q j) = a ∨ sqDist (q i) (q j) = a*x)
    (crossing : ∀ i j, sqDist (q j) (p i) = a ∨ sqDist (q j) (p i) = a*x ∨
      sqDist (q j) (p i) = a*y)
    (inside : ∀ i j, i ≠ j → sqDist (p i) (p j) = a ∨
      sqDist (p i) (p j) = a*x ∨ sqDist (p i) (p j) = a*y) : False := by
  classical
  let e : Fin 3 → Fin 4 := fun i => ⟨i.val, by omega⟩
  have ei : Function.Injective e := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun k : Fin 4 => k.val) h
  let P := p ∘ e
  have Pi : Function.Injective P := pi.comp ei
  let lab (i j : Fin 4) : Bool := decide (sqDist (q i) (q j) ≠ a)
  have labels (i j : Fin 4) (ne : i ≠ j) :
      sqDist (q i) (q j) = a * Erdos132.FiveColors.weight (lab i j) x := by
    rcases anchor i j ne with h|h
    · simp [lab,h,Erdos132.FiveColors.weight]
    · have hn : sqDist (q i) (q j) ≠ a := by rw [h]; nlinarith
      simp [lab,hn,Erdos132.FiveColors.weight,h]
  rcases four_anchor_ratios q lab ha hx labels with h2|h3|hr|hg
  · apply ratio_two_seven_impossible q P ha (h2 ▸ hy) Pi
    · intro i j ne
      simpa [h2,mul_comm] using anchor i j ne
    · intro i j
      simpa only [P,Function.comp_apply,sqDist,dist_comm (q j) (p (e i)),h2,mul_comm a 2]
        using crossing (e i) j
    · intro i j ne
      change sqDist (p (e i)) (p (e j)) ≤ a*y
      rcases inside (e i) (e j) (ei.ne ne) with h|h|h <;> nlinarith
  · have hy3 : 3 < y := h3 ▸ hy
    have a3 (i j : Fin 4) (ne : i ≠ j) :
        sqDist (q i) (q j) = a ∨ sqDist (q i) (q j) = 3*a := by
      simpa [h3,mul_comm] using anchor i j ne
    obtain ⟨σ,_,h01,h02,h03,h23,pattern⟩ := reindex_ratio_three q ha a3
    let Q := q ∘ σ
    have codes (i j : Fin 4) : sqDist (Q j) (p i)/a=1 ∨
        sqDist (Q j) (p i)/a=3 ∨ sqDist (Q j) (p i)/a=y := by
      change sqDist (q (σ j)) (p i)/a=1 ∨
        sqDist (q (σ j)) (p i)/a=3 ∨ sqDist (q (σ j)) (p i)/a=y
      rcases crossing i (σ j) with h|h|h
      · exact Or.inl (by rw [h,div_self ha.ne'])
      · exact Or.inr (Or.inl (by rw [h,h3,mul_comm a 3,mul_div_cancel_right₀ _ ha.ne']))
      · exact Or.inr (Or.inr (by rw [h,mul_comm a y,mul_div_cancel_right₀ _ ha.ne']))
    rcases pattern with ⟨h12,h13⟩|⟨h12,h13⟩
    · let N := normalizePlane a
      have norm {u v : Plane} {t : ℝ} (h : sqDist u v = a*t) :
          sqDist (N u) (N v) = t := by
        change sqDist (normalizePlane a u) (normalizePlane a v)=t
        rw [sqDist_normalize a ha.le,h,mul_comm a t,mul_div_cancel_right₀ _ ha.ne']
      have unit {u v : Plane} (h : sqDist u v=a) : sqDist (N u) (N v)=1 :=
        norm (by simpa using h)
      apply unit_rhombus_eight_impossible (N (Q 0)) (N (Q 1)) (N (Q 2)) (N (Q 3))
        (N ∘ p) ((normalizePlane_injective ha).comp pi) hy3
        (unit h01) (unit h02) (unit h12) (unit h03) (unit h13)
        (norm (h23.trans (mul_comm 3 a)))
      · intro i z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        obtain ⟨j,hj⟩ : ∃ j : Fin 4, N (Q j)=z := by
          rcases hz with h|h|h|h
          · exact ⟨0,h.symm⟩
          · exact ⟨1,h.symm⟩
          · exact ⟨2,h.symm⟩
          · exact ⟨3,h.symm⟩
        rw [← hj]
        change sqDist (normalizePlane a (Q j)) (normalizePlane a (p i))=1 ∨
          sqDist (normalizePlane a (Q j)) (normalizePlane a (p i))=3 ∨
          sqDist (normalizePlane a (Q j)) (normalizePlane a (p i))=y
        simp only [sqDist_normalize a ha.le]
        exact codes i j
      · intro i j ne
        change sqDist (normalizePlane a (p i)) (normalizePlane a (p j)) ≤ y
        rw [sqDist_normalize a ha.le]
        apply (div_le_iff₀ ha).mpr
        rcases inside i j ne with h|h|h <;> nlinarith
    · apply centered_eight_impossible (Q 0) (Q 1) (Q 2) (Q 3) p pi ha hy3
        h01 h02 h03 h12 h13 h23
      intro i z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with h|h|h|h
      · simpa only [h] using codes i 0
      · simpa only [h] using codes i 1
      · simpa only [h] using codes i 2
      · simpa only [h] using codes i 3
  · apply irrational_ratio_seven_impossible q P ha hx hy _ Pi anchor
      (fun i j => crossing (e i) j) (fun i j ne => inside (e i) (e j) (ei.ne ne))
    left
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))
    rw [hr]
    nlinarith
  · apply irrational_ratio_seven_impossible q P ha hx hy _ Pi anchor
      (fun i j => crossing (e i) j) (fun i j ne => inside (e i) (e j) (ei.ne ne))
    right
    have h := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
    rw [hg]
    nlinarith

end Erdos132.Seven
#print axioms Erdos132.Seven.rhombus_no_four_codes
#print axioms Erdos132.Seven.unit_rhombus_eight_impossible
#print axioms Erdos132.Seven.centered_anchor_unique
#print axioms Erdos132.Seven.centered_eight_impossible

#print axioms Erdos132.Seven.four_anchor_eight_impossible
