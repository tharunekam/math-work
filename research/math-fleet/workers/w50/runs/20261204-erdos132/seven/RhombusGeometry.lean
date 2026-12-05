import RhombusCode
import ScaledIrrational
import SevenEdgeBridge

namespace Erdos132.Seven
open Finset Erdos132.PlanarGram
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

/-- The six extension codes induce the integer chart coordinates in RhombusCode. -/
theorem rhombus_code_chart (a b c d : ℝ)
    (h : (a=1 ∧ b=4 ∧ c=3 ∧ d=3) ∨
     (a=1 ∧ b=3 ∧ c=4 ∧ d=1) ∨
     (a=1 ∧ b=3 ∧ c=1 ∧ d=4) ∨
     (a=3 ∧ b=1 ∧ c=4 ∧ d=1) ∨
     (a=3 ∧ b=1 ∧ c=1 ∧ d=4) ∨
     (a=4 ∧ b=1 ∧ c=3 ∧ d=3)) :
    ∃ i : Fin 6, a-b+1=(rhombusX i : ℝ) ∧ d-c=(rhombusY i : ℝ) := by
  rcases h with h|h|h|h|h|h <;> obtain ⟨ha,hb,hc,hd⟩ := h
  · refine ⟨0, ?_, ?_⟩
    · change a-b+1 = ((-2 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((0 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨1, ?_, ?_⟩
    · change a-b+1 = ((-1 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((-3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨2, ?_, ?_⟩
    · change a-b+1 = ((-1 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨3, ?_, ?_⟩
    · change a-b+1 = ((3 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((-3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨4, ?_, ?_⟩
    · change a-b+1 = ((3 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((3 : ℤ) : ℝ)
      norm_num [hc,hd]
  · refine ⟨5, ?_, ?_⟩
    · change a-b+1 = ((4 : ℤ) : ℝ)
      norm_num [ha,hb]
    · change d-c = ((0 : ℤ) : ℝ)
      norm_num [hc,hd]

/-- Canonical chart for the complete seven-site configuration, indexed
by the three extension-code indices. -/
def rhombusSevenX (i j k : Fin 6) (v : Fin 7) : ℤ :=
  ![0,2,1,1,rhombusX i,rhombusX j,rhombusX k] v
def rhombusSevenY (i j k : Fin 6) (v : Fin 7) : ℤ :=
  ![0,0,3,-3,rhombusY i,rhombusY j,rhombusY k] v
def rhombusSevenNumerator (i j k : Fin 6) (u v : Fin 7) : ℤ :=
  3*(rhombusSevenX i j k u-rhombusSevenX i j k v)^2 +
    (rhombusSevenY i j k u-rhombusSevenY i j k v)^2

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rhombus_seven_slot_count :
    ∀ i j k : Fin 6, i≠j → i≠k → j≠k →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator j k≤48 →
      (univ.filter (fun e : Fin 21 =>
        rhombusSevenNumerator i j k (SevenBridge.edge e).1 (SevenBridge.edge e).2=36)).card=6 := by
  decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem rhombus_seven_unit_slot_count :
    ∀ i j k : Fin 6, i≠j → i≠k → j≠k →
      rhombusNumerator i j≤48 → rhombusNumerator i k≤48 →
      rhombusNumerator j k≤48 →
      (univ.filter (fun e : Fin 21 =>
        rhombusSevenNumerator i j k (SevenBridge.edge e).1 (SevenBridge.edge e).2=12)).card=12 := by
  decide

/-- The shortest length occurs on twelve of the twenty-one pairs and the
second length occurs on six. Both counts use the same integral chart. -/
theorem rhombus_seven_counts (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ z, z∈A ↔ ∃ i, p i=z)
    {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (hou : sqDist (p 0) (p 1)=a) (hov : sqDist (p 0) (p 2)=a)
    (huv : sqDist (p 1) (p 2)=a) (how : sqDist (p 0) (p 3)=a)
    (huw : sqDist (p 1) (p 3)=a) (hvw : sqDist (p 2) (p 3)=3*a)
    (lengths : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=3*a ∨ sqDist (p i) (p j)=a*y) :
    pairMultiplicity A (Real.sqrt a)=12 ∧ pairMultiplicity A (Real.sqrt (3*a))=6 := by
  classical
  let P := normalizePlane a ∘ p
  have Pi : Function.Injective P := (normalizePlane_injective ha).comp hp
  have unit {i j : Fin 7} (h : sqDist (p i) (p j)=a) :
      sqDist (P i) (P j)=1 := by
    change sqDist (normalizePlane a (p i)) (normalizePlane a (p j))=1
    rw [sqDist_normalize a ha.le,h,div_self ha.ne']
  have norm {i j : Fin 7} {c : ℝ} (h : sqDist (p i) (p j)=a*c) :
      sqDist (P i) (P j)=c := by
    change sqDist (normalizePlane a (p i)) (normalizePlane a (p j))=c
    rw [sqDist_normalize a ha.le,h,mul_comm a c,mul_div_cancel_right₀ _ ha.ne']
  have h01 := unit hou
  have h02 := unit hov
  have h12 := unit huv
  have h03 := unit how
  have h13 := unit huw
  have h23 := norm (show sqDist (p 2) (p 3)=a*3 by simpa only [mul_comm] using hvw)
  have allowed (i j : Fin 7) (h : i≠j) :
      sqDist (P i) (P j)=1 ∨ sqDist (P i) (P j)=3 ∨ sqDist (P i) (P j)=y := by
    rcases lengths i j h with h|h|h
    · exact Or.inl (unit h)
    · exact Or.inr (Or.inl (norm (by simpa only [mul_comm] using h)))
    · exact Or.inr (Or.inr (norm h))
  let U (z : Plane) := sqDist (P 0) z-sqDist (P 1) z+1
  let V (z : Plane) := sqDist (P 3) z-sqDist (P 2) z
  have metric (z t : Plane) : 3*(U z-U t)^2+(V z-V t)^2=12*sqDist z t :=
    rhombus_chart_metric (P 0) (P 1) (P 2) (P 3) z t h01 h02 h12 h03 h13 h23
  let e : Fin 3 → Fin 7 := ![4,5,6]
  have ei : Function.Injective e := by decide
  have code (i : Fin 3) : y=4 ∧ ∃ j : Fin 6,
      U (P (e i))=(rhombusX j : ℝ) ∧ V (P (e i))=(rhombusY j : ℝ) := by
    have hm := rhombus_chart_moments (P 0) (P 1) (P 2) (P 3) (P (e i))
      h01 h02 h12 h03 h13 h23
    have h0 : 0≠e i := by fin_cases i <;> decide
    have h1 : 1≠e i := by fin_cases i <;> decide
    have h2 : 2≠e i := by fin_cases i <;> decide
    have h3 : 3≠e i := by fin_cases i <;> decide
    obtain ⟨h4,ht⟩ := rhombus_code_table y _ _ _ _ hy
      (allowed 0 _ h0) (allowed 1 _ h1) (allowed 2 _ h2) (allowed 3 _ h3) hm.1 hm.2
    exact ⟨h4,rhombus_code_chart _ _ _ _ ht⟩
  have hy4 := (code 0).1
  choose idx hx hy' using fun i => (code i).2
  have ii : Function.Injective idx := by
    intro i j h
    have hU := (hx i).trans ((congrArg (fun n => (rhombusX n : ℝ)) h).trans (hx j).symm)
    have hV := (hy' i).trans ((congrArg (fun n => (rhombusY n : ℝ)) h).trans (hy' j).symm)
    have hm := metric (P (e i)) (P (e j))
    rw [hU,hV] at hm
    have hz : sqDist (P (e i)) (P (e j))=0 := by linarith
    exact ei (Pi (dist_eq_zero.mp ((sq_eq_zero_iff).mp hz)))
  have le4 (i j : Fin 3) (h : i≠j) : rhombusNumerator (idx i) (idx j)≤48 := by
    have hm := metric (P (e i)) (P (e j))
    rw [hx i,hx j,hy' i,hy' j] at hm
    have hv := allowed (e i) (e j) (ei.ne h)
    rw [hy4] at hv
    have hle : (rhombusNumerator (idx i) (idx j) : ℝ)≤48 := by
      simp only [rhombusNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      rcases hv with hv|hv|hv <;> linarith
    exact_mod_cast hle
  have sym (i j : Fin 7) : sqDist (P j) (P i)=sqDist (P i) (P j) := by
    simp only [sqDist,dist_comm (P j) (P i)]
  have zero (i : Fin 7) : sqDist (P i) (P i)=0 := by simp [sqDist]
  have coords (i : Fin 7) :
      U (P i)=(rhombusSevenX (idx 0) (idx 1) (idx 2) i : ℝ) ∧
      V (P i)=(rhombusSevenY (idx 0) (idx 1) (idx 2) i : ℝ) := by
    fin_cases i
    · norm_num [U,V,zero,sym 0 1,sym 0 3,sym 0 2,h01,h03,h02,rhombusSevenX,rhombusSevenY]
    · norm_num [U,V,zero,sym 1 3,sym 1 2,h01,h13,h12,rhombusSevenX,rhombusSevenY]
    · change U (P 2) = ((1 : ℤ) : ℝ) ∧ V (P 2) = ((3 : ℤ) : ℝ)
      dsimp only [U,V]
      rw [h02,h12,sym 2 3,h23,zero]
      norm_num
    · change U (P 3) = ((1 : ℤ) : ℝ) ∧ V (P 3) = ((-3 : ℤ) : ℝ)
      dsimp only [U,V]
      rw [h03,h13,h23,zero]
      norm_num
    · exact ⟨hx 0,hy' 0⟩
    · exact ⟨hx 1,hy' 1⟩
    · exact ⟨hx 2,hy' 2⟩
  have metric' (i j : Fin 7) :
      (rhombusSevenNumerator (idx 0) (idx 1) (idx 2) i j : ℝ)=12*sqDist (P i) (P j) := by
    simp only [rhombusSevenNumerator,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
    rw [← (coords i).1,← (coords j).1,← (coords i).2,← (coords j).2]
    exact metric _ _
  have frequency (t : ℝ) (K : ℤ) (ht : 0≤t) (hK : (K : ℝ)=12*t) :
      pairMultiplicity A (Real.sqrt (t*a)) =
        (univ.filter (fun e : Fin 21 => rhombusSevenNumerator (idx 0) (idx 1) (idx 2)
          (SevenBridge.edge e).1 (SevenBridge.edge e).2=K)).card := by
    rw [SevenBridge.pairMultiplicity_eq_edge_count A p hp hr]
    apply congrArg Finset.card
    ext e
    simp only [mem_filter,mem_univ,true_and]
    let i := (SevenBridge.edge e).1
    let j := (SevenBridge.edge e).2
    change dist (p i) (p j)=Real.sqrt (t*a) ↔
      rhombusSevenNumerator (idx 0) (idx 1) (idx 2) i j=K
    have hm := metric' i j
    change _ = 12*sqDist (normalizePlane a (p i)) (normalizePlane a (p j)) at hm
    rw [sqDist_normalize a ha.le] at hm
    constructor
    · intro h
      have hs : sqDist (p i) (p j)=t*a := by rw [sqDist,h,Real.sq_sqrt (mul_nonneg ht ha.le)]
      rw [hs,mul_div_cancel_right₀ _ ha.ne'] at hm
      exact_mod_cast hm.trans hK.symm
    · intro h
      rw [h] at hm
      have hs := (div_eq_iff ha.ne').mp (show sqDist (p i) (p j)/a=t by linarith only [hm,hK])
      simpa only [sqDist,Real.sqrt_sq dist_nonneg] using congrArg Real.sqrt hs
  have hf := frequency 1 12 (by norm_num) (by norm_num)
  simp only [one_mul] at hf
  constructor
  · rw [hf]
    exact rhombus_seven_unit_slot_count _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
      (ii.ne (by decide)) (le4 0 1 (by decide)) (le4 0 2 (by decide)) (le4 1 2 (by decide))
  · rw [frequency 3 36 (by norm_num) (by norm_num)]
    exact rhombus_seven_slot_count _ _ _ (ii.ne (by decide)) (ii.ne (by decide))
      (ii.ne (by decide)) (le4 0 1 (by decide)) (le4 0 2 (by decide)) (le4 1 2 (by decide))

/-- The ratio-three rhombus orbit cannot make its longer anchor distance
frequent. The full twenty-one-slot count is exactly six. -/
theorem rhombus_seven_bound (A : Finset Plane) (p : Fin 7 → Plane)
    (hp : Function.Injective p) (hr : ∀ z, z∈A ↔ ∃ i, p i=z)
    {a y : ℝ} (ha : 0<a) (hy : 3<y)
    (hou : sqDist (p 0) (p 1)=a) (hov : sqDist (p 0) (p 2)=a)
    (huv : sqDist (p 1) (p 2)=a) (how : sqDist (p 0) (p 3)=a)
    (huw : sqDist (p 1) (p 3)=a) (hvw : sqDist (p 2) (p 3)=3*a)
    (lengths : ∀ i j, i≠j → sqDist (p i) (p j)=a ∨
      sqDist (p i) (p j)=3*a ∨ sqDist (p i) (p j)=a*y) :
    pairMultiplicity A (Real.sqrt (3*a))=6 := by
  exact (rhombus_seven_counts A p hp hr ha hy hou hov huv how huw hvw lengths).2

end Erdos132.Seven
#print axioms Erdos132.Seven.rhombus_code_chart
#print axioms Erdos132.Seven.rhombus_seven_slot_count
#print axioms Erdos132.Seven.rhombus_seven_bound

#print axioms Erdos132.Seven.rhombus_seven_counts
