import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FourteenModel
import FleetResearch.W23.A401119.FourteenGold
import FleetResearch.W23.A401119.FourteenKasami
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_chart_6 : ∀ u : Fin 8, ∀ v : Fin 256, fourteenChart (fourteenChartIndex 6 u) v = true := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_chart_7 : ∀ u : Fin 8, ∀ v : Fin 256, fourteenChart (fourteenChartIndex 7 u) v = true := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem fourteen_modular_chart (u : Fin 64) (v : Fin 256) : fourteenChart u v = true := by
  have hh : ∀ i : Fin 8, ∀ j : Fin 8, ∀ w : Fin 256, fourteenChart (fourteenChartIndex i j) w = true := by
    intro i
    fin_cases i
    · exact fourteen_chart_0
    · exact fourteen_chart_1
    · exact fourteen_chart_2
    · exact fourteen_chart_3
    · exact fourteen_chart_4
    · exact fourteen_chart_5
    · exact fourteen_chart_6
    · exact fourteen_chart_7
  let i : Fin 8 := ⟨u.val/8,by omega⟩
  let j : Fin 8 := ⟨u.val%8,Nat.mod_lt _ (by decide)⟩
  have he : fourteenChartIndex i j = u := by
    apply Fin.ext
    change 8*(u.val/8)+u.val%8 = u.val
    omega
  rw [← he]
  exact hh i j v

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_bad_rep_nonzero : ∀ i : Fin 373, (fourteenBadRow i).1 ≠ 0 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_rows_checked_6 : ∀ v : Fin 47, fourteenRowCheck (fourteenRowIndex 6 v) = true := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_rows_checked_7 : ∀ v : Fin 47, fourteenRowCheck (fourteenRowIndex 7 v) = true := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem fourteen_rows_checked (i : Fin 373) : fourteenRowCheck i = true := by
  have h : ∀ u : Fin 8, ∀ v : Fin 47, fourteenRowCheck (fourteenRowIndex u v) = true := by
    intro u
    fin_cases u
    · exact fourteen_rows_checked_0
    · exact fourteen_rows_checked_1
    · exact fourteen_rows_checked_2
    · exact fourteen_rows_checked_3
    · exact fourteen_rows_checked_4
    · exact fourteen_rows_checked_5
    · exact fourteen_rows_checked_6
    · exact fourteen_rows_checked_7
  let u : Fin 8 := ⟨i.val/47,by omega⟩
  let v : Fin 47 := ⟨i.val%47,Nat.mod_lt _ (by decide)⟩
  have hi : fourteenRowIndex u v = i := by
    apply Fin.ext
    change (47*(i.val/47)+i.val%47)%373 = i.val
    have hi := i.isLt
    omega
  rw [← hi]
  exact h u v

end

section

open OMA.S_oeis_a401119

theorem fourteen_negative_bound (i : Fin 373) : 4 < diffUnif 14 (fourteenBadRow i).1 := by
  obtain ⟨z,hz⟩ := packed_model_exists_root_of_frob (n := 14) (red := 43)
    (by decide) fourteen_model_checks.1
  have ho := packed_model_order_of_certificates (by decide : 2 ≤ 14) z hz fourteen_model_checks.2.1
    (fun p hp hd => by
      obtain ⟨x,hx⟩ := fourteen_prime_index hp hd
      exact ⟨x,beq_iff_eq.mp (List.all_eq_true.mp fourteen_model_checks.2.2 (p,x) hx)⟩)
  have h := packed_collision_six z (by decide : 0 < 14) hz
    (packed_model_bijective (by decide) z hz ho).1 (fourteenBadRow i).2.2 (fourteen_rows_checked i)
  omega

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_good_arithmetic : ∀ p : Fin 13 × Fin 14,
    1 ≤ fourteenGoodCode p ∧ fourteenGoodCode p ≤ 16382 ∧ Nat.gcd (fourteenGoodCode p) 16383 = 1 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_good_rep_nonzero : ∀ i : Fin 13, fourteenPosRep i ≠ 0 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem fourteen_positive_bound (i : Fin 13) : diffUnif 14 (fourteenPosRep i) = 4 := by
  have h5 : diffUnif 14 5 = 4 := diffUnif_gold_of_gcd_two (k := 2) (by decide) (by decide)
  have h17 : diffUnif 14 17 = 4 := diffUnif_gold_of_gcd_two (k := 4) (by decide) (by decide)
  have h65 : diffUnif 14 65 = 4 := diffUnif_gold_of_gcd_two (k := 6) (by decide) (by decide)
  have h13 : diffUnif 14 13 = 4 := diffUnif_kasami_of_gcd_two (k := 2) (by decide) (by decide) (by decide)
  have h241 : diffUnif 14 241 = 4 := diffUnif_kasami_of_gcd_two (k := 4) (by decide) (by decide) (by decide)
  have h4033 : diffUnif 14 4033 = 4 := diffUnif_kasami_of_gcd_two (k := 6) (by decide) (by decide) (by decide)
  have h16382 : diffUnif 14 16382 = 4 := diffUnif_inverse (by decide) (by decide)
  fin_cases i
  · exact h5
  · exact h13
  · exact h17
  · exact h65
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 205) (r := 241) (j := 8)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans h241
  · exact h241
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 319) (r := 4033) (j := 8)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h4033
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 979) (r := 4033) (j := 2)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans h4033
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 1339) (r := 13) (j := 10)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans h13
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 2773) (r := 65) (j := 5)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans h65
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 2893) (r := 17) (j := 5)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans h17
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 3277) (r := 5) (j := 1)
      (by decide) (by decide) (by decide) (by decide) (Or.inr (by decide))).trans h5
  · exact (diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := 8191) (r := 16382) (j := 13)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))).trans h16382

end

section

open OMA.S_oeis_a401119

theorem fourteen_admissible_residues :
    (Finset.Icc 1 (2^14-2)).filter
      (fun d => Nat.gcd d (2^14-1)=1 ∧ diffUnif 14 d=4) = fourteenGoodResidues := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨hI,hc,hdu⟩ := Finset.mem_filter.mp hd
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
    change d ≤ 16382 at hhi
    let u : Fin 64 := ⟨d/256,by omega⟩
    let v : Fin 256 := ⟨d%256,Nat.mod_lt _ (by decide)⟩
    have he : 256*u.val+v.val = d := by change 256*(d/256)+d%256 = d; omega
    have hh := fourteen_modular_chart u v
    simp only [fourteenChart, decide_eq_true_eq, he] at hh
    have hx := hh hc
    by_cases hp : fourteenTag u v % 512 < 13
    · rw [if_pos hp] at hx
      exact Finset.mem_image.mpr ⟨(fourteenPosIndex (fourteenTag u v),fourteenShift (fourteenTag u v)),
        Finset.mem_univ _,hx.symm⟩
    · rw [if_neg hp] at hx
      have hsame := diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := d)
        (r := (fourteenBadRow (fourteenBadIndex (fourteenTag u v))).1)
        (j := (fourteenShift (fourteenTag u v)).val) (by decide) (by omega)
        (fourteen_bad_rep_nonzero _) (fourteenShift _).isLt hx
      have hno := fourteen_negative_bound (fourteenBadIndex (fourteenTag u v))
      omega
  · intro hd
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hlo,hhi,hc⟩ := fourteen_good_arithmetic p
    have he := diffUnif_eq_of_frobenius_or_inverse_residue (t := 14) (d := fourteenGoodCode p)
      (r := fourteenPosRep p.1) (j := p.2.val) (by decide) (by omega)
      (fourteen_good_rep_nonzero _) p.2.isLt (Or.inl rfl)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,hhi⟩,hc,he.trans (fourteen_positive_bound p.1)⟩

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_good_residues_card : fourteenGoodResidues.card = 182 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem fourteen_good_orbit_count : (fourteenGoodResidues.image (orbit 14)).card = 13 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem dimension_fourteen_exact : a 14 = 13 := by
  unfold a
  rw [fourteen_admissible_residues,fourteen_good_orbit_count]

end

section

open OMA.S_oeis_a401119

theorem fourteen_projection_mod_16383 {n d : ℕ} (hn : 0 < n) (hdiv : 14 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%16383 ∈ fourteenGoodResidues := by
  rw [← fourteen_admissible_residues]
  exact even_subfield_admissible_residue (by decide) hn (by decide) hdiv hd

end

end MathFleet.W23.A401119
