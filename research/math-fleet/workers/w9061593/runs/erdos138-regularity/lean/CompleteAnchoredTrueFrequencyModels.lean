import AnchorCoveredTrueGeneratorCharts
import TrueOriginalScalarBohrCharts

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

set_option maxHeartbeats 2400000 in
/-- From the original separately Freiman domain alone, obtain local vertical
extensions at many directions, all their generators in a finite list of true
separately Freiman models, and a common original physical origin realizing
the full mixed differences on a positive family of height fibers. -/
theorem complete_anchored_true_frequency_models {I : Type*} {n p q : ℕ} [Fintype I] [Fact p.Prime] [Fact q.Prime]
    (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q)) {d : ℝ} (hd : 0 < d)
    (density : d ≤ 𝔼 z : ZMod p, 𝔼 w : Fin (n+1) → ZMod p, if (w,z) ∈ A then (1:ℝ) else 0)
    (horizontal : ∀ z i w, IsAddFreimanHom 2 {u | (Function.update w i u,z) ∈ A}
      Set.univ (fun u => F (Function.update w i u) z))
    (vertical : ∀ w, IsAddFreimanHom 2 {z | (w,z) ∈ A} Set.univ (F w)) :
    let μ₀ := d^(2^(n+1))
    let α := μ₀/4
    let η := (α/((n+1:ℕ):ℝ))^(n+1)
    let e := α^4*η^4
    let δ := e^2/32
    let τ := δ^4096*δ
    let ε := δ^4194304
    let N := ⌈16384/τ^8⌉₊
    let L := q/(512*N^14)
    let κ := (L:ℝ)/q
    let r := (κ/4)*(τ/2)
    1024*N^14 ≤ q →
    ∀ (axes : List (Equiv.Perm (Fin (n+1)))) (T v : ℕ), 0<T → 0<v →
      (v:ℝ) ≤ trueGeneratorMass ((e/16)^4096*(r^2/128)^2)
        ((T:ℝ)/Fintype.card (Fin (n+1) → ZMod p)) axes.length*Fintype.card (Fin (n+1) → ZMod p) →
    ∃ (B : Finset (Fin (n+1) → ZMod p)) (Λ : (Fin (n+1) → ZMod p) → Finset (AddChar (ZMod p) ℂ))
      (g : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q))
      (M : List (Finset (Fin (n+1) → ZMod p) × ((Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ)))
      (o : Fin (n+1) → ZMod p) (Z₀ : (Fin (n+1) → ZMod p) → Finset (ZMod p)),
      δ^463100 ≤ r ∧
      (3*κ/8)*((δ^8192/4)*(μ₀/2)*Fintype.card (Fin (n+1) → ZMod p)) < (B.card:ℝ)+T ∧
      (M.length:ℝ)*v*r^2 ≤ 1024*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ∧
      (∀ s ∈ M, v ≤ s.1.card ∧ ∀ j ∈ axes, FrequencyLines s.2 j s.1) ∧
      (∀ h ∈ B, ((Λ h).card:ℝ)*r^2 ≤ 1024 ∧ g h 0=0 ∧
        (∀ x ∈ complexBohr (Λ h) 1, ∀ y ∈ complexBohr (Λ h) 1, x+y ∈ complexBohr (Λ h) 1 →
          g h (x+y)=g h x+g h y) ∧
        ∀ χ ∈ Λ h, ∃ s ∈ M, h ∈ s.1 ∧ χ=s.2 h) ∧
      (1-8*ε)*r*p*B.card ≤ ∑ h ∈ B, ((Z₀ h).card:ℝ) ∧
      (∀ h ∈ B, ∀ z ∈ Z₀ h, ∀ U, (corner o h U,z) ∈ A) ∧
      ∀ h ∈ B, ∀ z ∈ Z₀ h, ∀ y ∈ Z₀ h, g h (z-y)=
        mixed (fun w => F w z) o h-mixed (fun w => F w y) o h := by
  classical
  intro μ₀ α η e δ τ ε N L κ r large axes T v tp vp floor
  have hm : 0<n+1 := Nat.succ_pos _
  obtain ⟨u,a,b,B,rf,dirs,original⟩ := true_original_scalar_bohr_charts hm A F hd density horizontal vertical large
  have coeff := genuine_original_mark_energy_range hm hd (physical_domain_density_le_one A density)
  have ep : 0<e := coeff.1
  have e1 : e≤1 := coeff.2
  have dp : 0<δ := div_pos (pow_pos ep _) (by norm_num)
  have d1 : δ≤1 := by
    have square : e^2 ≤ 1 := by simpa using pow_le_pow_left₀ ep.le e1 2
    dsimp only [δ]
    linarith
  have τp : 0<τ := mul_pos (pow_pos dp _) dp
  have τ1 : τ≤1 := by simpa only [mul_one] using mul_le_mul (pow_le_one₀ dp.le d1) d1 dp.le zero_le_one
  have np : 0<N := Nat.ceil_pos.mpr (div_pos (by norm_num) (pow_pos τp _))
  obtain ⟨lp,short,_,_⟩ := choose_original_scalar_window (pow_pos np 14) large
  have hit : (scalarWindow q L).Nonempty := card_pos.mp (by simpa only [scalar_window_size short] using lp)
  have pp : 0<(q:ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have κ1 : κ ≤ 1 := (div_le_one pp).mpr (by exact_mod_cast Nat.div_le_self q (512*N^14))
  have rp : 0<r := (pow_pos dp 463100).trans_le rf
  have r1 : r≤1 := by
    simpa only [mul_one] using mul_le_mul (show κ/4≤1 by linarith) (show τ/2≤1 by linarith) (by positivity : 0≤τ/2) zero_le_one
  have r2 : r^2 ≤ 1 := by simpa using pow_le_pow_left₀ rp.le r1 2
  have pe : 0<e/16 := by positivity
  have pg : 0<r^2/128 := by positivity
  have bound : (e/16)^4096*(r^2/128)^2 ≤ 1 := by
    simpa only [mul_one] using mul_le_mul (pow_le_one₀ pe.le (by linarith : e/16≤1))
      (pow_le_one₀ pg.le (by linarith : r^2/128≤1)) (by positivity : 0≤(r^2/128)^2) zero_le_one
  have data (i : B) := original i.val i.property
  choose w S Λ g rows using data
  let S' (h : Fin (n+1) → ZMod p) := if hi : h ∈ B then S ⟨h,hi⟩ else ∅
  let Λ' (h : Fin (n+1) → ZMod p) := if hi : h ∈ B then Λ ⟨h,hi⟩ else ∅
  let g' (h : Fin (n+1) → ZMod p) := if hi : h ∈ B then g ⟨h,hi⟩ else 0
  have rank (h) (hi : h ∈ B) : ((Λ' h).card:ℝ)*r^2 ≤ 1024 := by
    simpa only [Λ',dif_pos hi] using (rows ⟨h,hi⟩).2.2.1
  obtain ⟨B',M,o,Z₀,sub,num,cost,models,covered,physical,corners,marks⟩ :=
    anchor_covered_true_generator_charts A F u a b L hit B Λ' S' g' axes pe pg bound
      (fun h hi χ hc => by
        obtain ⟨probe,_,_,_,spectrum,_,_⟩ := rows ⟨h,hi⟩
        exact ⟨w ⟨h,hi⟩,probe,spectrum χ (by simpa only [Λ',dif_pos hi] using hc)⟩)
      rank (fun h hi => by simpa only [S',dif_pos hi] using (rows ⟨h,hi⟩).2.1)
      (fun h hi => by simpa only [S',g',dif_pos hi] using (rows ⟨h,hi⟩).2.2.2.2.2.2) tp vp floor
  refine ⟨B',Λ',g',M,o,Z₀,rf,dirs.trans_lt (by exact_mod_cast num),?_,?_,?_,physical,corners,marks⟩
  · exact cost.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_univ B) (by norm_num))
  · intro s hs
    exact ⟨(models s hs).1,(models s hs).2.1⟩
  · intro h hh
    have hi := sub hh
    obtain ⟨_,_,_,zero,_,add,_⟩ := rows ⟨h,hi⟩
    refine ⟨rank h hi,?_,?_,covered h hh⟩
    · simpa only [g',dif_pos hi] using zero
    · simpa only [Λ',g',dif_pos hi] using add

end E138Regularity.PhysicalProbeSampling
