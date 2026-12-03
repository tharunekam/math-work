import DenseDouble

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

/-- First and second factorial moments of the unnormalized doubled-subset law. -/
def denseMoment (k g s : ℕ) : Prop :=
  let S := layerSupport k g s
  let W := layerWeight k g s
  (∑ u∈S,W u*u*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑ u∈S,W u*u)*((g:ℚ)-1)*((s:ℚ)-1)

/-- The sharp dense threshold gives the one-dimensional double-layer
certificate for every k,s and each of the finitely many small top sizes. -/
theorem dense_double_upper (k g s d : ℕ) (hg : 2≤g) (hsmall : g<40)
    (hs : 1≤s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d) := by
  let U := layerSupport k g s
  let W := layerWeight k g s
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  by_cases hd : d<2
  · intro t ht hu
    simp [doubleGap_zero_one g _ d (by omega) hd]
  by_cases high : 2*g<d
  · intro t ht _
    apply sum_nonneg
    intro u hu
    have hug : u≤g := (mem_filter.mp (ht hu)).2.1
    have h0 : (2*u).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    have h1 : (2*u-2).choose d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,h0,h1]
  let a := denseSlope g d
  let c : ℚ := d.choose 2
  let G : ℚ := (g:ℚ)-1
  let N : ℚ := (k:ℚ)+g-1
  let K : ℚ := (s:ℚ)-1
  let P := ∑ u∈U, W u*u
  let Q := ∑ u∈U, W u*u*((u:ℚ)-1)
  have hP : 0≤P := sum_nonneg fun u _ => mul_nonneg (hW u) (Nat.cast_nonneg u)
  have hG : 0≤G := by dsimp [G]; exact_mod_cast (show (0:ℤ)≤g-1 by omega)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (show (0:ℤ)< k+g-1 by omega)
  have hC : 0<c := by dsimp [c]; exact_mod_cast Nat.choose_pos (show 2≤d by omega)
  have hF := denseSlope_bound g d hg hsmall (by omega) (by omega)
  change c*17 ≤ a*(17+31*G) at hF
  have ha : 0≤a := nonneg_of_mul_nonneg_left ((by positivity : 0≤c*17).trans hF)
    (by positivity : 0<17+31*G)
  have hR : 31*N≤34*K := by
    have h := (Nat.cast_le (α:=ℚ)).mpr hdensity
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show 1≤k+g by omega),
      Nat.cast_sub hs,Nat.cast_add,Nat.cast_one,N,K] using h
  have hm : Q*N=P*G*K := hmoment
  have hQ : 31*P*G ≤ 34*Q := by
    apply le_of_mul_le_mul_right (a:=N) _ hN
    have h := mul_le_mul_of_nonneg_right hR (mul_nonneg hP hG)
    linear_combination h - 34*hm
  have hmass : 0≤∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c) := by
    have htotal : (∑ u∈U,(W u*(u:ℚ))*((2*u-1)*a-c)) = (P+2*Q)*a-P*c := by
      dsimp [P,Q]
      simp only [add_mul,sub_mul,sum_mul,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl
      intro u _
      ring
    rw [htotal]
    have h1 := mul_le_mul_of_nonneg_left hF hP
    have h2 := mul_le_mul_of_nonneg_right hQ ha
    linarith only [h1,h2]
  let B (u : ℕ) := (W u*(u:ℚ))*((2*u-1)*a-c)
  have HB : UpperMass U B := by
    apply upperMass_one_crossing U (fun u=>W u*u) (fun u=>(2*u-1)*a-c)
    · intro u _; exact mul_nonneg (hW u) (Nat.cast_nonneg _)
    · intro u _ v _ huv
      have h : (u:ℚ)≤v := by exact_mod_cast huv
      exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) ha) _
    · exact hmass
  let F (u : ℕ) : ℚ := ((2*u-2).choose (d-2):ℚ)/((g:ℚ)*c)
  have hgc : (0:ℚ)<g*c := by positivity
  have H := upperMass_mul (r:=F) HB (fun u _ => by dsimp [F]; positivity)
    (by
      intro u _ v _ huv
      apply (div_le_div_iff_of_pos_right hgc).mpr
      exact_mod_cast Nat.choose_le_choose (d-2) (show 2*u-2≤2*v-2 by omega))
  intro t ht hu
  refine (H t ht hu).trans_eq (sum_congr rfl ?_)
  intro u _
  have hf := doubleGap_factor g u d (by omega) (by omega)
  change (g:ℚ)*c*doubleGap g u d = _ at hf
  change F u*B u=W u*doubleGap g u d
  calc
    _ = W u*(((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*a-c))/((g:ℚ)*c) := by
      dsimp [F,B]; ring
    _ = W u*((g:ℚ)*c*doubleGap g u d)/((g:ℚ)*c) := by rw [hf]
    _ = _ := by field_simp

theorem dense_component_cert (k g s b : ℕ) (hg : 2≤g) (hsmall : g<40)
    (hs : 1≤s) (hdensity : 31*(k+g-1)≤34*(s-1)) (hmoment : denseMoment k g s) :
    ComponentCertificate k g 0 s b :=
  joint_of_double hg (dense_double_upper k g s · hg hsmall hs hdensity hmoment)

#print axioms dense_component_cert
end MO121687.Full
