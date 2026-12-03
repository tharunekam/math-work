import TopQOne
import TopOrder
import RoundedMixture
import Mathlib.Tactic.IntervalCases
import TopMoments
/- Source DenseScalar.lean -/

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

private def denseCheck (g d : ℕ) : Bool := decide (
  17*d*(d-1)*g^d + 2*g*g^d*(17+31*(g-1)) ≤
  2*(g*(g-1)^d+d*g^d)*(17+31*(g-1)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
private theorem denseTable :
    (List.range 38).all (fun i => (List.range (2*(i+2)-1)).all
      (fun j => denseCheck (i+2) (j+2))) = true := by decide

private theorem denseCheck_true (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    denseCheck g d = true := by
  have h := List.all_eq_true.mp denseTable (g-2) (List.mem_range.mpr (by omega))
  have he : g-2+2=g := by omega
  rw [he] at h
  have h' := List.all_eq_true.mp h (d-2) (List.mem_range.mpr (by omega))
  simpa [show d-2+2=d by omega] using h'

/-- The unnormalized slope g p^d - g + d. -/
def denseSlope (g d : ℕ) : ℚ := (g:ℚ)*(misses g)^d-g+d

theorem twice_choose (n : ℕ) (hn : 1≤n) :
    ((n.choose 2:ℚ)*2) = (n:ℚ)*(n-1) := by
  have h := Nat.add_one_mul_choose_eq (n-1) 1
  rw [Nat.sub_add_cancel hn,Nat.choose_one_right] at h
  have hh : (n.choose 2:ℚ)*2=(n:ℚ)*((n-1:ℕ):ℚ) := by exact_mod_cast h.symm
  simpa only [Nat.cast_sub hn,Nat.cast_one] using hh

theorem denseSlope_bound (g d : ℕ) (hg : 2≤g) (hg' : g<40) (hd : 2≤d) (hd' : d≤2*g) :
    (d.choose 2:ℚ)*17 ≤ denseSlope g d*(17+31*((g:ℚ)-1)) := by
  have h := of_decide_eq_true (denseCheck_true g d hg hg' hd hd')
  have hd1 : 1≤d := by omega
  have hg1 : 1≤g := by omega
  have HH : 17*(d:ℚ)*(d-1)*(g:ℚ)^d + 2*g*(g:ℚ)^d*(17+31*(g-1)) ≤
      2*(g*((g:ℚ)-1)^d + d*(g:ℚ)^d)*(17+31*(g-1)) := by
    have HH := (Nat.cast_le (α:=ℚ)).mpr h
    push_cast [Nat.cast_sub hd1,Nat.cast_sub hg1] at HH
    exact HH
  have HG : (0:ℚ)<g := by positivity
  have Hgp : (0:ℚ)<(g:ℚ)^d := pow_pos HG _
  have HM : misses g * (g:ℚ)=g-1 := by unfold misses hit; field_simp
  have hm : (misses g)^d*(g:ℚ)^d=((g:ℚ)-1)^d := by rw [←mul_pow,HM]
  apply le_of_mul_le_mul_right (a:=(g:ℚ)^d) _ Hgp
  unfold denseSlope
  have h₂ := twice_choose d hd1
  linear_combination (norm := ring_nf) HH/2 + (17/2)*(g:ℚ)^d*h₂ -
    (g:ℚ)*(17+31*(g-1))*hm
  exact le_rfl

/-- An increasing scalar factor with nonnegative total signed mass
gives nonnegative mass to every upper set of a linearly ordered grid. -/
theorem upperMass_one_crossing {α : Type*} [LinearOrder α] (s : Finset α) (w f : α → ℚ)
    (hw : ∀ i∈s,0≤w i) (hf : MonotoneOn f (s:Set α)) (htot : 0≤∑i∈s,w i*f i) :
    UpperMass s (fun i=>w i*f i) := by
  classical
  intro t ht hu
  by_cases h : ∃ i∈t,f i<0
  · obtain ⟨i,hi,hneg⟩ := h
    have H : ∑j∈s\t,w j*f j ≤ 0 := by
      apply sum_nonpos
      intro j hj
      obtain ⟨hjs,hjt⟩ := mem_sdiff.mp hj
      have hji : j ≤ i := le_of_not_ge fun hij => hjt (hu hi hjs hij)
      exact mul_nonpos_of_nonneg_of_nonpos (hw _ hjs) ((hf hjs (ht hi) hji).trans hneg.le)
    have hsum := sum_sdiff ht (f:=fun j=>w j*f j)
    linarith
  · push Not at h
    exact sum_nonneg fun i hi => mul_nonneg (hw _ (ht hi)) (h i hi)

#print axioms denseSlope_bound
#print axioms upperMass_one_crossing
end MO121687.Full
/- Source DenseDouble.lean -/

namespace MO121687.Full
open Finset MO121687.TopHinge MO121687.TopOrder

def doubleGain (g u d : ℕ) : ℚ :=
  (1-(u:ℚ)/g)*((2*u).choose d:ℚ) + ((u:ℚ)/g)*((2*u-2).choose d:ℚ)

def doubleGap (g u d : ℕ) : ℚ :=
  ((2*u).choose d:ℚ)*(misses g)^d-doubleGain g u d

private theorem doubleGain_convolution (g u v d : ℕ) :
    TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, doubleGain g u ij.1*singleGain g v ij.2 := by
  have ha (i : Bool) : 2*i.toNat≤2*u ∨ bernMass g u i=0 := by
    cases i <;> by_cases hu : u=0 <;> simp [bernMass,hu] <;> omega
  have hb (i : Bool) : i.toNat ≤ v ∨ bernMass g v i=0 := by
    cases i <;> by_cases hv : v=0 <;> simp [bernMass,hv] <;> omega
  rw [show TopHinge.gain univ (fourMass g u v) (slots 0) (2*u+v) d =
      ∑ ij ∈ antidiagonal d, TopHinge.gain univ (bernMass g u) (fun i => 2*i.toNat) (2*u) ij.1 *
        TopHinge.gain univ (bernMass g v) Bool.toNat v ij.2 from
      gain_independent_layers _ _ _ _ _ _ _ ha hb]
  apply sum_congr rfl
  intro ij hij
  simp [TopHinge.gain,bernMass,doubleGain,singleGain]
  ring

theorem doubleGap_zero_one (g u d : ℕ) (hg : 0<g) (hd : d<2) : doubleGap g u d=0 := by
  by_cases hu : u=0
  · subst u
    interval_cases d <;> simp [doubleGap,doubleGain]
  have hu2 : 2≤2*u := by omega
  interval_cases d
  · unfold doubleGap doubleGain; simp
  · simp only [doubleGap,doubleGain,pow_one,Nat.choose_one_right,Nat.cast_mul,Nat.cast_ofNat,
      Nat.cast_sub hu2]
    unfold misses hit
    field_simp
    ring

private theorem pascal_twice (m k : ℕ) :
    (m+2).choose (k+2)+m.choose k = m.choose (k+2)+2*(m+1).choose (k+1) := by
  simp only [Nat.choose_succ_succ,Nat.succ_eq_add_one]
  rw [show k+1+1=k+2 by omega]
  omega

theorem doubleGap_factor (g u d : ℕ) (hg : 0<g) (hd : 2≤d) :
    (g:ℚ)*(d.choose 2:ℚ)*doubleGap g u d =
      ((2*u-2).choose (d-2):ℚ)*(u:ℚ)*((2*u-1)*denseSlope g d-(d.choose 2:ℚ)) := by
  by_cases hu : u=0
  · subst u
    have H : Nat.choose 0 d=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [doubleGap,doubleGain,H]
  have hu2 : 2≤2*u := by omega
  have hpas : ((2*u).choose d:ℚ) + ((2*u-2).choose (d-2):ℚ) =
      ((2*u-2).choose d:ℚ)+2*((2*u-1).choose (d-1):ℚ) := by
    have h := pascal_twice (2*u-2) (d-2)
    rw [show 2*u-2+2=2*u by omega,show d-2+2=d by omega,show 2*u-2+1=2*u-1 by omega,
      show d-2+1=d-1 by omega] at h
    exact_mod_cast h
  have hder : 2*(u:ℚ)*((2*u-1).choose (d-1):ℚ) = ((2*u).choose d:ℚ)*(d:ℚ) := by
    have h := Nat.add_one_mul_choose_eq (2*u-1) (d-1)
    rw [show 2*u-1+1=2*u by omega,show d-1+1=d by omega] at h
    exact_mod_cast h
  have hdelta : (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) =
      (d:ℚ)*((2*u).choose d:ℚ)-u*((2*u-2).choose (d-2):ℚ) := by
    linear_combination (u:ℚ)*hpas+hder
  have hstep : (g:ℚ)*doubleGap g u d = denseSlope g d*((2*u).choose d:ℚ) -
      u*((2*u-2).choose (d-2):ℚ) := by
    calc
      _ = (g:ℚ)*((misses g)^d-1)*((2*u).choose d:ℚ) +
        (u:ℚ)*(((2*u).choose d:ℚ)-((2*u-2).choose d:ℚ)) := by
          unfold doubleGap doubleGain
          field_simp
          ring
      _ = _ := by rw [hdelta]; unfold denseSlope; ring
  have HC : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) = (u:ℚ)*(2*u-1)*((2*u-2).choose (d-2):ℚ) := by
    have h : ((2*u).choose d:ℚ)*(d.choose 2:ℚ) =
      ((2*u).choose 2:ℚ)*((2*u-2).choose (d-2):ℚ) := by exact_mod_cast Nat.choose_mul (n:=2*u) hd
    have htwo := twice_choose (2*u) (by omega)
    push_cast at htwo
    rw [h]
    linear_combination ((2*u-2).choose (d-2):ℚ)*htwo/2
  linear_combination (d.choose 2:ℚ)*hstep+denseSlope g d*HC

/-- Pointwise convolution lifts the one-dimensional double-layer upper-set
comparison to the two independent layers of a complete q=0 component. -/
theorem joint_of_double {k g s b : ℕ} (hg : 2≤g)
    (hdbl : ∀ d, UpperMass (layerSupport k g s) (fun u=>layerWeight k g s u*doubleGap g u d)) :
    ComponentCertificate k g 0 s b := by
  intro d _ t ht hupper
  let U := layerSupport k g s
  let V := layerSupport k g b
  let W := layerWeight k g s
  let Z := layerWeight k g b
  let p := misses g
  have hW (u) : 0≤W u := by dsimp [W,layerWeight]; positivity
  have hZ (v) : 0≤Z v := by dsimp [Z,layerWeight]; positivity
  have hp := misses_nonneg g (by omega)
  have hg' : (0:ℚ)<g := by positivity
  have hOne (e) : UpperMass V (fun v=>Z v*((v.choose e:ℚ)*p^e)-Z v*singleGain g v e) := by
    intro T hT _
    exact sum_nonneg fun v _ => sub_nonneg.mpr
      (mul_le_mul_of_nonneg_left (singleGain_le g v e (by omega)) (hZ _))
  have hD (e) : UpperMass U (fun u=>W u*(((2*u).choose e:ℚ)*p^e)-W u*doubleGain g u e) := by
    simpa only [doubleGap,mul_sub] using hdbl e
  let A (ij : ℕ × ℕ) (z : ℕ × ℕ) :=
    (W z.1*(((2*z.1).choose ij.1:ℚ)*p^ij.1))*(Z z.2*((z.2.choose ij.2:ℚ)*p^ij.2)) -
    (W z.1*doubleGain g z.1 ij.1)*(Z z.2*singleGain g z.2 ij.2)
  have hA (ij : ℕ × ℕ) : UpperMass (grid k g s b) (A ij) := by
    apply upperMass_product (hD _) (hOne _)
    · intro u hu
      have hgu : u≤g := (Finset.mem_filter.mp hu).2.1
      have huq : (u:ℚ)≤g := by exact_mod_cast hgu
      have h : 0≤1-(u:ℚ)/g := sub_nonneg.mpr ((div_le_one hg').mpr huq)
      apply mul_nonneg (hW u)
      unfold doubleGain
      positivity
    · intro v _
      exact mul_nonneg (hZ v) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _))
  have he (z : ℕ × ℕ) : gridWeight k g s b z * localGap g (totalSlots 0 g z.1 z.2) d 0 z.1 z.2 =
      ∑ ij∈antidiagonal d,A ij z := by
    rw [localGap,show totalSlots 0 g z.1 z.2=2*z.1+z.2 by simp [totalSlots],
      doubleGain_convolution,Nat.add_choose_eq,Nat.cast_sum,sum_mul,mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro ij hij
    have h := mem_antidiagonal.mp hij
    rw [←h,pow_add,Nat.cast_mul]
    dsimp [A,W,Z,p,gridWeight]
    ring
  simp_rw [he]
  rw [sum_comm]
  exact sum_nonneg fun ij _ => hA ij t ht hupper

#print axioms doubleGap_factor
#print axioms joint_of_double
end MO121687.Full
/- Source DenseMoments.lean -/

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
/- Source DenseComplete.lean -/

namespace MO121687.Full
open Finset

theorem layer_denseMoment (k g s : ℕ) (hg : 2≤g) (hs : 2≤s) : denseMoment k g s := by
  let n := k+g
  let W := layerWeight k g s
  let U := layerSupport k g s
  let H := (n-1).choose (s-1)
  let K := (n-2).choose (s-2)
  have h1 : (∑u∈U,W u*(u:ℚ)) = (g:ℚ)*H := by
    simpa only [Nat.choose_one_right] using (layerWeight_moment k g s 1 (by omega) (by omega))
  have h2 := layerWeight_moment k g s 2 hs hg
  have hQ : (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1)) = (g:ℚ)*(g-1)*K := by
    have hterm (u : ℕ) : W u*(u:ℚ)*((u:ℚ)-1) = (W u*(u.choose 2:ℚ))*2 := by
      cases u with
      | zero => simp
      | succ u => linear_combination -(W (u+1))*twice_choose (u+1) (by omega)
    simp_rw [hterm]
    change (∑ u∈layerSupport k g s,layerWeight k g s u*(u.choose 2:ℚ)*2) = _
    rw [←sum_mul,h2]
    linear_combination (K:ℚ)*twice_choose g (by omega)
  have hrat : ((n:ℚ)-1)*(K:ℚ) = (H:ℚ)*((s:ℚ)-1) := by
    have h := Nat.add_one_mul_choose_eq (n-2) (s-2)
    have hn : 2≤n := by dsimp [n]; omega
    rw [show n-2+1=n-1 by omega, show s-2+1=s-1 by omega] at h
    have hz : ((n-1:ℕ):ℚ)*(K:ℚ) = (H:ℚ)*((s-1:ℕ):ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 1≤s by omega),
      Nat.cast_one] using hz
  change (∑u∈U,W u*(u:ℚ)*((u:ℚ)-1))*((k:ℚ)+g-1) =
    (∑u∈U,W u*(u:ℚ))*((g:ℚ)-1)*((s:ℚ)-1)
  rw [hQ,h1]
  have hN : (n:ℚ) = (k:ℚ)+g := by simp [n]
  rw [←hN]
  linear_combination (g:ℚ)*((g:ℚ)-1)*hrat

theorem dense_zero_certificate {k g s b : ℕ} (hg : 2≤g) (hsmall : g<40)
    (hdensity : 31*(k+g-1) ≤ 34*(s-1)) : ComponentCertificate k g 0 s b := by
  have hs : 2≤s := by omega
  exact dense_component_cert k g s b hg hsmall (by omega) hdensity (layer_denseMoment k g s hg hs)

#print axioms dense_zero_certificate
end MO121687.Full
