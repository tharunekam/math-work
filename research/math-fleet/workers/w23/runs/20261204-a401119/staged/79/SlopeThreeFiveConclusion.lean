import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.SlopeThreeCore
import FleetResearch.W23.A401119.SlopeFiveTrace
import FleetResearch.W23.A401119.SlopeFiveCircle
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K] [CharP K 2]

/-- Every nontrivial circle coordinate has absolute-trace-one reciprocal. -/
theorem normOneCoord_asTrace_inverse {w : K} {m : ℕ} (hw : w^(2^m+1)=1) (hw1 : w≠1) :
    asTraceSum m (normOneCoord w)⁻¹=1 := by
  let h:=normOneCoord w
  have hy : (w/h)^(2^m)=w/h+1 ∧ (w/h)^2+w/h=(h⁻¹)^2 :=
    normOneCoord_quadratic_root hw hw1
  have hs : (asTraceSum m h⁻¹)^2=1 := calc
    (asTraceSum m h⁻¹)^2=asTraceSum m ((h⁻¹)^2) := (asTraceSum_square m h⁻¹).symm
    _=asTraceSum m ((w/h)^2+w/h) := by rw [hy.2]
    _=(w/h)^(2^m)+w/h := asTraceSum_artinSchreier m (w/h)
    _=1 := by rw [hy.1,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  by_contra he
  exact normOneLift_denom_ne_zero he (by rw [hs,CharTwo.add_self_eq_zero])

/-- Exact image of the circle-coordinate map in the quadratic extension.
Both the base subfield and its absolute trace are expressed using powers in
the same canonical GaloisField as the original conjecture. -/
theorem exists_normOneCoord_iff {m : ℕ} (hm : 0 < m) (h : GaloisField 2 (m+m)) :
    (∃ w : GaloisField 2 (m+m), w^(2^m+1)=1 ∧ w≠1 ∧ normOneCoord w=h) ↔
      h≠0 ∧ h^(2^m)=h ∧ asTraceSum m h⁻¹=1 := by
  constructor
  · rintro ⟨w,hw,hw1,rfl⟩
    exact ⟨normOneCoord_ne_zero (normOneCircle_ne_zero hw) hw1,normOneCoord_fixed hw,
      normOneCoord_asTrace_inverse hw hw1⟩
  · rintro ⟨hh,hfix,htrace⟩
    have hinv : (h⁻¹)^(2^m)=h⁻¹ := by rw [inv_pow,hfix]
    have hc : ((h⁻¹)^2)^(2^m)=(h⁻¹)^2 := calc
      ((h⁻¹)^2)^(2^m) = ((h⁻¹)^(2^m))^2 := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
      _ = _ := by rw [hinv]
    have hzero := asTraceSum_double_of_fixed hc
    obtain ⟨y,hy⟩ := (galoisField_artinSchreier_iff (n:=m+m) (by omega) ((h⁻¹)^2)).mpr hzero
    have he : y^(2^m)+y=1 := calc
      y^(2^m)+y=asTraceSum m (y^2+y) := (asTraceSum_artinSchreier m y).symm
      _=1 := by rw [hy,asTraceSum_square,htrace,one_pow]
    have hyq : y^(2^m)=y+1 := calc
      y^(2^m)=(y^(2^m)+y)+y := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
      _=y+1 := by rw [he,add_comm]
    exact normOneCoord_of_quadratic_root hh hfix hyq hy

/-- Each admissible h supplies a trace-one x and explicit square-ratio
parameter w, in the required canonical extension. These are the hypotheses
of trace_one_minus_niho_derivative. -/
theorem exists_trace_one_pair_of_asTrace {m : ℕ} (hm : 0 < m) {h : GaloisField 2 (m+m)}
    (hh : h≠0) (hfix : h^(2^m)=h) (htr : asTraceSum m h⁻¹=1) :
    ∃ x w : GaloisField 2 (m+m), normOneCoord w=h ∧ w^(2^m+1)=1 ∧ w≠1 ∧
      x=normOneLift w ∧ x^(2^m)=x+1 ∧ w^2=(x+1)/x := by
  obtain ⟨w,hw,hw1,hc⟩ := (exists_normOneCoord_iff hm h).mpr ⟨hh,hfix,htr⟩
  obtain ⟨hx,hr⟩ := normOneLift_trace_and_ratio hw hw1
  exact ⟨normOneLift w,w,hc,hw,hw1,rfl,hx,hr⟩

end

section

theorem fixed_trace_one_pair_disjoint {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    {x y : K} (hx : x^(2^m)=x) (hy : y^(2^m)=y+1) : x≠y ∧ x≠y+1 := by
  have hne : y≠y+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show y+0=y+1 by rw [add_zero]; exact e))
  constructor
  · intro e
    rw [e,hy] at hx
    exact hne hx.symm
  · intro e
    have hy' : (y+1)^(2^m)=y := by
      rw [add_pow_char_pow,one_pow,hy,CharTwo.add_cancel_right]
    rw [e,hy'] at hx
    exact hne hx

/-- The exact mixed-pair lower bound underlying the computational trace-one slice.
A base inverse pair and two distinct same-output circle coordinates already give
six full-field inputs; two base pairs at output one need just one circle pair. -/
theorem mixed_base_circle_pair_bound {n m t k l : ℕ} (hm : 2≤ m) (ht : 0 < t)
    (base : Fin k → GaloisField 2 n) (w : Fin l → GaloisField 2 n) (b : GaloisField 2 n)
    (hfix : ∀ i, (base i)^(2^m)=base i)
    (hbase : ∀ i j, base i=base j ∨ base i=base j+1 → i=j)
    (hcircle : ∀ i, (w i)^(2^m+1)=1) (hne : ∀ i, w i≠1)
    (hinj : Function.Injective (fun i => normOneCoord (w i)))
    (hb : ∀ i, (base i)⁻¹+(base i+1)⁻¹=b)
    (hc : ∀ i, (w i+(w i)⁻¹)*((w i)^(2*t+1)+((w i)^(2*t+1))⁻¹)=b) :
    2*(k+l) ≤ OMA.S_oeis_a401119.diffUnif n (minusNihoExponent m t) := by
  let f : Fin k ⊕ Fin l → GaloisField 2 n := Sum.elim base (fun i => normOneLift (w i))
  have tr (i : Fin l) : (normOneLift (w i))^(2^m)=normOneLift (w i)+1 :=
    (normOneLift_trace_and_ratio (hcircle i) (hne i)).1
  have bs (i : Fin k) : (base i+1)^(2^m)=base i+1 := by rw [add_pow_char_pow,one_pow,hfix]
  have sep : ∀ i j, f i=f j ∨ f i=f j+1 → i=j := by
    intro i j e
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (hbase i j e)
      | inr j =>
        obtain ⟨h0,h1⟩ := fixed_trace_one_pair_disjoint (hfix i) (tr j)
        rcases e with e|e
        · exact False.elim (h0 e)
        · exact False.elim (h1 e)
    | inr i =>
      cases j with
      | inl j =>
        rcases e with e|e
        · exact False.elim ((fixed_trace_one_pair_disjoint (hfix j) (tr i)).1 e.symm)
        · exact False.elim ((fixed_trace_one_pair_disjoint (bs j) (tr i)).1 e.symm)
      | inr j =>
        have he := (normOneLift_pair_iff (normOneCircle_ne_zero (hcircle j)) (hne j)).mp e
        apply congrArg Sum.inr
        apply hinj
        rcases he with he|he
        · exact congrArg normOneCoord he
        · exact (congrArg normOneCoord he).trans (normOneCoord_inv (w j))
  have hout : ∀ i, (f i+1)^(minusNihoExponent m t)+(f i)^(minusNihoExponent m t)=b := by
    intro i
    cases i with
    | inl i =>
      change (base i+1)^minusNihoExponent m t+(base i)^minusNihoExponent m t=b
      rw [minus_niho_on_subfield hm ht _ (bs i),minus_niho_on_subfield hm ht _ (hfix i),add_comm,hb]
    | inr i =>
      have hw:=normOneLift_trace_and_ratio (hcircle i) (hne i)
      exact (trace_one_minus_niho_derivative (by omega) ht _ _ hw.1 hw.2).trans (hc i)
  simpa only [Fintype.card_sum,Fintype.card_fin] using
    twice_index_card_le_diffUnif f b sep hout

end

section

variable {K : Type*} [Field K] [CharP K 2]

theorem slope_three_dickson_product {w : K} (hw : w≠0) :
    (w+w⁻¹)*(w^3+(w^3)⁻¹)=((normOneCoord w)^2+normOneCoord w)^2 := by
  let h:=w+w⁻¹
  have square (a b : K) : (a+b)^2=a^2+b^2 := by
    change (a+b)^(2^1)=a^(2^1)+b^(2^1)
    rw [add_pow_char_pow]
  have hc : h^3=(w^3+(w⁻¹)^3)+h := calc
    h^3=h^2*h := pow_succ _ _
    _=(w^2+(w⁻¹)^2)*(w+w⁻¹) := by dsimp [h]; rw [square]
    _=(w^3+(w⁻¹)^3)+(w*w⁻¹)*h := by dsimp [h]; ring
    _=_ := by rw [mul_inv_cancel₀ hw,one_mul]
  have hd : w^3+(w^3)⁻¹=h^3+h := calc
    _=(w^3+(w⁻¹)^3)+(h+h) := by rw [CharTwo.add_self_eq_zero h,add_zero,inv_pow]
    _=_ := by rw [hc]; ring
  change h*(w^3+(w^3)⁻¹)=(h^2+h)^2
  rw [hd,square]
  ring

theorem slope_three_P_translate (h : K) : (h+1)^2+(h+1)=h^2+h := by
  have hs : (h+1)^2=h^2+1 := by
    change (h+1)^(2^1)=h^(2^1)+1
    rw [add_pow_char_pow,one_pow]
  rw [hs]
  calc
    h^2+1+(h+1)=(h^2+h)+(1+1) := by ring
    _=_ := by rw [CharTwo.add_self_eq_zero (1:K),add_zero]

theorem slope_three_pair_from_inversion {m : ℕ} (hev : Even m) {u : K}
    (htu : asTraceSum m u=1) (htv : asTraceSum m u⁻¹=1) :
    ∃ h : K, h≠0 ∧ h+1≠0 ∧ asTraceSum m h⁻¹=1 ∧ asTraceSum m (h+1)⁻¹=1 := by
  have zeroT : asTraceSum m (0:K)=0 := by simp [asTraceSum]
  have hu : u≠0 := by
    intro e
    rw [e,zeroT] at htu
    exact zero_ne_one htu
  have hu1 : u≠1 := by
    intro e
    rw [e,asTraceSum_one_zero_even hev] at htu
    exact zero_ne_one htu
  have hden : u+1≠0 := fun e=>hu1 (CharTwo.add_eq_zero.mp e)
  let h:=(u+1)⁻¹
  have ha : h+1=u/(u+1) := calc
    h+1=(1+(u+1))/(u+1) := by rw [add_div,div_self hden,one_div]
    _=_ := by rw [add_comm u 1,←add_assoc,CharTwo.add_self_eq_zero (1:K),zero_add]
  have hi : (h+1)⁻¹=u⁻¹+1 := by
    rw [ha,inv_div,add_div,div_self hu,one_div,add_comm]
  refine ⟨h,inv_ne_zero hden,?_,?_,?_⟩
  · rw [ha]
    exact div_ne_zero hu hden
  · change asTraceSum m ((u+1)⁻¹)⁻¹=1
    rw [inv_inv,asTraceSum_add,htu,asTraceSum_one_zero_even hev,add_zero]
  · rw [hi,asTraceSum_add,htv,asTraceSum_one_zero_even hev,add_zero]

theorem slope_three_common_output {m : ℕ} {h : K} (h0 : h≠0) (h1 : h+1≠0)
    (ht : asTraceSum m h⁻¹=1) (ht' : asTraceSum m (h+1)⁻¹=1) :
    let b:=(h^2+h)^2
    b≠0 ∧ asTraceSum m b⁻¹=0 ∧ ((h+1)^2+(h+1))^2=b := by
  have hp : h^2+h≠0 := by
    rw [show h^2+h=h*(h+1) by ring]
    exact mul_ne_zero h0 h1
  have hr : asTraceSum m (h^2+h)⁻¹=0 := by
    rw [←asInverse_interior_derivative h0 h1,asTraceSum_add,ht,ht']
    exact CharTwo.add_self_eq_zero (1:K)
  refine ⟨pow_ne_zero 2 hp,?_,?_⟩
  · rw [←inv_pow,asTraceSum_square,hr,zero_pow (by decide : 2≠0)]
  · rw [slope_three_P_translate]

end

section

/-- In every positive even half-degree, the inverse-restriction slope-three
power fails differential four-uniformity in the canonical quadratic extension. -/
theorem six_le_diffUnif_q_sub_two {m : ℕ} (hm : 2≤ m) (hev : Even m) :
    6≤OMA.S_oeis_a401119.diffUnif (m+m) (2^m-2) := by
  classical
  let K:=GaloisField 2 m
  let L:=GaloisField 2 (m+m)
  have hm0 : m≠0 := by omega
  have h2m : m+m≠0 := by omega
  obtain ⟨f⟩ : Nonempty (K →ₐ[ZMod 2] L) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [GaloisField.finrank 2 hm0,GaloisField.finrank 2 h2m]
    exact dvd_add (dvd_refl m) (dvd_refl m)
  have fixed (x : K) : (f x)^(2^m)=f x := by
    have hx : x^(2^m)=x := by
      let _ : Fintype K:=Fintype.ofFinite _
      rw [←GaloisField.card 2 m hm0,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hx]
  have trans (x : K) (hx : asTraceSum m x⁻¹=1) : asTraceSum m (f x)⁻¹=1 := calc
    asTraceSum m (f x)⁻¹ = asTraceSum m (f (x⁻¹)) := by rw [map_inv₀]
    _ = f (asTraceSum m x⁻¹) := (asTraceSum_map f.toRingHom m x⁻¹).symm
    _ = 1 := by rw [hx,map_one]
  obtain ⟨u,htu,htui⟩:=exists_mutual_trace_one hm0
  obtain ⟨a,ha0,ha1,hta,hta'⟩:=slope_three_pair_from_inversion hev htu htui
  let h:=f a
  have hf' : f (a+1)=h+1 := by rw [map_add,map_one]
  have hh0 : h≠0 := (map_ne_zero f).mpr ha0
  have hh1 : h+1≠0 := by rw [←hf'];exact (map_ne_zero f).mpr ha1
  have htr : asTraceSum m h⁻¹=1 := trans a hta
  have htr' : asTraceSum m (h+1)⁻¹=1 := by rw [←hf'];exact trans _ hta'
  have hfix : h^(2^m)=h := fixed a
  have hfix' : (h+1)^(2^m)=h+1 := by rw [add_pow_char_pow,one_pow,hfix]
  obtain ⟨w,hwc,hw1,hw⟩:=(exists_normOneCoord_iff (by omega : 0 < m) h).mpr ⟨hh0,hfix,htr⟩
  obtain ⟨v,hvc,hv1,hv⟩:=(exists_normOneCoord_iff (by omega : 0 < m) (h+1)).mpr ⟨hh1,hfix',htr'⟩
  let b:=(h^2+h)^2
  obtain ⟨hb0,hbt,hbp⟩:=slope_three_common_output hh0 hh1 htr htr'
  have hbfix : b^(2^m)=b := by
    have e:=fixed ((a^2+a)^2)
    simpa only [map_pow,map_add] using e
  obtain ⟨z,hzf,_,_,_,hzo,_⟩:=
    asInverse_fixed_pair_of_trace_zero (by omega : 0 < m) hb0 hbfix hbt
  let points : Fin 2 → L := ![w,v]
  have circ (i : Fin 2) : (points i)^(2^m+1)=1 := by fin_cases i <;> first | exact hwc | exact hvc
  have nontriv (i : Fin 2) : points i≠1 := by fin_cases i <;> first | exact hw1 | exact hv1
  have hneq : h≠h+1 := by
    intro e
    exact zero_ne_one (add_left_cancel (show h+0=h+1 by rw [add_zero];exact e))
  have sep : Function.Injective (fun i : Fin 2=>normOneCoord (points i)) := by
    intro i j e
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hneq (hw.symm.trans (e.trans hv)))
    · exact False.elim (hneq (hw.symm.trans (e.symm.trans hv)))
    · rfl
  have wout : (w+w⁻¹)*(w^3+(w^3)⁻¹)=b := by
    rw [slope_three_dickson_product (normOneCircle_ne_zero hwc),hw]
  have vout : (v+v⁻¹)*(v^3+(v^3)⁻¹)=b := by
    rw [slope_three_dickson_product (normOneCircle_ne_zero hvc),hv]
    exact hbp
  have both (i : Fin 2) :
      (points i+(points i)⁻¹)*((points i)^(2*1+1)+((points i)^(2*1+1))⁻¹)=b := by
    fin_cases i <;> first | exact wout | exact vout
  have result:=mixed_base_circle_pair_bound (n:=m+m) (m:=m) (t:=1) (k:=1) (l:=2)
    hm (by decide) (fun _=>z) points b (fun _=>hzf)
    (fun i j _=>Subsingleton.elim i j) circ nontriv sep (fun _=>hzo) both
  have hd : minusNihoExponent m 1=2^m-2 := by unfold minusNihoExponent; rw [Nat.mul_one]; omega
  rw [hd] at result
  exact result

end

section

/-- The third coordinate's trace determines whether to use the third
circle pair or the ordinary base inverse pair at their common output. -/
theorem slope_five_third_trace {K : Type*} [Field K] [CharP K 2] {m : ℕ}
    {w x : K} (hw : w^2+w+1=0) (hc : w^3=1) (h : 1+x^3≠0)
    (t0 : asTraceSum m (1+x)⁻¹=1) (t1 : asTraceSum m (1+w*x)⁻¹=1) :
    asTraceSum m ((1+x^3)^2)⁻¹=(asTraceSum m (1+w^2*x)⁻¹)^2 := by
  have he : asTraceSum m (1+x^3)⁻¹=asTraceSum m (1+w^2*x)⁻¹ := by
    rw [←slope_five_reciprocal_sum w x hw hc h,asTraceSum_add,asTraceSum_add,t0,t1,
      CharTwo.add_self_eq_zero (1:K),zero_add]
  rw [←inv_pow,asTraceSum_square,he]

theorem slope_five_exists_cube_root {m : ℕ} (hm : m≠0) (hev : Even m) :
    ∃ w : GaloisField 2 m, w≠0 ∧ w≠1 ∧ w^2+w+1=0 ∧ w^3=1 := by
  obtain ⟨w,hw⟩:=(galoisField_artinSchreier_iff hm 1).mpr (asTraceSum_one_zero_even hev)
  have h0 : w≠0 := by
    intro e
    rw [e,zero_pow (by decide : 2≠0),zero_add] at hw
    exact zero_ne_one hw
  have h1 : w≠1 := by
    intro e
    rw [e,one_pow,CharTwo.add_self_eq_zero (1:GaloisField 2 m)] at hw
    exact zero_ne_one hw
  have hp : w^2+w+1=0 := by rw [hw,CharTwo.add_self_eq_zero (1:GaloisField 2 m)]
  have hc : w^3=1 := sub_eq_zero.mp (calc
    w^3-1=(w-1)*(w^2+w+1) := by ring
    _ = 0 := by rw [hp,mul_zero])
  exact ⟨w,h0,h1,hp,hc⟩

theorem slope_five_coset_coordinates {m : ℕ} (hm : m≠0) (h4 : 4∣m) :
    ∃ w x : GaloisField 2 m, w≠0 ∧ w≠1 ∧ w^2+w+1=0 ∧ w^3=1 ∧
      x≠0 ∧ 1+x^3≠0 ∧ asTraceSum m (1+x)⁻¹=1 ∧ asTraceSum m (1+w*x)⁻¹=1 ∧
      (asTraceSum m (1+w^2*x)⁻¹=1 ∨ asTraceSum m ((1+x^3)^2)⁻¹=0) := by
  obtain ⟨k,hk⟩:=h4
  have even : Even m := ⟨2*k,by omega⟩
  obtain ⟨w,hw0,hw1,hp,hc⟩:=slope_five_exists_cube_root hm even
  obtain ⟨x,hx0,tx,twx⟩:=slope_five_two_coordinates hm even w hw0
  have hy:=slope_five_output_nonzero (show 4∣m from ⟨k,hk⟩) tx
  refine ⟨w,x,hw0,hw1,hp,hc,hx0,hy,tx,twx,?_⟩
  let z:=(1+w^2*x)⁻¹
  let v:=Algebra.trace (ZMod 2) (GaloisField 2 m) z
  have bits : v=0 ∨ v=1 := by generalize v=a;fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
  have mapped : algebraMap (ZMod 2) (GaloisField 2 m) v=asTraceSum m z :=
    algebraMap_trace_eq_asTraceSum hm z
  rcases bits with e|e
  · right
    have hz : asTraceSum m z=0 := by rw [←mapped,e,map_zero]
    rw [slope_five_third_trace hp hc hy tx twx]
    change (asTraceSum m z)^2=0
    rw [hz,zero_pow (by decide : 2≠0)]
  · left
    change asTraceSum m z=1
    rw [←mapped,e,map_one]

end

section

/-- Input coordinates and inverse witnesses may all be constructed in the
smaller canonical field; their distinctness is preserved in the quadratic
extension. This wrapper uses the exact canonical differential uniformity. -/
theorem slope_five_canonical_bound {m k l : ℕ} (hm : 2≤ m)
    (base : Fin k→ GaloisField 2 m) (h : Fin l→ GaloisField 2 m) (b : GaloisField 2 m)
    (hbase : ∀ i j, base i=base j ∨ base i=base j+1 → i=j)
    (hb : ∀ i, (base i)⁻¹+(base i+1)⁻¹=b)
    (hi : Function.Injective h) (ht : ∀ i, asTraceSum m (h i)⁻¹=1)
    (ho : ∀ i, ((h i+1)^3+1)^2=b) :
    2*(k+l) ≤ OMA.S_oeis_a401119.diffUnif (m+m) (minusNihoExponent m 2) := by
  classical
  let K:=GaloisField 2 m
  let L:=GaloisField 2 (m+m)
  have hm0 : m≠0 := by omega
  have h2m : m+m≠0 := by omega
  obtain ⟨f⟩ : Nonempty (K→ₐ[ZMod 2] L) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [GaloisField.finrank 2 hm0,GaloisField.finrank 2 h2m]
    exact dvd_add (dvd_refl m) (dvd_refl m)
  have fixed (x : K) : (f x)^(2^m)=f x := by
    have hx : x^(2^m)=x := by
      let _ : Fintype K:=Fintype.ofFinite _
      rw [←GaloisField.card 2 m hm0,Nat.card_eq_fintype_card,FiniteField.pow_card]
    rw [←map_pow,hx]
  have hz (i : Fin l) : h i≠0 := by
    intro e
    have hb0:=ht i
    rw [e,inv_zero] at hb0
    have e0 : asTraceSum m (0:K)=0 := by simp [asTraceSum]
    exact zero_ne_one (e0.symm.trans hb0)
  have tr (i : Fin l) : asTraceSum m (f (h i))⁻¹=1 := calc
    asTraceSum m (f (h i))⁻¹=asTraceSum m (f ((h i)⁻¹)) := by rw [map_inv₀]
    _ = f (asTraceSum m (h i)⁻¹) := (asTraceSum_map f.toRingHom _ _).symm
    _ = 1 := by rw [ht,map_one]
  have existsw (i : Fin l) : ∃ w : L, w^(2^m+1)=1 ∧ w≠1 ∧ normOneCoord w=f (h i) :=
    (exists_normOneCoord_iff (by omega : 0< m) _).mpr ⟨(map_ne_zero f).mpr (hz i),fixed _,tr i⟩
  choose w hw hw1 coord using existsw
  have sep : Function.Injective (fun i=>normOneCoord (w i)) := by
    intro i j e
    rw [coord,coord] at e
    exact hi (f.injective e)
  have hbsep (i j : Fin k) (he : f (base i)=f (base j) ∨ f (base i)=f (base j)+1) : i=j := by
    apply hbase
    rcases he with e|e
    · exact Or.inl (f.injective e)
    · right
      apply f.injective
      simpa only [map_add,map_one] using e
  have bo (i : Fin k) : (f (base i))⁻¹+(f (base i)+1)⁻¹=f b := by
    simpa only [map_add,map_inv₀,map_one] using congrArg f (hb i)
  have co (i : Fin l) :
      (w i+(w i)⁻¹)*((w i)^(2*2+1)+((w i)^(2*2+1))⁻¹)=f b := by
    calc
      _ = (((w i+(w i)⁻¹)+1)^3+1)^2 :=
        slope_five_dickson_product (normOneCircle_ne_zero (hw i))
      _ = ((f (h i)+1)^3+1)^2 := by
        change ((normOneCoord (w i)+1)^3+1)^2=_
        rw [coord]
      _ = f b := by simpa only [map_add,map_one,map_pow] using congrArg f (ho i)
  exact mixed_base_circle_pair_bound (m:=m) (t:=2) hm (by decide) (fun i=>f (base i))
    w (f b) (fun i=>fixed _) hbsep hw hw1 sep bo co

theorem slope_five_common_value {K : Type*} [Field K] [CharP K 2]
    {z : K} (hz : z^3=1) (x : K) : ((1+z*x+1)^3+1)^2=(1+x^3)^2 := by
  rw [add_right_comm,CharTwo.add_self_eq_zero (1:K),zero_add,mul_pow,hz,one_mul,add_comm (x^3) 1]

/-- The exponent 2q−3 has at least six points in one derivative fiber whenever
4 divides the positive half-degree. In the other even half-degrees it fails to
be a permutation since then 5 divides q+1. -/
theorem six_le_diffUnif_two_q_sub_three {m : ℕ} (hm : 0< m) (h4 : 4∣m) :
    6 ≤ OMA.S_oeis_a401119.diffUnif (m+m) (2*2^m-3) := by
  classical
  let K:=GaloisField 2 m
  have hm2 : 2≤ m := by obtain ⟨k,hk⟩:=h4;omega
  obtain ⟨w,x,hw0,hw1,hp,hc,hx,hy,t0,t1,tw⟩ := slope_five_coset_coordinates (by omega) h4
  have w2ne : w^2≠1 := by
    intro he
    have eq : w^3=w := by rw [pow_succ _ 2,he,one_mul]
    exact hw1 (eq.symm.trans hc)
  have ww2 : w≠w^2 := by
    intro he
    have hprod : w*1=w*w := by simpa only [mul_one,pow_two] using he
    exact hw1 (mul_left_cancel₀ hw0 hprod).symm
  have distinct {z v : K} (e : z≠v) : 1+z*x≠1+v*x :=
    fun eq=>e (mul_right_cancel₀ hx (add_left_cancel eq))
  let a:=1+x
  let c:=1+w*x
  let e:=1+w^2*x
  let b:=(1+x^3)^2
  have ac : a≠c := by simpa only [one_mul] using distinct (Ne.symm hw1)
  have ae : a≠e := by simpa only [one_mul] using distinct (Ne.symm w2ne)
  have ce : c≠e := distinct ww2
  have ha : ((a+1)^3+1)^2=b := by
    simpa only [one_mul] using slope_five_common_value (one_pow 3 : (1:K)^3=1) x
  have hc' : ((c+1)^3+1)^2=b := slope_five_common_value hc x
  have w2c : (w^2)^3=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul,hc,one_pow]
  have he : ((e+1)^3+1)^2=b := slope_five_common_value w2c x
  have res : 6 ≤ OMA.S_oeis_a401119.diffUnif (m+m) (minusNihoExponent m 2) := by
    rcases tw with hlast|hbase
    · let h : Fin 3→K:=![a,c,e]
      have sep : Function.Injective h := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ac hij) |
          exact False.elim (ac hij.symm) | exact False.elim (ae hij) |
          exact False.elim (ae hij.symm) | exact False.elim (ce hij) | exact False.elim (ce hij.symm)
      have tr (i : Fin 3) : asTraceSum m (h i)⁻¹=1 := by
        fin_cases i <;> first | exact t0 | exact t1 | exact hlast
      have out (i : Fin 3) : ((h i+1)^3+1)^2=b := by
        fin_cases i <;> first | exact ha | exact hc' | exact he
      exact slope_five_canonical_bound (k:=0) hm2 (fun i=>Fin.elim0 i) h b
        (fun i=>Fin.elim0 i) (fun i=>Fin.elim0 i) sep tr out
    · have hb0 : b≠0 := pow_ne_zero 2 hy
      obtain ⟨z,_,_,hzo⟩:=(asInverse_exists_interior_iff (by omega : m≠0) hb0).mpr hbase
      let h : Fin 2→K:=![a,c]
      have sep : Function.Injective h := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (ac hij) | exact False.elim (ac hij.symm)
      have tr (i : Fin 2) : asTraceSum m (h i)⁻¹=1 := by
        fin_cases i <;> first | exact t0 | exact t1
      have out (i : Fin 2) : ((h i+1)^3+1)^2=b := by
        fin_cases i <;> first | exact ha | exact hc'
      exact slope_five_canonical_bound (k:=1) hm2 (fun _=>z) h b
        (fun i j _=>Subsingleton.elim i j) (fun _=>hzo) sep tr out
  have powpos : 0<2^m := Nat.pow_pos (by decide) _
  have hd : minusNihoExponent m 2=2*2^m-3 := by unfold minusNihoExponent;omega
  rw [hd] at res
  exact res

end

end MathFleet.W23.A401119
