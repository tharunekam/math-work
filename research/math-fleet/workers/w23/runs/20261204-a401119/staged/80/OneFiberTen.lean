import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.DicksonPair
import FleetResearch.W23.A401119.SaturatedFiber
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

section

variable {K : Type*} [Field K] [CharP K 2]

theorem outside_four_translated {x : K} (hx : x^4≠x) : (x+1)^4≠x+1 := by
  intro h
  change (x+1)^(2^2)=x+1 at h
  rw [add_pow_char_pow,one_pow] at h
  exact hx (add_right_cancel h)

omit [CharP K 2] in
theorem outside_four_inverse {x : K} (hx : x^4≠x) : (x⁻¹)^4≠x⁻¹ := by
  intro h
  rw [inv_pow] at h
  exact hx (inv_injective h)

theorem one_fiber_stable_inverse {d : ℕ} {x : K} (hx : x≠0)
    (h : (x+1)^d+x^d=1) : (x⁻¹+1)^d+(x⁻¹)^d=1 := by
  have hfrac : x⁻¹+1=(x+1)/x := by field_simp [hx]; exact add_comm 1 x
  have H := CharTwo.add_eq_iff_eq_add.mp h
  have hj : (x+1)^d+1=x^d := by rw [H,add_comm 1,CharTwo.add_cancel_right]
  calc
    (x⁻¹+1)^d+(x⁻¹)^d = ((x+1)^d+1)/x^d := by
      rw [hfrac,div_pow,inv_pow,add_div,one_div]
    _ = 1 := by rw [hj,div_self (pow_ne_zero d hx)]

theorem center_distinct_from_inverse_outside_four {x : K} (hx : x^4≠x) :
    pairCenter x ≠ pairCenter x⁻¹ := by
  have h0 : x≠0 := by intro h; subst x; simp at hx
  have h1 : x+1≠0 := by intro h; exact outside_four_translated hx (by simp [h])
  intro he
  change x^2+x=(x⁻¹)^2+x⁻¹ at he
  have e : (x^2+x)*x^2=1+x := by
    calc
      (x^2+x)*x^2=((x⁻¹)^2+x⁻¹)*x^2 := congrArg (fun z : K => z*x^2) he
      _ = 1+x := by field_simp [h0]
  have H : (x+1)*(x^3-1)=0 := by linear_combination e
  have hc := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h1)
  exact hx (by rw [show x^4=x^3*x by ring,hc,one_mul])

theorem inverse_translation_transform {x : K} (h0 : x≠0) (h1 : x+1≠0) :
    (x⁻¹+1)⁻¹=(x+1)⁻¹+1 := by
  have hfrac : x⁻¹+1=(x+1)/x := by field_simp [h0]; exact add_comm 1 x
  calc
    (x⁻¹+1)⁻¹=x/(x+1) := by rw [hfrac,inv_div]
    _ = ((x+1)+1)/(x+1) := by rw [CharTwo.add_cancel_right]
    _ = 1+(x+1)⁻¹ := by rw [add_div,div_self h1,one_div]
    _ = (x+1)⁻¹+1 := add_comm _ _

theorem six_in_one_fiber_of_geometric_root [Finite K] (d : ℕ) (x : K) (hout : x^4≠x)
    (h : (x+1)^d+x^d=1) : 6 ≤ (differenceFiber d (1 : K) 1).ncard := by
  have h0 : x≠0 := by intro h; subst x; simp at hout
  have hx1 := outside_four_translated hout
  have h1 : x+1≠0 := by intro h; exact hx1 (by simp [h])
  have htranslate : ((x+1)+1)^d+(x+1)^d=1 := by rw [CharTwo.add_cancel_right,add_comm]; exact h
  apply six_fiber_of_three_pairs d 1 x x⁻¹ (x+1)⁻¹ h (one_fiber_stable_inverse h0 h)
    (one_fiber_stable_inverse h1 htranslate)
  · exact center_distinct_from_inverse_outside_four hout
  · change pairCenter x ≠ pairCenter (x+1)⁻¹
    rw [←pair_center_translate x]
    exact center_distinct_from_inverse_outside_four hx1
  · change pairCenter x⁻¹ ≠ pairCenter (x+1)⁻¹
    have hbase := center_distinct_from_inverse_outside_four
      (outside_four_translated (outside_four_inverse hout))
    rw [pair_center_translate,inverse_translation_transform h0 h1,pair_center_translate] at hbase
    exact hbase

end

theorem geometric_one_root_six {n d : ℕ} (x : GaloisField 2 n) (hout : x^4≠x)
    (h : (x+1)^d+x^d=1) : 6 ≤ diffUnif n d :=
  (six_in_one_fiber_of_geometric_root d x hout h).trans
    (ncard_differenceFiber_le_diffUnif n d 1 1 one_ne_zero)


theorem three_center_pair_set_card {K : Type*} [Field K] [CharP K 2] [Finite K]
    (r s t : K) (hrs : r^2+r≠s^2+s) (hrt : r^2+r≠t^2+t) (hst : s^2+s≠t^2+t) :
    ({r,r+1,s,s+1,t,t+1} : Set K).ncard=6 := by
  classical
  let p := fun x : K => x ^ 2 + x
  have hchar : (2 : K) = 0 := by
    rw [← one_add_one_eq_two]
    exact CharTwo.add_self_eq_zero 1
  have hflip (x : K) : p (x + 1) = p x := by
    dsimp only [p]
    linear_combination (x + 1) * hchar
  have hself (x : K) : x ≠ x + 1 := by
    intro he
    exact zero_ne_one (add_left_cancel ((add_zero x).trans he))
  have hpairs (x y : K) (h : p x ≠ p y) :
      x ≠ y ∧ x ≠ y + 1 ∧ x + 1 ≠ y ∧ x + 1 ≠ y + 1 := by
    refine ⟨fun he => h (congrArg p he), fun he => h ((congrArg p he).trans (hflip y)),
      fun he => h ((hflip x).symm.trans (congrArg p he)), ?_⟩
    exact fun he => h ((hflip x).symm.trans ((congrArg p he).trans (hflip y)))
  obtain ⟨h02, h03, h12, h13⟩ := hpairs r s hrs
  obtain ⟨h04, h05, h14, h15⟩ := hpairs r t hrt
  obtain ⟨h24, h25, h34, h35⟩ := hpairs s t hst
  have h0 : r ∉ ({r + 1, s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself r, h02, h03, h04, h05⟩
  have h1 : r + 1 ∉ ({s, s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h12, h13, h14, h15⟩
  have h2 : s ∉ ({s + 1, t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hself s, h24, h25⟩
  have h3 : s + 1 ∉ ({t, t + 1} : Set K) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨h34, h35⟩
  have hsize : ({r, r + 1, s, s + 1, t, t + 1} : Set K).ncard = 6 := by
    rw [Set.ncard_insert_of_notMem h0, Set.ncard_insert_of_notMem h1,
      Set.ncard_insert_of_notMem h2, Set.ncard_insert_of_notMem h3, Set.ncard_pair (hself t)]

  exact hsize

theorem saturated_extra_points_lower {n t d : ℕ} (ht : t≠0)
    (f : GaloisField 2 t →+* GaloisField 2 n) (a b : GaloisField 2 t)
    (S : Set (GaloisField 2 n)) (ha : a≠0) (hS : S ⊆ differenceFiber d (f a) (f b))
    (hout : ∀ x∈S, x^(2^t)≠x) :
    (differenceFiber d a b).ncard+S.ncard ≤ diffUnif n d := by
  classical
  let B := f '' differenceFiber d a b
  have hB : B ⊆ differenceFiber d (f a) (f b) := by
    rintro _ ⟨x,hx,rfl⟩
    change (f x+f a)^d+(f x)^d=f b
    simpa only [map_pow,map_add] using congrArg f (show (x+a)^d+x^d=b from hx)
  have hdis : Disjoint B S := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ hx
    apply hout _ hx
    let : Fintype (GaloisField 2 t) := Fintype.ofFinite _
    have hc : Fintype.card (GaloisField 2 t)=2^t := by
      simpa only [←Nat.card_eq_fintype_card] using GaloisField.card 2 t ht
    rw [←map_pow,←hc,FiniteField.pow_card]
  have hb : B.ncard=(differenceFiber d a b).ncard := Set.ncard_image_of_injective _ f.injective
  calc
    (differenceFiber d a b).ncard+S.ncard = (B ∪ S).ncard := by
      rw [Set.ncard_union_eq hdis,hb]
    _ ≤ (differenceFiber d (f a) (f b)).ncard := Set.ncard_le_ncard (Set.union_subset hB hS)
    _ ≤ diffUnif n d := ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem ten_at_one_of_extra_root {n d : ℕ} (hn : n≠0) (he : Even n)
    (hd : d≠0) (hr : d%3≠0) (x : GaloisField 2 n) (hout : x^4≠x)
    (h : (x+1)^d+x^d=1) : 10 ≤ diffUnif n d := by
  classical
  let K := GaloisField 2 n
  let S : Set K := {x,x+1,x⁻¹,x⁻¹+1,(x+1)⁻¹,(x+1)⁻¹+1}
  have h0 : x≠0 := by intro h; subst x; simp at hout
  have hx1 := outside_four_translated hout
  have h1 : x+1≠0 := by intro h; exact hx1 (by simp [h])
  have htranslate (z : K) (hz : (z+1)^d+z^d=1) : ((z+1)+1)^d+(z+1)^d=1 := by
    rw [CharTwo.add_cancel_right,add_comm]; exact hz
  have hIz := one_fiber_stable_inverse h0 h
  have hTIz := one_fiber_stable_inverse h1 (htranslate x h)
  have hsize : S.ncard=6 := by
    apply three_center_pair_set_card
    · exact center_distinct_from_inverse_outside_four hout
    · change pairCenter x ≠ pairCenter (x+1)⁻¹
      rw [←pair_center_translate x]
      exact center_distinct_from_inverse_outside_four hx1
    · change pairCenter x⁻¹ ≠ pairCenter (x+1)⁻¹
      have hbase := center_distinct_from_inverse_outside_four
        (outside_four_translated (outside_four_inverse hout))
      rw [pair_center_translate,inverse_translation_transform h0 h1,pair_center_translate] at hbase
      exact hbase
  
  have hS : S ⊆ differenceFiber d (1:K) 1 := by
    intro z hz
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h
    · exact htranslate x h
    · exact hIz
    · exact htranslate _ hIz
    · exact hTIz
    · exact htranslate _ hTIz
  have hO : ∀ z∈S,z^4≠z := by
    intro z hz
    simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hout
    · exact hx1
    · exact outside_four_inverse hout
    · exact outside_four_translated (outside_four_inverse hout)
    · exact outside_four_inverse hx1
    · exact outside_four_translated (outside_four_inverse hx1)
  obtain ⟨f⟩ := galoisField_subfield_embeds (t:=2) (by decide) hn (even_iff_two_dvd.mp he)
  have hsub : S ⊆ differenceFiber d (f.toRingHom 1) (f.toRingHom 1) := by simpa only [map_one] using hS
  have hbase : (differenceFiber d (1:GaloisField 2 2) 1).ncard=4 := by
    rw [degree_two_fiber_one_full hd hr,Set.ncard_univ]
    exact GaloisField.card 2 2 (by decide)
  have hh := saturated_extra_points_lower (t:=2) (by decide) f.toRingHom 1 1 S one_ne_zero hsub hO
  rw [hbase,hsize] at hh
  exact hh

end MathFleet.W23.A401119
