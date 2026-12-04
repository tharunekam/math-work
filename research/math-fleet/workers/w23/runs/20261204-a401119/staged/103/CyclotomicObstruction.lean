import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.NeighbourField
import FleetResearch.W23.A401119.NeighbourModel
import FleetResearch.W23.A401119.NeighbourFiber
import Mathlib

namespace MathFleet.W23.A401119

section

variable {K : Type*} [Field K]
variable [CharP K 2]

theorem ncard_differenceFiber_le_diffUnif (n d : ℕ) (a b : GaloisField 2 n)
    (ha : a ≠ 0) :
    (differenceFiber d a b).ncard ≤ OMA.S_oeis_a401119.diffUnif n d := by
  unfold OMA.S_oeis_a401119.diffUnif
  apply le_csSup
  · refine ⟨Nat.card (GaloisField 2 n), ?_⟩
    rintro m ⟨u, hu, v, rfl⟩
    exact Set.ncard_le_card _
  · exact ⟨a, ha, b, rfl⟩

end

section

open OMA.S_oeis_a401119

theorem saturated_subfield_fiber_eq_image {t n d : ℕ}
    (f : GaloisField 2 t →+* GaloisField 2 n) (a b : GaloisField 2 t) (ha : a≠0)
    (hs : (differenceFiber d a b).ncard=4) (hu : diffUnif n d≤4) :
    f '' differenceFiber d a b = differenceFiber d (f a) (f b) := by
  have hsub : f '' differenceFiber d a b ⊆ differenceFiber d (f a) (f b) := by
    rintro _ ⟨x,hx,rfl⟩
    change (f x+f a)^d+(f x)^d=f b
    have h := congrArg f (show (x+a)^d+x^d=b from hx)
    simpa only [map_add,map_pow] using h
  apply Set.eq_of_subset_of_ncard_le hsub
  rw [Set.ncard_image_of_injective _ f.injective,hs]
  exact (ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)).trans hu

theorem saturated_subfield_fiber_fixed {t n d : ℕ} (ht : t≠0)
    (f : GaloisField 2 t →+* GaloisField 2 n) (a b : GaloisField 2 t) (ha : a≠0)
    (hs : (differenceFiber d a b).ncard=4) (hu : diffUnif n d≤4)
    (x : GaloisField 2 n) (hx : x ∈ differenceFiber d (f a) (f b)) :
    x^(2^t)=x := by
  rw [←saturated_subfield_fiber_eq_image f a b ha hs hu] at hx
  obtain ⟨y,_,rfl⟩ := hx
  let : Fintype (GaloisField 2 t) := Fintype.ofFinite _
  have hc : Fintype.card (GaloisField 2 t)=2^t := by
    simpa only [←Nat.card_eq_fintype_card] using GaloisField.card 2 t ht
  rw [←map_pow,←hc,FiniteField.pow_card]

theorem degree_two_one_fiber_fixed {n d : ℕ} (hn : n≠0) (he : Even n)
    (hd : d≠0) (hr : d%3≠0) (hu : diffUnif n d≤4) (x : GaloisField 2 n)
    (hx : (x+1)^d+x^d=1) : x^4=x := by
  obtain ⟨f⟩ := galoisField_subfield_embeds (t:=2) (by decide) hn (even_iff_two_dvd.mp he)
  have hs : (differenceFiber d (1 : GaloisField 2 2) 1).ncard=4 := by
    rw [degree_two_fiber_one_full hd hr,Set.ncard_univ]
    exact GaloisField.card 2 2 (by decide)
  have ha : x ∈ differenceFiber d (f.toRingHom 1) (f.toRingHom 1) := by
    simpa only [map_one] using (show x∈differenceFiber d 1 1 from hx)
  exact saturated_subfield_fiber_fixed (t:=2) (by decide) f.toRingHom 1 1 one_ne_zero hs hu x ha

theorem degree_two_extra_root_excludes {n d : ℕ} (hn : n≠0) (he : Even n) (hd : d≠0)
    (hr : d%3≠0) (x : GaloisField 2 n) (hx : (x+1)^d+x^d=1) (h4 : x^4≠x) :
    4 < diffUnif n d := by
  by_contra! hu
  exact h4 (degree_two_one_fiber_fixed hn he hd hr hu x hx)

theorem differenceFiber_map_le {K L : Type*} [Field K] [Field L] [Finite L]
    (f : K →+* L) (d : ℕ) (a b : K) :
    (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard := by
  apply Set.ncard_le_ncard_of_injOn f
  · intro x hx
    change (f x + f a) ^ d + f x ^ d = f b
    have h : (x + a) ^ d + x ^ d = b := hx
    simpa only [map_add, map_pow] using congrArg f h
  · exact f.injective.injOn

theorem diffUnif_subfield_le {t n : ℕ} (ht : t ≠ 0) (hn : n ≠ 0)
    (hdiv : t ∣ n) (d : ℕ) :
    diffUnif t d ≤ diffUnif n d := by
  obtain ⟨f⟩ := galoisField_subfield_embeds ht hn hdiv
  apply csSup_le
  · exact ⟨(differenceFiber d (1 : GaloisField 2 t) 0).ncard,
      1, one_ne_zero, 0, rfl⟩
  · rintro m ⟨a, ha, b, rfl⟩
    calc
      (differenceFiber d a b).ncard ≤ (differenceFiber d (f a) (f b)).ncard :=
        differenceFiber_map_le f.toRingHom d a b
      _ ≤ diffUnif n d :=
        ncard_differenceFiber_le_diffUnif n d (f a) (f b) ((map_ne_zero f).mpr ha)

theorem unity_neighbours_obstruct {t n d g i : ℕ} (ht : 0 < t) (he : Even t)
    (hn : n≠0) (hdiv : t∣n) (hd : d≠0) (h3 : d%3≠0) (hs : Nat.ModEq g d (2^i))
    (x : GaloisField 2 t) (hu : x^g=1) (hv : (x+1)^g=1) (h4 : x^4≠x) :
    4 < diffUnif n d := by
  have hx := pow_eq_pow_of_modEq hs hu
  have hy := pow_eq_pow_of_modEq hs hv
  have hh : (x+1)^d+x^d=1 := by
    rw [hx,hy,add_pow_char_pow,one_pow,add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  exact (degree_two_extra_root_excludes ht.ne' he hd h3 x hh h4).trans_le
    (diffUnif_subfield_le ht.ne' hn hdiv d)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem unity_neighbours_three_certificates :
    unityNeighbourCheck 24 3133 6478413 14911176=true ∧
    unityNeighbourCheck 30 49981 44473525 673769763=true ∧
    unityNeighbourCheck 36 76627 14812767705 49699234969=true := by
  decide +kernel

theorem unity_neighbours_three_obstructions {n d i : ℕ} (hn : n≠0) (hd : d≠0) (h3 : d%3≠0)
    (h : (24∣n ∧ Nat.ModEq 3133 d (2^i)) ∨ (30∣n ∧ Nat.ModEq 49981 d (2^i)) ∨
      (36∣n ∧ Nat.ModEq 76627 d (2^i))) : 4 < diffUnif n d := by
  obtain ⟨c24,c30,c36⟩:=unity_neighbours_three_certificates
  rcases h with ⟨hD,hs⟩|⟨hD,hs⟩|⟨hD,hs⟩
  · obtain ⟨x,a,b,c⟩:=unity_neighbour_check_sound c24
    exact unity_neighbours_obstruct (by decide) (by decide) hn hD hd h3 hs x a b c
  · obtain ⟨x,a,b,c⟩:=unity_neighbour_check_sound c30
    exact unity_neighbours_obstruct (by decide) (by decide) hn hD hd h3 hs x a b c
  · obtain ⟨x,a,b,c⟩:=unity_neighbour_check_sound c36
    exact unity_neighbours_obstruct (by decide) (by decide) hn hD hd h3 hs x a b c

end

end MathFleet.W23.A401119
