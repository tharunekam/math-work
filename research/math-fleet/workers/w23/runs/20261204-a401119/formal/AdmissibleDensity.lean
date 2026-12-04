import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem density_bound_of_group_projection {A B G H : Type*} [Group G] [Group H]
    [Fintype A] [Fintype B] [Fintype G] [Fintype H] (f : G →* H)
    (hf : Function.Surjective f) (u : A → G) (hu : Function.Injective u)
    (v : B → H) (p : A → B) (hp : ∀ x, f (u x) = v (p x)) :
    Fintype.card A * Fintype.card H ≤ Fintype.card B * Fintype.card G := by
  classical
  let lift : H → G := fun h => (hf h).choose
  have hl (h : H) : f (lift h) = h := (hf h).choose_spec
  let g : A × H → B × G := fun z => (p z.1, u z.1 * lift z.2)
  have hgi : Function.Injective g := by
    rintro ⟨x,h⟩ ⟨y,k⟩ he
    have hxy : p x = p y := congrArg Prod.fst he
    have hmul : u x * lift h = u y * lift k := congrArg Prod.snd he
    have ha := congrArg f hmul
    rw [map_mul,map_mul,hp x,hp y,hxy,hl h,hl k] at ha
    have hh : h = k := mul_left_cancel ha
    subst k
    have hx : x = y := hu (mul_right_cancel hmul)
    subst y
    rfl
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective g hgi

noncomputable def densityCandidates (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1) = 1 ∧ diffUnif n d = 4)

noncomputable def densityCandidateUnit {n : ℕ} (x : ↥(densityCandidates n)) :
    (ZMod (2^n-1))ˣ :=
  ZMod.unitOfCoprime x.val (Finset.mem_filter.mp x.property).2.1

theorem densityCandidateUnit_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (densityCandidateUnit (n:=n)) := by
  intro x y h
  apply Subtype.ext
  have hq : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have hx := Finset.mem_Icc.mp (Finset.mem_filter.mp x.property).1
  have hy := Finset.mem_Icc.mp (Finset.mem_filter.mp y.property).1
  have hc := congrArg (fun u : (ZMod (2^n-1))ˣ => (u : ZMod (2^n-1))) h
  change (x.val : ZMod (2^n-1)) = (y.val : ZMod (2^n-1)) at hc
  have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hc
  simpa only [Nat.mod_eq_of_lt (show x.val < 2^n-1 by omega),
    Nat.mod_eq_of_lt (show y.val < 2^n-1 by omega)] using hh

theorem admissible_density_subfield_bound {t n : ℕ} (ht : 2 ≤ t) (hn : 0<n)
    (he : Even t) (hdiv : t ∣ n) :
    (n * a n) * Nat.totient (2^t-1) ≤ (t * a t) * Nat.totient (2^n-1) := by
  classical
  let hn2 : 2 ≤ n := ht.trans (Nat.le_of_dvd hn hdiv)
  have qt : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have qn : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn2
  letI : NeZero (2^n-1) := ⟨by omega⟩
  letI : NeZero (2^t-1) := ⟨by omega⟩
  let D := subfield_mersenne_dvd hdiv
  let f := ZMod.unitsMap D
  let p : ↥(densityCandidates n) → ↥(densityCandidates t) := fun x =>
    ⟨x.val % (2^t-1),even_subfield_admissible_residue ht hn he hdiv x.property⟩
  have hp (x : ↥(densityCandidates n)) : f (densityCandidateUnit x) = densityCandidateUnit (p x) := by
    apply Units.ext
    change ((ZMod.unitsMap D (densityCandidateUnit x) : (ZMod (2^t-1))ˣ) : ZMod (2^t-1)) =
      ((x.val % (2^t-1) : ℕ) : ZMod (2^t-1))
    rw [ZMod.unitsMap_val,ZMod.natCast_mod]
    change (ZMod.cast (x.val : ZMod (2^n-1)) : ZMod (2^t-1)) = (x.val : ZMod (2^t-1))
    exact ZMod.cast_natCast D _
  have h := density_bound_of_group_projection f (ZMod.unitsMap_surjective D)
    densityCandidateUnit (densityCandidateUnit_injective hn2) densityCandidateUnit p hp
  simpa only [Fintype.card_coe,ZMod.card_units_eq_totient,densityCandidates,
    admissible_card_eq_mul_a hn2,admissible_card_eq_mul_a ht] using h

theorem density_bound_twelve_of_exact {n : ℕ} (hn : 0<n) (hdiv : 12 ∣ n)
    (h : a 12=3) : 48 * (n*a n) ≤ Nat.totient (2^n-1) := by
  have hb := admissible_density_subfield_bound (t:=12) (by decide) hn (by decide) hdiv
  rw [h] at hb
  have hp : Nat.totient (2^12-1)=1728 := by decide
  rw [hp] at hb
  omega

theorem density_bound_eight_of_exact {n : ℕ} (hn : 0<n) (hdiv : 8 ∣ n)
    (h : a 8=1) : 16 * (n*a n) ≤ Nat.totient (2^n-1) := by
  have hb := admissible_density_subfield_bound (t:=8) (by decide) hn (by decide) hdiv
  rw [h] at hb
  have hp : Nat.totient (2^8-1)=128 := by decide
  rw [hp] at hb
  omega

end MathFleet.W23.A401119
