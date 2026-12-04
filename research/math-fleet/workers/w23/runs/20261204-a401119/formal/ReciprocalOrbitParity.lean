import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Orbit
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

theorem stable_involution_pair_card {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x) :
    s.card = (s.filter (fun x => f x=x)).card +
      2 * ((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card := by
  classical
  let F := s.filter (fun x => f x=x)
  let T := s.filter (fun x => f x≠x)
  let P : α → Finset α := fun x => {x,f x}
  have hpartner (x : α) (hx : x∈T) : f x∈T := by
    obtain ⟨hxs,hne⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hst x hxs,by rw [hi x hxs]; exact Ne.symm hne⟩
  have hflip (x : α) (hx : x∈T) : P (f x)=P x := by
    have hh := hi x (Finset.mem_filter.mp hx).1
    dsimp [P]
    rw [hh,Finset.pair_comm]
  have hbased (x : α) (hx : x∈T) (z : α) (hz : z∈P x) : P z=P x := by
    obtain h | h := Finset.mem_insert.mp hz
    · rw [h]
    · rw [Finset.mem_singleton.mp h,hflip x hx]
  have hd : (↑(T.image P) : Set (Finset α)).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    apply Finset.disjoint_left.mpr
    intro z hz1 hz2
    exact hab ((hbased x hx z hz1).symm.trans (hbased y hy z hz2))
  have hU : (T.image P).biUnion id=T := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,hz⟩ := Finset.mem_biUnion.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain h | h := Finset.mem_insert.mp hz
      · rw [h]; exact hx
      · rw [Finset.mem_singleton.mp h]
        exact hpartner x hx
    · intro hz
      exact Finset.mem_biUnion.mpr ⟨P z,Finset.mem_image.mpr ⟨z,hz,rfl⟩,
        Finset.mem_insert_self _ _⟩
  have ht : T.card = 2*(T.image P).card := by
    calc
      T.card = ((T.image P).biUnion id).card := congrArg Finset.card hU.symm
      _ = ∑ p∈T.image P, p.card := Finset.card_biUnion hd
      _ = ∑ _p∈T.image P, 2 := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact Finset.card_pair (Ne.symm (Finset.mem_filter.mp hx).2)
      _ = 2*(T.image P).card := by simp [Nat.mul_comm]
  have hsum : F.card+T.card=s.card := Finset.card_filter_add_card_filter_not _ _
  change s.card=F.card+2*(T.image P).card
  omega

theorem odd_card_of_only_fixed_point {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hst : ∀ x∈s, f x∈s) (hi : ∀ x∈s, f (f x)=x) (u : α)
    (hu : u∈s) (hfix : f u=u) (honly : ∀ v∈s, f v=v → v=u) : Odd s.card := by
  classical
  have hF : s.filter (fun x => f x=x) = {u} := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hx,hfx⟩
      exact honly x hx hfx
    · rintro rfl
      exact ⟨hu,hfix⟩
  have h := stable_involution_pair_card s f hst hi
  rw [hF,Finset.card_singleton] at h
  exact ⟨((s.filter (fun x => f x≠x)).image (fun x => ({x,f x} : Finset α))).card,by omega⟩

noncomputable def admissiblePowerOrbits (n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 (2^n-2)).filter
    (fun d => Nat.gcd d (2^n-1)=1 ∧ diffUnif n d=4)).image (orbit n)

noncomputable def reciprocalPowerOrbit (n : ℕ) (S : Finset ℕ) : Finset ℕ := S.image (mersenneInverse n)

theorem reciprocal_power_orbit_stable {n : ℕ} (hn : 2≤n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n S∈admissiblePowerOrbits n := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,hf⟩ := Finset.mem_filter.mp hd
  have hI := Finset.mem_Icc.mp hr
  have hlt : d<2^n-1 := by omega
  have hip := mersenne_inverse_pos hn hc
  have hit := mersenne_inverse_lt hn d
  have hiu := mersenne_inverse_coprime hc
  have hiE := mersenne_inverse_spec hc
  change (d*mersenneInverse n d)%(2^n-1)=1%(2^n-1) at hiE
  rw [Nat.mod_eq_of_lt (mersenne_one_lt hn)] at hiE
  have hinv := diffUnif_eq_of_mod_inverse n d (mersenneInverse n d) (by omega) (by omega)
    (by omega) hiE
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn hlt hc]
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hip,by omega⟩,hiu,hinv.symm.trans hf⟩,rfl⟩

theorem reciprocal_power_orbit_involution {n : ℕ} (hn : 2≤n)
    (S : Finset ℕ) (hS : S∈admissiblePowerOrbits n) :
    reciprocalPowerOrbit n (reciprocalPowerOrbit n S)=S := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨hr,hc,_⟩ := Finset.mem_filter.mp hd
  have hb := Finset.mem_Icc.mp hr
  have ht : d<2^n-1 := by omega
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn ht hc,
    mersenne_inverse_image_orbit hn (mersenne_inverse_lt hn d) (mersenne_inverse_coprime hc),
    mersenne_inverse_involution ht hc]

theorem odd_a_of_only_inverse_fixed {n : ℕ} (hn : 2≤n) (he : Even n)
    (honly : ∀ S∈admissiblePowerOrbits n, reciprocalPowerOrbit n S=S →
      S=orbit n (2^n-2)) : Odd (a n) := by
  apply odd_card_of_only_fixed_point (admissiblePowerOrbits n) (reciprocalPowerOrbit n)
    (reciprocal_power_orbit_stable hn) (reciprocal_power_orbit_involution hn)
    (orbit n (2^n-2)) (inverse_orbit_mem hn he) _ honly
  unfold reciprocalPowerOrbit
  rw [mersenne_inverse_image_orbit hn (by have h := mersenne_one_lt hn; omega)
    (inverse_exponent_gcd hn),mersenne_inverse_of_inverse_exponent hn]

end MathFleet.W23.A401119
