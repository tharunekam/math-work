import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.FiberScaling
import FleetResearch.W23.A401119.Orbit
import FleetResearch.W23.A401119.EightExact
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def binaryWeight (d : ℕ) : ℕ := d.bitIndices.length

theorem binary_weight_double (d : ℕ) : binaryWeight (2 * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_mul, List.length_map]

theorem binary_weight_odd (d : ℕ) : binaryWeight (2 * d + 1) = binaryWeight d + 1 := by
  simp only [binaryWeight, Nat.bitIndices_two_mul_add_one, List.length_cons, List.length_map]

theorem binary_weight_shift (k d : ℕ) : binaryWeight (2 ^ k * d) = binaryWeight d := by
  simp only [binaryWeight, Nat.bitIndices_two_pow_mul, List.length_map]

theorem binary_weight_high_bit {k x : ℕ} (hx : x < 2 ^ k) :
    binaryWeight (2 ^ k + x) = binaryWeight x + 1 := by
  have hnot : k ∉ x.bitIndices.toFinset := by
    intro h
    exact (Nat.not_le_of_lt hx) (Nat.two_pow_le_of_mem_bitIndices (List.mem_toFinset.mp h))
  have hsum : (∑ i ∈ insert k x.bitIndices.toFinset, 2 ^ i) = 2 ^ k + x := by
    rw [Finset.sum_insert hnot, Finset.sum_toFinset_bitIndices_two_pow]
  have hbits : (2 ^ k + x).bitIndices.toFinset = insert k x.bitIndices.toFinset := by
    rw [← hsum, Finset.toFinset_bitIndices_sum_two_pow]
  have hc := congrArg Finset.card hbits
  rw [Finset.card_insert_of_notMem hnot,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hc
  exact hc

theorem binary_weight_double_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) :
    binaryWeight ((2 * d) % (2 ^ n - 1)) = binaryWeight d := by
  have hq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = 2 * 2 ^ (n - 1) := by rw [pow_succ, Nat.mul_comm]
  by_cases hlo : d < 2 ^ (n - 1)
  · rw [Nat.mod_eq_of_lt (by omega : 2 * d < 2 ^ n - 1), binary_weight_double]
  · let x := d - 2 ^ (n - 1)
    have hdx : 2 ^ (n - 1) + x = d := by dsimp [x]; omega
    have hx : x < 2 ^ (n - 1) := by omega
    have hmul : 2 * d = (2 ^ n - 1) + (2 * x + 1) := by omega
    have hrem : 2 * x + 1 < 2 ^ n - 1 := by omega
    rw [hmul, Nat.add_mod_left, Nat.mod_eq_of_lt hrem, binary_weight_odd,
      ← hdx, binary_weight_high_bit hx]

theorem binary_weight_power_shift_mod {n d : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1) (t : ℕ) :
    binaryWeight ((2 ^ t * d) % (2 ^ n - 1)) = binaryWeight d := by
  induction t with
  | zero => simp only [pow_zero, one_mul, Nat.mod_eq_of_lt hd]
  | succ t ih =>
    have hm : 0 < 2 ^ n - 1 := by omega
    have hshift : (2 * ((2 ^ t * d) % (2 ^ n - 1))) % (2 ^ n - 1) =
        (2 ^ (t + 1) * d) % (2 ^ n - 1) := by
      simpa only [pow_one, Nat.add_comm 1 t] using shift_comp n d 1 t
    rw [← hshift, binary_weight_double_mod hn (Nat.mod_lt _ hm), ih]

theorem binary_weight_of_orbit_mem {n d e : ℕ} (hn : 2 ≤ n) (hd : d < 2 ^ n - 1)
    (he : e ∈ orbit n d) : binaryWeight e = binaryWeight d := by
  rcases Finset.mem_image.mp he with ⟨t, _ht, rfl⟩
  exact binary_weight_power_shift_mod hn hd t



open OMA.S_oeis_a401119

theorem binary_weight_succ_le (d : ℕ) : binaryWeight (d+1) ≤ binaryWeight d+1 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · subst d
      decide
    let a := d/2
    have hsmall : a < d := by dsimp [a]; omega
    have hsplit : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    rcases hsplit with h | h
    · rw [h,binary_weight_odd,binary_weight_double]
    · have he : d+1=2*(a+1) := by omega
      rw [he,binary_weight_double,h,binary_weight_odd]
      have ha := ih a hsmall
      omega

theorem binary_weight_mersenne_reduction_le {m : ℕ} (hm : 2 ≤ m) (d : ℕ) :
    binaryWeight (d%(2^m-1)) ≤ binaryWeight d := by
  let M := 2^m-1
  have hMp : 0 < M := by
    have hq : 4 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    dsimp [M]
    omega
  change binaryWeight (d%M) ≤ binaryWeight d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hz : d=0
    · simp [hz]
    let a := d/2
    have ha : a < d := by dsimp [a]; omega
    have har : a%M < M := Nat.mod_lt _ hMp
    let r := (2*(a%M))%M
    have hrem : (2*a)%M=r := (Nat.mul_mod_mod _ _ _).symm
    have hr : r < M := Nat.mod_lt _ hMp
    have hw : binaryWeight r=binaryWeight (a%M) := binary_weight_double_mod hm har
    have hi := ih a ha
    have hd : d=2*a ∨ d=2*a+1 := by dsimp [a]; omega
    rcases hd with hd | hd
    · rw [hd,hrem,hw,binary_weight_double]
      exact hi
    · have hmod : (2*a+1)%M=(r+1)%M := by rw [←hrem,Nat.mod_add_mod]
      rw [hd,hmod,binary_weight_odd]
      by_cases hlt : r+1 < M
      · rw [Nat.mod_eq_of_lt hlt]
        have hs := binary_weight_succ_le r
        omega
      · have he : r+1=M := by omega
        rw [he,Nat.mod_self]
        change 0 ≤ _
        exact Nat.zero_le _

theorem eight_divides_min_binary_weight {n d : ℕ} (hn : 0 < n) (hn8 : 8 ∣ n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) : 7 ≤ binaryWeight d := by
  have horb := unique_inverse_projection_mod_255 hn hn8 hd
  have hm : d%255 ∈ orbit 8 (d%255) := by
    apply Finset.mem_image.mpr
    exact ⟨0,by decide,by simp⟩
  rw [horb] at hm
  have hwt := binary_weight_of_orbit_mem (n:=8) (d:=254) (e:=d%255)
    (by decide) (by decide) hm
  have hbase : binaryWeight 254=7 := by decide
  have hred := binary_weight_mersenne_reduction_le (m:=8) (by decide) d
  change binaryWeight (d%255) ≤ binaryWeight d at hred
  omega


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
  let : NeZero (2^n-1) := ⟨by omega⟩
  let : NeZero (2^t-1) := ⟨by omega⟩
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
  have cn (k : ℕ) (hk : 2≤k) : Fintype.card ↥(densityCandidates k)=k*a k := by
    calc
      Fintype.card ↥(densityCandidates k) = (densityCandidates k).card := Fintype.card_coe _
      _ = k*a k := admissible_card_eq_mul_a hk
  simpa only [cn n hn2,cn t ht,ZMod.card_units_eq_totient] using h

theorem density_bound_twelve_of_exact {n : ℕ} (hn : 0<n) (hdiv : 12 ∣ n)
    (h : a 12=3) : 48 * (n*a n) ≤ Nat.totient (2^n-1) := by
  have hb := admissible_density_subfield_bound (t:=12) (by decide) hn (by decide) hdiv
  rw [h] at hb
  have hp : Nat.totient (2^12-1)=1728 := by
    change Nat.totient 4095=1728
    calc
      Nat.totient 4095 = ((Nat.totient 9*Nat.totient 5)*Nat.totient 7)*Nat.totient 13 := by
        rw [show 4095=315*13 by decide,Nat.totient_mul (by decide : Nat.Coprime 315 13),
          show 315=45*7 by decide,Nat.totient_mul (by decide : Nat.Coprime 45 7),
          show 45=9*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 9 5)]
      _ = 1728 := by decide +kernel
  rw [hp] at hb
  omega

theorem density_bound_eight_of_exact {n : ℕ} (hn : 0<n) (hdiv : 8 ∣ n)
    (h : a 8=1) : 16 * (n*a n) ≤ Nat.totient (2^n-1) := by
  have hb := admissible_density_subfield_bound (t:=8) (by decide) hn (by decide) hdiv
  rw [h] at hb
  have hp : Nat.totient (2^8-1)=128 := by
    change Nat.totient 255=128
    calc
      Nat.totient 255 = (Nat.totient 3*Nat.totient 5)*Nat.totient 17 := by
        rw [show 255=15*17 by decide,Nat.totient_mul (by decide : Nat.Coprime 15 17),
          show 15=3*5 by decide,Nat.totient_mul (by decide : Nat.Coprime 3 5)]
      _ = 128 := by decide +kernel
  rw [hp] at hb
  omega


theorem density_bound_eight {n : ℕ} (hn : 0<n) (hdiv : 8 ∣ n) :
    16*(n*a n) ≤ Nat.totient (2^n-1) :=
  density_bound_eight_of_exact hn hdiv dimension_eight_exact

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

end MathFleet.W23.A401119
