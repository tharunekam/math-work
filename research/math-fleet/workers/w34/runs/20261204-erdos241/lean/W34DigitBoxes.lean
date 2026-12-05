import W34ResidueUnionCodes

/-! # Successive cyclic address codes for mixed-radix digit windows -/

namespace W34DigitBoxes

open W34B3 W34Maximum W34ResidueUnionCodes

structure Digit where
  radix : ℕ
  modulus : ℕ
  labels : Finset ℕ
  address : ℕ → ℕ

structure Valid (d : Digit) (h : ℕ) : Prop where
  modulus_pos : 0 < d.modulus
  address_lt : ∀ r ∈ d.labels, d.address r < d.modulus
  address_inj : Set.InjOn d.address (d.labels : Set ℕ)
  separates : Separates d.labels d.modulus h d.address

def Admissible : List Digit → ℕ → Prop
  | [], _ => True
  | d :: ds, a => a % d.radix ∈ d.labels ∧ Admissible ds (a / d.radix)

def pack : List Digit → ℕ → ℕ
  | [], a => a
  | d :: ds, a => d.modulus * pack ds (a / d.radix) + d.address (a % d.radix)

def capacity : List Digit → ℕ → ℕ
  | [], N => N+1
  | d :: ds, N => d.modulus * capacity ds (N/d.radix)

theorem capacity_eq (ds : List Digit) (N : ℕ) :
    capacity ds N = (ds.map Digit.modulus).prod * (N / (ds.map Digit.radix).prod + 1) := by
  induction ds generalizing N with
  | nil => simp [capacity]
  | cons d ds ih =>
    simp only [capacity, List.map_cons, List.prod_cons, ih,
      Nat.div_div_eq_div_mul, Nat.mul_assoc]

theorem pack_lt_capacity {h : ℕ} (ds : List Digit) (hv : ∀ d ∈ ds, Valid d h)
    {a N : ℕ} (ha : Admissible ds a) (hN : a ≤ N) : pack ds a < capacity ds N := by
  induction ds generalizing a N with
  | nil => exact Nat.lt_succ_of_le hN
  | cons d ds ih =>
    have hd := hv d (List.mem_cons_self ..)
    have ht := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
      ha.2 (Nat.div_le_div_right hN : a / d.radix ≤ N / d.radix)
    calc
      pack (d :: ds) a < d.modulus * pack ds (a / d.radix) + d.modulus :=
        Nat.add_lt_add_left (hd.address_lt _ ha.1) _
      _ = d.modulus * (pack ds (a / d.radix) + 1) := by ring
      _ ≤ capacity (d :: ds) N := Nat.mul_le_mul_left _ ht

theorem pack_injective_on_labels {h : ℕ} (ds : List Digit)
    (hv : ∀ d ∈ ds, Valid d h) {a b : ℕ}
    (ha : Admissible ds a) (hb : Admissible ds b) (he : pack ds a = pack ds b) : a=b := by
  induction ds generalizing a b with
  | nil => exact he
  | cons d ds ih =>
    have hd := hv d (List.mem_cons_self ..)
    change d.modulus * pack ds (a / d.radix) + d.address (a % d.radix) =
      d.modulus * pack ds (b / d.radix) + d.address (b % d.radix) at he
    have hc : d.address (a % d.radix) = d.address (b % d.radix) := by
      simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hd.address_lt _ ha.1),
        Nat.mod_eq_of_lt (hd.address_lt _ hb.1)] using congrArg (fun v => v % d.modulus) he
    have hr := hd.address_inj ha.1 hb.1 hc
    rw [hc] at he
    have he' := Nat.eq_of_mul_eq_mul_left hd.modulus_pos (Nat.add_right_cancel he)
    have hq := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) ha.2 hb.2 he'
    calc
      a = d.radix*(a/d.radix)+a%d.radix := (Nat.div_add_mod a d.radix).symm
      _ = d.radix*(b/d.radix)+b%d.radix := by rw [hq,hr]
      _ = b := Nat.div_add_mod b d.radix

theorem sum_pack_cons (d : Digit) (ds : List Digit) (z : Multiset ℕ) :
    (z.map (pack (d::ds))).sum =
      d.modulus * ((z.map (fun a => a/d.radix)).map (pack ds)).sum +
      ((z.map (fun a => a%d.radix)).map d.address).sum := by
  induction z using Multiset.induction_on with
  | empty => simp
  | cons a z ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [ih, show pack (d::ds) a = d.modulus * pack ds (a/d.radix) + d.address (a%d.radix) from rfl]
    ring

theorem pack_reflects_sum {h : ℕ} (ds : List Digit) (hv : ∀ d ∈ ds, Valid d h)
    (x y : Multiset ℕ) (hxc : x.card=h) (hyc : y.card=h)
    (hx : ∀ a ∈ x, Admissible ds a) (hy : ∀ a ∈ y, Admissible ds a)
    (he : (x.map (pack ds)).sum = (y.map (pack ds)).sum) : x.sum = y.sum := by
  induction ds generalizing x y with
  | nil => simpa only [show pack [] = id from rfl, Multiset.map_id] using he
  | cons d ds ih =>
    have hd := hv d (List.mem_cons_self ..)
    rw [sum_pack_cons, sum_pack_cons] at he
    have hmod := congrArg (fun v => v % d.modulus) he
    simp only [Nat.mul_add_mod_self_left] at hmod
    have hrem (t : Multiset ℕ) (hm : ∀ a ∈ t, Admissible (d::ds) a) :
        ∀ b ∈ t.map (fun a => a%d.radix), b ∈ d.labels := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
      exact (hm a ha).1
    have htail (t : Multiset ℕ) (hm : ∀ a ∈ t, Admissible (d::ds) a) :
        ∀ b ∈ t.map (fun a => a/d.radix), Admissible ds b := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
      exact (hm a ha).2
    have hr := hd.separates (x.map (fun a => a%d.radix)) (y.map (fun a => a%d.radix))
      (by simpa only [Multiset.card_map] using hxc)
      (by simpa only [Multiset.card_map] using hyc) (hrem x hx) (hrem y hy) hmod
    rw [hr] at he
    have he' := Nat.eq_of_mul_eq_mul_left hd.modulus_pos (Nat.add_right_cancel he)
    have hq := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
      (x.map (fun a => a/d.radix)) (y.map (fun a => a/d.radix))
      (by simpa only [Multiset.card_map] using hxc)
      (by simpa only [Multiset.card_map] using hyc) (htail x hx) (htail y hy) he'
    rw [sum_quotient_remainder d.radix x, sum_quotient_remainder d.radix y, hr, hq]

theorem isBh_image_pack {A : Finset ℕ} {h : ℕ} (ds : List Digit)
    (hv : ∀ d ∈ ds, Valid d h) (hA : IsBh A h) (ha : ∀ a ∈ A, Admissible ds a) :
    IsBh (A.image (pack ds)) h := by
  intro p q hpc hqc hp hq he
  obtain ⟨x,hx,hxp⟩ := multiset_lift_image A (pack ds) p hp
  obtain ⟨y,hy,hyq⟩ := multiset_lift_image A (pack ds) q hq
  have hxc : x.card=h := by simpa only [← hxp, Multiset.card_map] using hpc
  have hyc : y.card=h := by simpa only [← hyq, Multiset.card_map] using hqc
  rw [← hxp,← hyq] at he
  have hsum := pack_reflects_sum ds hv x y hxc hyc
    (fun a h => ha a (hx a h)) (fun a h => ha a (hy a h)) he
  obtain rfl := hA x y hxc hyc hx hy hsum
  exact hxp.symm.trans hyq

noncomputable def selected (A : Finset ℕ) (ds : List Digit) : Finset ℕ :=
  open scoped Classical in A.filter (Admissible ds)

theorem selected_card_le_maxCard {A : Finset ℕ} {N h : ℕ} (ds : List Digit)
    (hv : ∀ d ∈ ds, Valid d h) (hI : A ⊆ Finset.Icc 1 N) (hA : IsBh A h) :
    (selected A ds).card ≤ maxCard ((ds.map Digit.modulus).prod *
      (N/(ds.map Digit.radix).prod+1)) h := by
  classical
  let X := selected A ds
  have hsub : X ⊆ A := Finset.filter_subset _ _
  have hAd (a : ℕ) (ha : a ∈ X) : Admissible ds a := (Finset.mem_filter.mp ha).2
  let Y := X.image (pack ds)
  have hY : IsBh Y h := isBh_image_pack ds hv (isBh_mono_set hA hsub) hAd
  have hcy : Y.card=X.card := Finset.card_image_iff.mpr
    (fun a ha b hb he => pack_injective_on_labels ds hv (hAd a ha) (hAd b hb) he)
  let sh (x : ℕ) := 1*x+1
  have hshift : Function.Injective sh := by
    intro a b he
    change 1*a+1=1*b+1 at he
    omega
  have hcz := Finset.card_image_of_injective Y hshift
  have hz : IsBh (Y.image sh) h := isBh_image_affine (c := 1) (d := 1) hY (by decide)
  change X.card ≤ _
  rw [← hcy, ← hcz, ← capacity_eq]
  apply card_le_maxCard _ hz
  intro b hb
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  have hlt := pack_lt_capacity ds hv (hAd a ha) (Finset.mem_Icc.mp (hI (hsub ha))).2
  change 1*pack ds a+1 ∈ Finset.Icc 1 (capacity ds N)
  rw [Finset.mem_Icc,one_mul]
  omega

end W34DigitBoxes
