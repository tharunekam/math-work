import W34Maximum

/-!
# Re-encoding several residue classes of a B_h set

A cyclic address code separates multisets of residue labels by the sum of
their addresses modulo its modulus. This permits the selected quotient
coordinates to be stacked inside a shorter integer interval.
-/

namespace W34ResidueUnionCodes

open W34B3 W34Maximum

/-- Separation of all length-h label multisets, allowing repeated labels. -/
def Separates (R : Finset ℕ) (u h : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ p q : Multiset ℕ, p.card = h → q.card = h →
    (∀ a ∈ p, a ∈ R) → (∀ a ∈ q, a ∈ R) →
    (p.map c).sum % u = (q.map c).sum % u → p = q

def encode (Q u : ℕ) (c : ℕ → ℕ) (a : ℕ) : ℕ :=
  u * (a / Q) + c (a % Q) + 1

theorem sum_encode (Q u : ℕ) (c : ℕ → ℕ) (n : Multiset ℕ) :
    (n.map (encode Q u c)).sum =
      u * (n.map (fun a => a / Q)).sum +
        ((n.map (fun a => a % Q)).map c).sum + n.card := by
  induction n using Multiset.induction_on with
  | empty => simp
  | cons a n ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, ih, encode]
    ring

theorem sum_quotient_remainder (Q : ℕ) (n : Multiset ℕ) :
    n.sum = Q * (n.map (fun a => a / Q)).sum + (n.map (fun a => a % Q)).sum := by
  induction n using Multiset.induction_on with
  | empty => simp
  | cons a n ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.mul_add]
    have ha := Nat.div_add_mod a Q
    omega

theorem isBh_image_encode {A R : Finset ℕ} {Q u h : ℕ} {c : ℕ → ℕ}
    (hA : IsBh A h) (hu : 0 < u) (hR : ∀ a ∈ A, a % Q ∈ R)
    (hcode : Separates R u h c) : IsBh (A.image (encode Q u c)) h := by
  intro p q hpc hqc hp hq hs
  obtain ⟨x,hx,he⟩ := multiset_lift_image A (encode Q u c) p hp
  obtain ⟨y,hy,hf⟩ := multiset_lift_image A (encode Q u c) q hq
  have hxc : x.card = h := by simpa only [← he, Multiset.card_map] using hpc
  have hyc : y.card = h := by simpa only [← hf, Multiset.card_map] using hqc
  rw [← he, ← hf, sum_encode, sum_encode, hxc, hyc] at hs
  have hadd := Nat.add_right_cancel hs
  have hmod := congrArg (fun v : ℕ => v % u) hadd
  simp only [Nat.mul_add_mod_self_left] at hmod
  have hmem (n : Multiset ℕ) (hn : ∀ a ∈ n, a ∈ A) :
      ∀ b ∈ n.map (fun a => a % Q), b ∈ R := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hb
    exact hR a (hn a ha)
  have hr := hcode (x.map (fun a => a % Q)) (y.map (fun a => a % Q))
    (by simpa only [Multiset.card_map] using hxc)
    (by simpa only [Multiset.card_map] using hyc)
    (hmem x hx) (hmem y hy) hmod
  rw [hr] at hadd
  have hdiv := Nat.eq_of_mul_eq_mul_left hu (Nat.add_right_cancel hadd)
  have hsum : x.sum = y.sum := by
    rw [sum_quotient_remainder Q x, sum_quotient_remainder Q y, hdiv, hr]
  obtain rfl := hA x y hxc hyc hx hy hsum
  exact he.symm.trans hf

theorem encode_injOn {A R : Finset ℕ} {Q u : ℕ} {c : ℕ → ℕ}
    (hu : 0 < u) (hR : ∀ a ∈ A, a % Q ∈ R)
    (hlt : ∀ r ∈ R, c r < u) (hinj : Set.InjOn c (R : Set ℕ)) :
    Set.InjOn (encode Q u c) (A : Set ℕ) := by
  intro x hx y hy he
  change u*(x/Q) + c (x%Q) + 1 = u*(y/Q) + c (y%Q) + 1 at he
  have hadd := Nat.add_right_cancel he
  have hm := congrArg (fun v : ℕ => v % u) hadd
  have hc : c (x%Q) = c (y%Q) := by
    simpa only [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (hlt _ (hR x hx)),
      Nat.mod_eq_of_lt (hlt _ (hR y hy))] using hm
  have hr := hinj (hR x hx) (hR y hy) hc
  rw [hc] at hadd
  have hd := Nat.eq_of_mul_eq_mul_left hu (Nat.add_right_cancel hadd)
  calc
    x = Q*(x/Q) + x%Q := (Nat.div_add_mod x Q).symm
    _ = Q*(y/Q) + y%Q := by rw [hr,hd]
    _ = y := Nat.div_add_mod y Q

theorem filtered_card_le_maxCard {A R : Finset ℕ} {N Q u h : ℕ} {c : ℕ → ℕ}
    (hI : A ⊆ Finset.Icc 1 N) (hA : IsBh A h) (hu : 0 < u)
    (hlt : ∀ r ∈ R, c r < u) (hinj : Set.InjOn c (R : Set ℕ))
    (hcode : Separates R u h c) :
    (A.filter (fun a => a%Q ∈ R)).card ≤ maxCard (u*(N/Q+1)) h := by
  let X := A.filter (fun a => a%Q ∈ R)
  have hXA : X ⊆ A := Finset.filter_subset _ _
  have hR : ∀ a ∈ X, a%Q ∈ R := fun _ ha => (Finset.mem_filter.mp ha).2
  have henc := isBh_image_encode (isBh_mono_set hA hXA) hu hR hcode
  have hcard : (X.image (encode Q u c)).card = X.card :=
    Finset.card_image_iff.mpr (encode_injOn hu hR hlt hinj)
  change X.card ≤ _
  rw [← hcard]
  apply card_le_maxCard _ henc
  intro b hb
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
  have hN := (Finset.mem_Icc.mp (hI (hXA ha))).2
  have hdiv : u*(a/Q) ≤ u*(N/Q) := Nat.mul_le_mul_left u (Nat.div_le_div_right hN)
  have hc := hlt _ (hR a ha)
  apply Finset.mem_Icc.mpr
  unfold encode
  rw [Nat.mul_add, Nat.mul_one]
  constructor <;> omega

end W34ResidueUnionCodes
