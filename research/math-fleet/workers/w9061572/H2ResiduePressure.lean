import Mathlib

namespace Erdos13ResiduePressure

open Finset


lemma card_le_residues_mul_ceiling (S : Finset ℕ) {a N q : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) :
    S.card ≤ (S.image (fun x => x % q)).card * ((N - a + (q - 1)) / q) := by
  classical
  let B := (N - a + (q - 1)) / q
  let f : ℕ → ℕ × ℕ := fun x => (x % q, (x - (a + 1)) / q)
  have maps : Set.MapsTo f (S : Set ℕ)
      (((S.image (fun x => x % q)).product (range B) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx
    change x ∈ S at hx
    obtain ⟨hax, hxN⟩ := mem_Ioc.mp (hs hx)
    apply mem_product.mpr
    refine ⟨mem_image.mpr ⟨x, hx, rfl⟩, mem_range.mpr ?_⟩
    change (x - (a + 1)) / q < (N - a + (q - 1)) / q
    have h := Nat.div_le_div_right (c := q) (show (x - (a + 1)) + q ≤ N - a + (q - 1) by omega)
    rwa [Nat.add_div_right _ hq] at h
  have injective : Set.InjOn f (S : Set ℕ) := by
    intro x hx y hy heq
    obtain ⟨hx₁, hx₂⟩ := mem_Ioc.mp (hs hx)
    obtain ⟨hy₁, hy₂⟩ := mem_Ioc.mp (hs hy)
    have hr : x % q = y % q := congrArg Prod.fst heq
    have hd : (x - (a+1)) / q = (y - (a+1)) / q := congrArg Prod.snd heq
    have hm : Nat.ModEq q ((a+1)+(x-(a+1))) ((a+1)+(y-(a+1))) := by
      rw [show (a+1)+(x-(a+1))=x by omega, show (a+1)+(y-(a+1))=y by omega]
      exact hr
    have hh : (x - (a+1)) % q = (y - (a+1)) % q := Nat.ModEq.add_left_cancel' _ hm
    have hsum := Nat.mod_add_div (x-(a+1)) q
    rw [hh, hd, Nat.mod_add_div] at hsum
    omega
  simpa [B] using card_le_card_of_injOn f maps injective

/-- If the strict dilation hypothesis holds, the last q blocks occupy more
than q/(r+1) residue classes modulo q. -/
theorem residue_pressure {r m q : ℕ} (A : Finset ℕ) (hq : 0 < q) (hqm : q ≤ m)
    (limit : ∀ x ∈ A, x ≤ (r+1)*m)
    (strict : ∀ d t : ℕ, 0 < d → t < m →
      m < t + (A.filter (fun x => ¬(d ∣ x ∧ x ≤ d*((r+1)*t)))).card) :
    q < (r+1) * ((A.filter (fun x => (r+1)*(m-q) < x)).image (fun x => x % q)).card := by
  classical
  let t := m-q
  let S := A.filter (fun x => (r+1)*t < x)
  have split : m = t + q := by dsimp [t]; omega
  have recur := strict 1 t (by decide) (by omega)
  have lower : q < S.card := by
    simp only [one_dvd, true_and, one_mul, not_le] at recur
    change q < (A.filter (fun x => (r+1)*t < x)).card
    omega
  have within : S ⊆ Ioc ((r+1)*t) ((r+1)*m) := by
    intro x hx
    obtain ⟨hA, hgt⟩ := mem_filter.mp hx
    exact mem_Ioc.mpr ⟨hgt, limit x hA⟩
  have count := card_le_residues_mul_ceiling S hq within
  have rounded : ((r+1)*m - (r+1)*t + (q-1))/q ≤ r+1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    have span : (r+1)*m - (r+1)*t = (r+1)*q := by
      rw [split, Nat.mul_add, Nat.add_sub_cancel_left]
    rw [span]
    calc
      (r+1)*q + (q-1) < (r+1)*q + q := Nat.add_lt_add_left (by omega) _
      _ = (r+1).succ * q := (Nat.succ_mul (r+1) q).symm
  change q < (r+1) * (S.image (fun x => x % q)).card
  simpa only [Nat.mul_comm (r+1)] using lower.trans_le
    (count.trans (Nat.mul_le_mul_left _ rounded))

/-- The residues of any finite natural set modulo a product of coprime
moduli inject into the Cartesian product of its two projected supports. -/
theorem card_residue_product (S : Finset ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (cop : u.Coprime v) :
    (S.image (fun x => x % (u*v))).card ≤
      (S.image (fun x => x % u)).card * (S.image (fun x => x % v)).card := by
  classical
  let X := S.image (fun x => x % (u*v))
  let U := S.image (fun x => x % u)
  let V := S.image (fun x => x % v)
  let f : ℕ → ℕ × ℕ := fun x => (x%u,x%v)
  have udiv : u ∣ u*v := dvd_mul_right _ _
  have vdiv : v ∣ u*v := dvd_mul_left _ _
  have maps : Set.MapsTo f (X : Set ℕ) ((U.product V : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image.mpr ⟨y,hy,(Nat.mod_mod_of_dvd y udiv).symm⟩,
      mem_image.mpr ⟨y,hy,(Nat.mod_mod_of_dvd y vdiv).symm⟩⟩
  have inj : Set.InjOn f (X : Set ℕ) := by
    intro x hx y hy h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    have h₁ : Nat.ModEq u (z%(u*v)) (w%(u*v)) := congrArg Prod.fst h
    have h₂ : Nat.ModEq v (z%(u*v)) (w%(u*v)) := congrArg Prod.snd h
    have h₃ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨h₁,h₂⟩
    change (z%(u*v))%(u*v) = (w%(u*v))%(u*v) at h₃
    simpa only [Nat.mod_mod] using h₃
  simpa [X,U,V] using card_le_card_of_injOn f maps inj

/-- Two coprime low-pivot moduli force the product of their tail support
sizes above the strict density threshold. -/
theorem low_pivot_product {r m u v a b : ℕ} (A : Finset ℕ)
    (hu : 0 < u) (hv : 0 < v) (cop : u.Coprime v) (small : 2*(u*v) ≤ m)
    (left : 2*a ≤ (r+1)*m) (right : 2*b ≤ (r+1)*m)
    (limit : ∀ x ∈ A, x ≤ (r+1)*m)
    (strict : ∀ d t : ℕ, 0 < d → t < m →
      m < t + (A.filter (fun x => ¬(d ∣ x ∧ x ≤ d*((r+1)*t)))).card) :
    u*v < (r+1)*((A.filter (fun x => a < x)).image (fun x => x % u)).card *
      ((A.filter (fun x => b < x)).image (fun x => x % v)).card := by
  classical
  let q := u*v
  have qp : 0 < q := Nat.mul_pos hu hv
  have qs : 2*q ≤ m := small
  have qm : q ≤ m := by omega
  let S := A.filter (fun x => (r+1)*(m-q) < x)
  have double : m ≤ 2*(m-q) := by omega
  have half := Nat.mul_le_mul_left (r+1) double
  have da : a ≤ (r+1)*(m-q) := by nlinarith only [left, half]
  have db : b ≤ (r+1)*(m-q) := by nlinarith only [right, half]
  have incl (c k : ℕ) (hc : c ≤ (r+1)*(m-q)) :
      (S.image (fun x => x%k)).card ≤ ((A.filter (fun x => c<x)).image (fun x => x%k)).card := by
    apply card_le_card
    apply image_subset_image
    intro x hx
    obtain ⟨hxA,hxt⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxA,hc.trans_lt hxt⟩
  have hq := residue_pressure A qp qm limit strict
  change q < (r+1) * (S.image (fun x => x % (u*v))).card at hq
  have prod := (card_residue_product S hu hv cop).trans
    (Nat.mul_le_mul (incl a u da) (incl b v db))
  simpa only [Nat.mul_assoc] using hq.trans_le (Nat.mul_le_mul_left (r+1) prod)

end Erdos13ResiduePressure
