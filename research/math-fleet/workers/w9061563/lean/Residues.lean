import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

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

lemma mul_card_le_residue_span (S : Finset ℕ) {a N q : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) :
    q * S.card ≤ (S.image (fun x => x % q)).card * (N - a + q) := by
  have hc := Nat.mul_le_mul_left q (card_le_residues_mul_ceiling S hq hs)
  have hb := Nat.mod_add_div (N-a+(q-1)) q
  have hB : q * ((N-a+(q-1))/q) ≤ N-a+q := by omega
  calc
    _ ≤ q * ((S.image (fun x => x % q)).card * ((N-a+(q-1))/q)) := hc
    _ = (S.image (fun x => x % q)).card * (q * ((N-a+(q-1))/q)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hB

lemma card_le_residue_mul_h (S : Finset ℕ) {a N q h : ℕ} (hq : 0 < q)
    (hs : S ⊆ Finset.Ioc a N) (hN : N < 2*a) (ha : a = q*h) :
    S.card ≤ (S.image (fun x => x % q)).card * h := by
  apply (card_le_residues_mul_ceiling S hq hs).trans
  apply Nat.mul_le_mul_left
  have hlt : (N-a+(q-1))/q < h+1 := by
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm h q, ← ha]
    omega
  omega

