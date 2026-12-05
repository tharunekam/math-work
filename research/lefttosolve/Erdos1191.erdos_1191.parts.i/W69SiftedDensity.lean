import W69SiftedBins
import W69DyadicEnergy
import W69Density
import Mathlib.Data.Nat.Nth

/-! # Vanishing critical lower density for Sidon sets with thin residue support -/

namespace Erdos1191Research

/-- A small occupied fraction forces an explicit violation of the critical rank
cap in the finite window `[p,2p]`. The tail hypothesis need only be used for
indices less than `4^p`. -/
theorem rank_escape_in_sieved_window (a : ℕ → ℕ) (ha : StrictMono a)
    (hs : IsSidon (Set.range a)) (m d L p : ℕ) (R : Finset ℕ)
    (hm : 0 < m) (hsmall : (96*d)*R.card < m)
    (hres : ∀ i ≥ L, i < (2^p)^2 → a i % m ∈ R)
    (hL : 2*L ≤ p) (hlarge : 24*R.card < p) :
    ∃ k, p ≤ k ∧ k ≤ 2*p ∧ d*k*(2^k)^2 < a (2^k) := by
  classical
  by_contra! cap
  let u := 2^p
  let t := d*(2*p)*u^2+1
  let F := (Finset.Ico L (u^2)).image a
  let b (j : ℕ) := (F.filter (fun x => x / t = j)).card
  have ht : 0 < t := Nat.succ_pos _
  have hu : 0 < u := pow_pos (by decide : 0 < 2) _
  have hf : IsSidon (F : Set ℕ) := by
    apply Set.IsSidon.subset hs
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i,rfl⟩
  have hcard : F.card ≤ u^2 := by
    dsimp [F]
    rw [Finset.card_image_of_injective _ ha.injective, Nat.card_Ico]
    omega
  have hR : (F.image (fun x => x % m)).card ≤ R.card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨_,hb,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hb
    exact hres i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  have hprefix (k : ℕ) (hk : k ≤ p) :
      u*2^k ≤ 2*(∑ j ∈ Finset.range (4^k), b j) := by
    let r := 2^(p+k)
    have hr : r = u * 2^k := pow_add _ _ _
    have hkr : r ≤ u^2 := by
      rw [hr, pow_two]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)
    have hLr : 2*L ≤ r := by
      apply hL.trans
      exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right p k))
    have h4k : (4:ℕ)^k = (2^k)^2 := by
      rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_mul, Nat.mul_comm 2 k]
    have har : a r < (4^k)*t := by
      have hc := cap (p+k) (Nat.le_add_right p k) (by omega)
      change a r ≤ d*(p+k)*r^2 at hc
      have hmajor := Nat.mul_le_mul_right (r^2) (Nat.mul_le_mul_left d (show p+k ≤ 2*p by omega))
      have he : d*(2*p)*r^2 = (4^k)*(d*(2*p)*u^2) := by rw [hr,h4k]; ring
      apply (hc.trans (hmajor.trans he.le)).trans_lt
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (pow_pos (by decide) _)
    have sub : (Finset.Ico L r).image a ⊆ F.filter (fun x => x < (4^k)*t) := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hLi,hir⟩ := Finset.mem_Ico.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,Finset.mem_Ico.mpr ⟨hLi,hir.trans_le hkr⟩,rfl⟩,
        (ha.monotone hir.le).trans_lt har⟩
    have hh := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ ha.injective, Nat.card_Ico] at hh
    change u*2^k ≤ 2*(∑ j ∈ Finset.range (4^k), (F.filter (fun x => x/t = j)).card)
    rw [sum_card_div_bins F t _ ht, ← hr]
    omega
  have low := dyadic_prefix_energy p (fun j => 2*(b j : ℝ)) u (by positivity)
    (fun i => by positivity) (by
      intro k hk
      rw [← Finset.mul_sum]
      exact_mod_cast hprefix k hk)
  have low' : (p+1)*u^2 ≤ 12*∑ j ∈ Finset.range (4^p), b j ^ 2 := by
    have HR : ((p:ℝ)+1)*(u:ℝ)^2 ≤ 12*∑ j ∈ Finset.range (4^p), (b j : ℝ)^2 := by
      simpa only [mul_pow, ← Finset.mul_sum, show (2:ℝ)^2 = 4 by norm_num, ← mul_assoc,
        show (3:ℝ)*4 = 12 by norm_num] using low
    exact_mod_cast HR
  have upper := residue_support_bin_energy F hf m t hm ht (Finset.range (4^p))
  change (∑ j ∈ Finset.range (4^p), b j ^ 2) ≤ _ at upper
  have main : (p+1)*u^2 ≤ 12*(R.card*(u^2+2*((t-1)/m))) :=
    low'.trans (Nat.mul_le_mul_left _ (upper.trans (Nat.mul_le_mul hR (Nat.add_le_add_right hcard _))))
  have divbd : (t-1)/m*m ≤ d*(2*p)*u^2 := by simpa [t] using Nat.div_mul_le_self (t-1) m
  have scaled : ((p+1)*m)*u^2 ≤ (12*R.card*m + 48*d*R.card*p)*u^2 := calc
    _ = ((p+1)*u^2)*m := by ring
    _ ≤ (12*(R.card*(u^2+2*((t-1)/m))))*m := Nat.mul_le_mul_right _ main
    _ = 12*R.card*m*u^2 + (24*R.card)*(((t-1)/m)*m) := by ring
    _ ≤ 12*R.card*m*u^2 + (24*R.card)*(d*(2*p)*u^2) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ divbd) _
    _ = _ := by ring
  have cancel : (p+1)*m ≤ 12*R.card*m + 48*d*R.card*p :=
    Nat.le_of_mul_le_mul_right scaled (pow_pos hu _)
  have h₁ := Nat.mul_lt_mul_of_pos_right hlarge hm
  have h₂ := Nat.mul_le_mul_right p hsmall.le
  nlinarith only [cancel, h₁, h₂, hm]

/-- If the tail of an increasing Sidon sequence can be confined to an arbitrarily
small fraction of the classes modulo one fixed modulus at a time, its dyadic
ranks escape every critical cap. -/
theorem rank_escape_of_sparse_residues (a : ℕ → ℕ) (ha : StrictMono a)
    (hs : IsSidon (Set.range a))
    (thin : ∀ C : ℕ, ∃ m > 0, ∃ R : Finset ℕ, C * R.card < m ∧
      ∃ L : ℕ, ∀ i ≥ L, a i % m ∈ R) :
    ∀ d N : ℕ, 0 < d → ∃ k ≥ N, d*k*(2^k)^2 < a (2^k) := by
  intro d N _
  obtain ⟨m,hm,R,hsmall,L,hres⟩ := thin (96*d)
  let p := max N (max (2*L) (24*R.card+1))
  have hN : N ≤ p := le_max_left _ _
  have hL : 2*L ≤ p := (le_max_left _ _).trans (le_max_right _ _)
  have hlarge : 24*R.card < p := (Nat.lt_succ_self _).trans_le
    ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨k,hk,_,he⟩ := rank_escape_in_sieved_window a ha hs m d L p R hm hsmall
    (fun i hi _ => hres i hi) hL hlarge
  exact ⟨k,hN.trans hk,he⟩

/-- The exact critical liminf vanishes whenever the occupied residue fractions
of the tails of an infinite Sidon set have infimum zero. -/
theorem critical_liminf_of_sparse_residues (A : Set ℕ) (hA : A.Infinite) (hs : IsSidon A)
    (hthin : ∀ C : ℕ, ∃ m > 0, ∃ R : Finset ℕ, C*R.card < m ∧
      ∃ M : ℕ, ∀ x ∈ A, M ≤ x → x % m ∈ R) :
    Filter.liminf (fun x : ℕ ↦ ENNReal.ofReal
      ((A ∩ Set.Icc 1 x).ncard / (x : ℝ) ^ (1/2 : ℝ) * Real.log x ^ (1/2 : ℝ))) Filter.atTop = 0 := by
  let a := Nat.nth (fun x => x ∈ A)
  have ha : StrictMono a := Nat.nth_strictMono hA
  have hr : Set.range a = A := Nat.range_nth_of_infinite hA
  have esc := rank_escape_of_sparse_residues a ha (hr.symm ▸ hs) (by
    intro C
    obtain ⟨m,hm,R,hc,M,hR⟩ := hthin C
    refine ⟨m,hm,R,hc,M,fun i hi => hR _ ?_ (hi.trans (ha.id_le i))⟩
    rw [← hr]
    exact ⟨i,rfl⟩)
  simpa only [hr] using W69Density.liminf_zero_of_escaping_dyadic_marks a ha esc

end Erdos1191Research
