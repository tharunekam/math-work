import SignedPacking

/-!
# Ordered collision counts modulo a finite modulus

Split the signed triples according to cancellation. The cancelled triples are paid for
by their two positive coordinates, and every remaining unordered pair is recovered
from its signed value. Shifting by `N` keeps the residue calculation in `ℕ`.
-/

namespace Erdos41.ResidueCollisions

open Finset

abbrev Triple := ℕ × (ℕ × ℕ)

def shiftedValue (N : ℕ) (p : Triple) : ℕ := N + p.1 + p.2.1 - p.2.2

/-- A fixed residue class up to `U` contains at most `⌊U/q⌋+1` integers. -/
theorem residue_card_le (U q r : ℕ) :
    ((Finset.range (U+1)).filter (fun n => n % q = r)).card ≤ U / q + 1 := by
  rw [← Finset.card_range (U / q + 1)]
  apply Finset.card_le_card_of_injOn (fun n : ℕ => n / q)
  · intro n hn
    have hU := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (by have := Nat.div_le_div_right (show n ≤ U by omega) (c := q); omega)
  · intro m hm n hn hdiv
    have hm' := (Finset.mem_filter.mp hm).2
    have hn' := (Finset.mem_filter.mp hn).2
    have h₁ := Nat.mod_add_div m q
    have h₂ := Nat.mod_add_div n q
    change m / q = n / q at hdiv
    rw [hdiv, hm'] at h₁
    rw [hn'] at h₂
    omega

/-- For fixed output residue, there are at most two orders per possible signed integer
and two choices of cancellation for each pair of positive coordinates. -/
theorem single_residue_triple_bound {A : Set ℕ} (hA : NtupleCondition A 3)
    (P : Finset ℕ) (N q r : ℕ) (hP : ∀ x ∈ P, x ∈ A ∧ x ≤ N)
    (F : Finset Triple) (hF : ∀ p ∈ F,
      p.1 ∈ P ∧ p.2.1 ∈ P ∧ p.2.2 ∈ P ∧ shiftedValue N p % q = r) :
    F.card ≤ 2 * P.card^2 + 2 * (3*N / q + 1) := by
  let bad := F.filter (fun p => p.2.2 = p.1 ∨ p.2.2 = p.2.1)
  let good := F \ bad
  let t := (Finset.range (3*N+1)).filter (fun z => z % q = r)
  let cancelled (p : Triple) := (decide (p.2.2 = p.1), (p.1, p.2.1))
  let coded (p : Triple) := (decide (p.1 ≤ p.2.1), shiftedValue N p)
  have hbad : bad.card ≤ ((Finset.univ : Finset Bool) ×ˢ (P ×ˢ P)).card := by
    apply Finset.card_le_card_of_injOn cancelled
    · intro p hp
      obtain ⟨hx,hy,_,_⟩ := hF p (Finset.mem_filter.mp hp).1
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨hx,hy⟩⟩
    · rintro ⟨x,y,z⟩ hp ⟨u,v,w⟩ hq he
      have hxy : (x,y) = (u,v) := congrArg Prod.snd he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hxy
      have hflag := congrArg Prod.fst he
      have hz : z = x ∨ z = y := (Finset.mem_filter.mp hp).2
      have hw : w = x ∨ w = y := (Finset.mem_filter.mp hq).2
      by_cases hzx : z = x <;> by_cases hwx : w = x
      · simp [hzx,hwx]
      · simp [cancelled,hzx,hwx] at hflag
      · simp [cancelled,hzx,hwx] at hflag
      · simp [hz.resolve_left hzx, hw.resolve_left hwx]
  have good_mem (p : Triple) (hp : p ∈ good) :
      p ∈ F ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1 := by
    obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp hp
    exact ⟨hf, fun h => hn (Finset.mem_filter.mpr ⟨hf,Or.inl h⟩),
      fun h => hn (Finset.mem_filter.mpr ⟨hf,Or.inr h⟩)⟩
  have hgood : good.card ≤ ((Finset.univ : Finset Bool) ×ˢ t).card := by
    apply Finset.card_le_card_of_injOn coded
    · intro p hp
      obtain ⟨hx,hy,_,hr⟩ := hF p (good_mem p hp).1
      have hxn := (hP _ hx).2
      have hyn := (hP _ hy).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [coded,shiftedValue]; omega), hr⟩⟩
    · rintro ⟨x,y,z⟩ hp ⟨u,v,w⟩ hq he
      obtain ⟨hpf,hzx,hzy⟩ := good_mem _ hp
      obtain ⟨hqf,_,_⟩ := good_mem _ hq
      obtain ⟨hxp,hyp,hzp,_⟩ := hF _ hpf
      obtain ⟨hup,hvp,hwp,_⟩ := hF _ hqf
      obtain ⟨hx,_⟩ := hP x hxp
      obtain ⟨hy,_⟩ := hP y hyp
      obtain ⟨hz,hzn⟩ := hP z hzp
      obtain ⟨hu,_⟩ := hP u hup
      obtain ⟨hv,_⟩ := hP v hvp
      obtain ⟨hw,hwn⟩ := hP w hwp
      have hflag := congrArg Prod.fst he
      have hval := congrArg Prod.snd he
      dsimp [coded,shiftedValue] at hflag hval
      dsimp at hzx hzy
      by_cases hxy : x ≤ y <;> by_cases huv : u ≤ v
      · obtain ⟨rfl,rfl,rfl⟩ := uncancelled_signed_triple_injective hA hx hy hz hu hv hw
          hxy huv hzx hzy (by omega)
        rfl
      · simp [hxy,huv] at hflag
      · simp [hxy,huv] at hflag
      · obtain ⟨rfl,rfl,rfl⟩ := uncancelled_signed_triple_injective hA hy hx hz hv hu hw
          (by omega) (by omega) hzy hzx (by omega)
        rfl
  have hsum : good.card + bad.card = F.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset ..)
  have ht : t.card ≤ 3*N/q+1 := residue_card_le (3*N) q r
  simp only [Finset.card_product, Finset.card_univ, Fintype.card_bool] at hbad hgood
  rw [pow_two]
  omega

/-- The unnormalized fourth collision moment. For each choice of `d`, count the
ordered triples with `a+b-c ≡ d (mod q)` using the common nonnegative translate by `N`. -/
theorem fourth_collision_count {A : Set ℕ} (hA : NtupleCondition A 3)
    (P : Finset ℕ) (N q : ℕ) (hP : ∀ x ∈ P, x ∈ A ∧ x ≤ N) :
    (∑ d ∈ P, ((P ×ˢ (P ×ˢ P)).filter
      (fun p : Triple => shiftedValue N p % q = (N+d) % q)).card) ≤
    P.card * (2 * P.card^2 + 2 * (3*N / q + 1)) := by
  calc
    _ ≤ ∑ _d ∈ P, (2 * P.card^2 + 2 * (3*N / q + 1)) := by
      apply Finset.sum_le_sum
      intro d _
      apply single_residue_triple_bound hA P N q ((N+d)%q) hP
      intro p hp
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hyz⟩ := Finset.mem_product.mp hm
      exact ⟨hx,(Finset.mem_product.mp hyz).1,(Finset.mem_product.mp hyz).2,hr⟩
    _ = _ := by simp [Nat.nsmul_eq_mul]

end Erdos41.ResidueCollisions
