/- Append after UniformPartners, RichCubeChoice and FiniteApplication. -/
namespace OMA.CoinCube489584

open OMA.S_mo_489584

/-- Too many rich negative multiples of `p` contradict the projected path
budget. The only size input left for low starting values is `initial.card`. -/
theorem pure_rich_offsets_shadow_bound {S : Set ℕ} (hu : UniqueSSR S)
    (hp : ∀ s ∈ S, 0 < s) (R : ℕ → Multiset ℕ)
    (hR : ∀ n, IsRep S n (R n) ∧ ∀ M, IsRep S n M → (R n).card ≤ M.card)
    (p H q k B l X Y : ℕ) (hq : q < H) (hk : 1 ≤ k) (hkB : k ≤ B)
    (hBn : B ≤ (k*X+1)*(X+1)) (hl : 0 < l) (hY : 0 < Y) (hXroot : X ≤ Y^l)
    (hprof : ∀ u t : ℕ, 0 < t → ¬∀ j : ℕ, (R (p*(u+j*t))).card < H)
    (A offsets initial : Finset ℕ) (hA : ∀ s ∈ A, s ∈ S ∧ p ∣ s ∧ s ≤ X)
    (hoff : ∀ b ∈ offsets, 0 < b ∧ p ∣ b)
    (hrich : ∀ b ∈ offsets, k ≤ (exactNegativePartners A R q b).card)
    (hstart : ∀ b ∈ offsets, ∀ s ∈ exactNegativePartners A R q b, s-b ∈ initial)
    (hN : B^k ≤ offsets.card) :
    (B+1-(k-1))^(k-1) ≤ (k-1).factorial * (initial.card*(linkBudget l H Y)^(k-1)) := by
  classical
  let partners := exactNegativePartners A R q
  have partner (b s : ℕ) (hs : s ∈ partners b) : s ∈ A ∧ b < s ∧ (R (s-b)).card = q :=
    Finset.mem_filter.mp hs
  obtain ⟨C,hcard,hspec⟩ := exists_uniform_cubes_of_rich_offsets offsets partners k hk hrich
    (fun b _ s hs => (partner b s hs).2.1)
  let debit (c : ℕ × Finset ℕ) := (∑ a ∈ c.2, a)-c.1
  have info (c : ℕ × Finset ℕ) (hc : c ∈ C) : debit c ∈ offsets ∧ c.2 ⊆ partners (debit c) ∧
      c.2.card = k ∧ c.1 = (∑ a ∈ c.2, a)-debit c := hspec c hc
  have label (c : ℕ × Finset ℕ) (hc : c ∈ C) (s : ℕ) (hs : s ∈ c.2) :=
    partner (debit c) s ((info c hc).2.1 hs)
  apply actual_negative_cube_count hu R hR initial (rankSuccessors A R p H) (linkBudget l H Y)
    q k B (k*X) X C debit hk hkB hBn
  · intro c hc
    have hsum : (∑ s ∈ c.2, s) ≤ k*X := by
      calc
        _ ≤ ∑ _s ∈ c.2, X := Finset.sum_le_sum (fun s hs => (hA s (label c hc s hs).1).2.2)
        _ = _ := by simp [(info c hc).2.2.1]
    have he := (info c hc).2.2.2
    omega
  · intro c hc s hs
    exact (hA s (label c hc s hs).1).2.2
  · exact fun c hc => (info c hc).2.2.1
  · rwa [hcard]
  · exact card_rankSuccessors_le hu hp R hR p H l X Y hl hY hXroot hprof A hA
  · intro c hc
    exact ⟨(hoff (debit c) (info c hc).1).1,(info c hc).2.2.2⟩
  · intro c hc s hs
    have h := label c hc s hs
    exact ⟨(hA s h.1).1,h.2.1,h.2.2,hstart (debit c) (info c hc).1 s ((info c hc).2.1 hs)⟩
  · intro c hc J hJ hn hcap s hs hle
    have hdiv : p ∣ ∑ a ∈ J, a := Finset.dvd_sum (fun a ha => (hA a (label c hc a (hJ ha)).1).2.1)
    obtain ⟨u,hu'⟩ := hdiv
    obtain ⟨v,hv⟩ := (hoff (debit c) (info c hc).1).2
    have hy : p ∣ (∑ a ∈ J, a) - debit c := ⟨u-v,by rw [hu',hv,Nat.mul_sub]⟩
    exact mem_rankSuccessors hy (hcap.trans_lt hq) (label c hc s hs).1 hle

/-- Count the labels over all offsets by separating the small fibers. -/
theorem partner_mass_le (O : Finset ℕ) (m : ℕ → ℕ) (k L : ℕ) (hc : ∀ a ∈ O, m a ≤ L) :
    (∑ a ∈ O, m a) ≤ (k-1)*O.card + (O.filter (fun a => k ≤ m a)).card*L := by
  classical
  have point (a : ℕ) (ha : a ∈ O) : m a ≤ (k-1)+(if k ≤ m a then L else 0) := by
    by_cases hs : k ≤ m a
    · rw [if_pos hs]
      have := hc a ha
      omega
    · rw [if_neg hs]
      omega
  have hsum := Finset.sum_le_sum point
  have hrich : (∑ a ∈ O, if k ≤ m a then L else 0) = (O.filter (fun a => k ≤ m a)).card*L := by
    rw [← Finset.sum_filter]
    simp
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hrich, Nat.mul_comm O.card]
    using hsum

/-- A quantitative surplus in the signed strip gives the number of rich
negative offsets in the format used by the final integer-scale argument. -/
theorem rich_offsets_budget (O : Finset ℕ) (m : ℕ → ℕ) (k L C X : ℕ)
    (hc : ∀ a ∈ O, m a ≤ L) (hlower : X ≤ C*(∑ a ∈ O, m a))
    (hsurplus : 2*((k-1)*O.card) ≤ ∑ a ∈ O, m a) :
    X ≤ (2*C) * ((O.filter (fun a => k ≤ m a)).card*L) := by
  have hm := partner_mass_le O m k L hc
  have hh : (∑ a ∈ O, m a) ≤ 2*((O.filter (fun a => k ≤ m a)).card*L) := by omega
  calc
    _ ≤ C*(∑ a ∈ O, m a) := hlower
    _ ≤ C*(2*((O.filter (fun a => k ≤ m a)).card*L)) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

end OMA.CoinCube489584

#check OMA.CoinCube489584.pure_rich_offsets_shadow_bound
#print axioms OMA.CoinCube489584.pure_rich_offsets_shadow_bound
#check OMA.CoinCube489584.partner_mass_le
#print axioms OMA.CoinCube489584.partner_mass_le
#check OMA.CoinCube489584.rich_offsets_budget
#print axioms OMA.CoinCube489584.rich_offsets_budget
