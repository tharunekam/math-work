import W34RecordPerturbation

/-! Two complementary roundings of any large subset of a late-record maximizer
each identify two triple sums. Their collision pairs cannot coincide. -/

namespace W34BalancedRounding

open W34B3 W34FiniteRecords W34RecordPerturbation

theorem compressed_collision {K N L : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hL : L ≤ N) (hlen : 125*(L+K) < 64*(N+K)) {A B : Finset ℕ}
    (hm : 0 < A.card) (ha : A.card = Erdos241.f N 3) (hlarge : 4*A.card ≤ 5*B.card)
    (f : ℕ → ℕ) (hs : B.image f ⊆ Finset.Icc 1 L) :
    ∃ u v, TripleIn B u ∧ TripleIn B v ∧ u ≠ v ∧ (u.map f).sum = (v.map f).sum := by
  classical
  by_contra hnone
  have keep {u v : Multiset ℕ} (hu : TripleIn B u) (hv : TripleIn B v)
      (he : (u.map f).sum = (v.map f).sum) : u = v := by
    by_contra hne
    exact hnone ⟨u,v,hu,hv,hne,he⟩
  obtain ⟨hcard, hb⟩ := model_of_preserving f keep
  have hc := comparison hK hr hL hs hb
  rw [hcard, ← ha] at hc
  have hlen' : 125*((L : ℝ)+K) < 64*((N : ℝ)+K) := by exact_mod_cast hlen
  have hm' : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hm
  have hcoeff := mul_lt_mul_of_pos_left hlen' (pow_pos hm' 3)
  have hlarge' : 4*(A.card : ℝ) ≤ 5*(B.card : ℝ) := by exact_mod_cast hlarge
  have hcube := pow_le_pow_left₀ (show 0 ≤ 4*(A.card : ℝ) by positivity) hlarge' 3
  have hsize := mul_le_mul_of_nonneg_right hcube (show 0 ≤ (N : ℝ)+K by positivity)
  nlinarith only [hc, hcoeff, hsize]

def lowerHalf (c : ℕ → ℕ) (x : ℕ) : ℕ := (x+1)/2 + c x

def upperHalf (c : ℕ → ℕ) (x : ℕ) : ℕ := (x+1)/2 + ((x+1)%2 - c x)

theorem sum_complements (u : Multiset ℕ) (c : ℕ → ℕ)
    (hc : ∀ x ∈ u, c x ≤ (x+1)%2) :
    (u.map (lowerHalf c)).sum + (u.map (upperHalf c)).sum = u.sum + u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons x u ih =>
    obtain ⟨hx, hu⟩ := Multiset.forall_mem_cons.mp hc
    have hi := ih hu
    have hxsum : lowerHalf c x + upperHalf c x = x+1 := by
      unfold lowerHalf upperHalf
      omega
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- Either rounding admits a collision and separates an oppositely chosen
collision of the other rounding. This holds for every independent choice of
how to round each nonintegral half. -/
theorem two_halvings_force_opposite_collisions {K N : ℕ} (hK : 0 < K) (hr : IsRecord K N)
    (hlate : 200*K ≤ N) {A B : Finset ℕ} (hm : 0 < A.card)
    (ha : A.card = Erdos241.f N 3) (hs : B ⊆ Finset.Icc 1 N)
    (hb : IsBh B 3) (hlarge : 4*A.card ≤ 5*B.card) (c : ℕ → ℕ)
    (hc : ∀ x ∈ B, c x ≤ (x+1)%2) :
    (∃ u v, TripleIn B u ∧ TripleIn B v ∧ (u.map (lowerHalf c)).sum = (v.map (lowerHalf c)).sum ∧
      (u.map (upperHalf c)).sum ≠ (v.map (upperHalf c)).sum) ∧
    (∃ u v, TripleIn B u ∧ TripleIn B v ∧ (u.map (upperHalf c)).sum = (v.map (upperHalf c)).sum ∧
      (u.map (lowerHalf c)).sum ≠ (v.map (lowerHalf c)).sum) := by
  let L := N/2 + 1
  have hL : L ≤ N := by dsimp [L]; omega
  have hl : 125*(L+K) < 64*(N+K) := by dsimp [L]; omega
  have bounds (x : ℕ) (hx : x ∈ B) :
      lowerHalf c x ∈ Finset.Icc 1 L ∧ upperHalf c x ∈ Finset.Icc 1 L := by
    obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp (hs hx)
    have hg := hc x hx
    simp only [Finset.mem_Icc, lowerHalf, upperHalf, L]
    omega
  have hfl : B.image (lowerHalf c) ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (bounds x hx).1
  have hfu : B.image (upperHalf c) ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    exact (bounds x hx).2
  have both {u v : Multiset ℕ} (hu : TripleIn B u) (hv : TripleIn B v)
      (hel : (u.map (lowerHalf c)).sum = (v.map (lowerHalf c)).sum)
      (heu : (u.map (upperHalf c)).sum = (v.map (upperHalf c)).sum) : u = v := by
    have hsu := sum_complements u c (fun x hx => hc x (hu.2 x hx))
    have hsv := sum_complements v c (fun x hx => hc x (hv.2 x hx))
    have hcu := hu.1
    have hcv := hv.1
    apply hb u v hu.1 hv.1 hu.2 hv.2
    omega
  obtain ⟨u,v,hu,hv,hne,he⟩ := compressed_collision hK hr hL hl hm ha hlarge (lowerHalf c) hfl
  obtain ⟨s,t,hss,htt,hst,he'⟩ := compressed_collision hK hr hL hl hm ha hlarge (upperHalf c) hfu
  exact ⟨⟨u,v,hu,hv,he,fun h => hne (both hu hv he h)⟩,
    ⟨s,t,hss,htt,he',fun h => hst (both hss htt h he')⟩⟩

end W34BalancedRounding
