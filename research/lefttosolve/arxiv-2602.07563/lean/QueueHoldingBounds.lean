import QueueHoldingProducts

noncomputable section
namespace WastlundQueueHoldingProducts

def admissible (p : Atom) : Prop :=
  0 ≤ p.weight ∧ ∀ a ∈ p.scales, 0 ≤ a ∧ a ≤ 1

private theorem carried {p : Atom} {b : ℝ} {ys : List ℝ}
    (hb : 0 ≤ b) (hy : ∀ a ∈ ys, 0 ≤ a ∧ a ≤ 1) (hp : admissible p) :
    admissible ⟨b*p.weight, ys ++ p.scales⟩ := by
  refine ⟨mul_nonneg hb hp.1, ?_⟩
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hy a h
  · exact hp.2 a h

/-- An occupation consumes exactly one holding when reached from a new source.
Death steps advance the source index and spend one unit of its length budget. -/
theorem down_control (nu : ℕ) (c : ℝ) (incoming : ℕ → List Atom) (L len r : ℕ)
    (hm : ∀ j, r ≤ j → j < r+len → 0 ≤ mark nu j c ∧ mark nu j c ≤ 1)
    (hi : ∀ j, r ≤ j → j < r+len → ∀ p ∈ incoming j,
      admissible p ∧ p.scales.length+j ≤ L) :
    ∀ p ∈ down nu c incoming len r, admissible p ∧ p.scales.length+r ≤ L+1 := by
  induction len generalizing r with
  | zero => simp [down]
  | succ len ih =>
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hmark : ∀ a ∈ [mark nu r c], 0 ≤ a ∧ a ≤ 1 := by
      intro a ha
      have he : a = mark nu r c := by simpa using ha
      subst a
      exact hm r le_rfl (by omega)
    have hb : 0 ≤ (base nu r)⁻¹ := inv_nonneg.mpr (base_pos nu r).le
    rcases List.mem_append.mp hq with hs | hd
    · obtain ⟨hgood,hsize⟩ := hi r le_rfl (by omega) q hs
      refine ⟨carried hb hmark hgood, ?_⟩
      change (q.scales.length+1)+r ≤ L+1
      omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
      have hm' : ∀ j, r+1 ≤ j → j < r+1+len → 0 ≤ mark nu j c ∧ mark nu j c ≤ 1 :=
        fun j h₁ h₂ => hm j (by omega) (by omega)
      have hi' : ∀ j, r+1 ≤ j → j < r+1+len → ∀ p ∈ incoming j,
          admissible p ∧ p.scales.length+j ≤ L :=
        fun j h₁ h₂ => hi j (by omega) (by omega)
      obtain ⟨hgood,hsize⟩ := ih (r+1) hm' hi' v hv
      have hc : 0 ≤ (r : ℝ)+1+1 := by positivity
      refine ⟨carried hb hmark (carried hc (by simp) hgood), ?_⟩
      change (v.scales.length+1)+r ≤ L+1
      omega

/-- Every endpoint atom retains a valid mark list and satisfies both length budgets. -/
theorem row_control (n nu : ℕ) (c : ℝ) (incoming : ℕ → List Atom) (L : ℕ)
    (hm : ∀ j < n, 0 ≤ mark nu j c ∧ mark nu j c ≤ 1)
    (hi : ∀ j < n, ∀ p ∈ incoming j, admissible p ∧ p.scales.length+j ≤ L)
    (r : ℕ) : ∀ p ∈ row n nu c incoming r,
      admissible p ∧ p.scales.length+r ≤ L+2 ∧ p.scales.length ≤ L+1 := by
  cases r with
  | zero =>
    intro p hp
    obtain ⟨hgood,hsize⟩ := down_control nu c incoming L n 0
      (fun j _ hj => hm j (by omega)) (fun j _ hj => hi j (by omega)) p hp
    exact ⟨hgood, by omega, by omega⟩
  | succ r =>
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hgood,hsize⟩ := down_control nu c incoming L (n-r) r
      (fun j hj hj' => hm j (by omega)) (fun j hj hj' => hi j (by omega)) q hq
    refine ⟨carried (Nat.cast_nonneg nu) (by simp) hgood, ?_, ?_⟩
    · change q.scales.length+(r+1) ≤ L+2
      omega
    · change q.scales.length ≤ L+1
      omega

def rowScale (m n k i : ℕ) : ℝ := ((m : ℝ)*n/k)/((n-k+i : ℕ) : ℝ)

/-- Actual marks for the catalog normalization, without extra slack at a square corner. -/
theorem actual_mark {m n k i r : ℕ} (hm : k ≤ m) (hn : k ≤ n)
    (hi : i ≤ k) (hr : r < i) :
    0 ≤ mark (m-i) r (rowScale m n k i) ∧ mark (m-i) r (rowScale m n k i) ≤ 1 := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : (0 : ℝ) < ((n-k+i : ℕ) : ℝ) := by exact_mod_cast (show 0 < n-k+i by omega)
  have hb := base_pos (m-i) r
  have hd : (0 : ℝ) < base (m-i) r * ((n-k+i : ℕ) : ℝ) * k :=
    mul_pos (mul_pos hb hh) hk
  have ha : ((r : ℝ)+1)*(m : ℝ) ≤ (i : ℝ)*base (m-i) r := by
    have h₁ : (0 : ℝ) ≤ (m : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr (hi.trans hm))
    have h₂ : (r : ℝ)+1 ≤ i := by exact_mod_cast (show r+1 ≤ i by omega)
    unfold base
    rw [Nat.cast_sub (hi.trans hm)]
    nlinarith only [mul_nonneg h₁ (sub_nonneg.mpr h₂)]
  have hf : (i : ℝ)*(n : ℝ) ≤ (k : ℝ)*((n-k+i : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hn]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi : (i : ℝ) ≤ k))
      (sub_nonneg.mpr (Nat.cast_le.mpr hn : (k : ℝ) ≤ n))]
  refine ⟨by unfold mark rowScale; positivity, ?_⟩
  calc
    _ = (((r : ℝ)+1)*m*n)/(base (m-i) r * ((n-k+i : ℕ) : ℝ) * k) := by
      unfold mark rowScale
      field_simp [hb.ne', hh.ne', hk.ne'] <;> ring
    _ ≤ 1 := (div_le_one hd).mpr (by
      calc
        _ ≤ ((i : ℝ)*base (m-i) r)*n := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg n)
        _ = base (m-i) r*((i : ℝ)*n) := by ring
        _ ≤ base (m-i) r*((k : ℝ)*((n-k+i : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hf hb.le
        _ = _ := by ring)

end WastlundQueueHoldingProducts
