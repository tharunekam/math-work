import Mathlib.Tactic

/-! Spacing and counting lemmas for the red points of the Green 17 extension problem. -/

namespace Green17Dyadic

abbrev RedFree (r : Fin 278 → Bool) :=
  ∀ a d : Fin 278, 0 < d.val → a.val + 2 * d.val < 278 →
    ¬ ∀ t : Fin 3, r (Fin.ofNat 278 (a.val + t.val * d.val)) = true

abbrev BlueFree (r : Fin 278 → Bool) :=
  ∀ a d : Fin 278, 0 < d.val → a.val + 16 * d.val < 278 →
    ¬ ∀ t : Fin 17, r (Fin.ofNat 278 (a.val + t.val * d.val)) = false

abbrev redPoints (r : Fin 278 → Bool) :=
  (Finset.univ : Finset (Fin 278)).filter (fun i => r i = true)

private theorem hit (r : Fin 278 → Bool) (hb : BlueFree r) (s : ℕ)
    (hs : s + 16 < 278) :
    ∃ j : Fin 17, r (Fin.ofNat 278 (s + j.val)) = true := by
  by_contra! hn
  apply hb ⟨s, by omega⟩ 1 (by decide) (by simpa using hs)
  intro j
  simpa using hn j

private theorem red_unequal {r : Fin 278 → Bool} (hr : RedFree r)
    {x y z : ℕ} (hxy : x < y) (hz : z < 278)
    (hx : r (Fin.ofNat 278 x) = true) (hy : r (Fin.ofNat 278 y) = true)
    (hzz : r (Fin.ofNat 278 z) = true) : x + z ≠ 2 * y := by
  intro eqn
  have bounds : x + 2 * (y - x) = z := by omega
  apply hr ⟨x, by omega⟩ ⟨y - x, by omega⟩ (by dsimp; omega) (by dsimp; omega)
  intro t
  fin_cases t
  · simpa using hx
  · change r (Fin.ofNat 278 (x + 1 * (y - x))) = true
    rwa [show x + 1 * (y - x) = y by omega]
  · change r (Fin.ofNat 278 (x + 2 * (y - x))) = true
    rwa [bounds]

/-- Two equal successive spans would put three red points in arithmetic progression. -/
theorem double_span {p : ℕ → ℕ} {m h b : ℕ}
    (unequal : ∀ i, i + 2 * h ≤ m → p i + p (i + 2 * h) ≠ 2 * p (i + h))
    (short : ∀ i, i + h ≤ m → p (i + h) ≤ p i + b) :
    ∀ i, i + 2 * h ≤ m → p (i + 2 * h) ≤ p i + (2 * b - 1) := by
  intro i hi
  have h₁ := short i (by omega)
  have h₂ := short (i + h) (by omega)
  rw [show i + h + h = i + 2 * h by omega] at h₂
  have h₃ := unequal i hi
  omega

private theorem sequence (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ p 16 ≤ 273 ∧
      ∀ i ≤ 16, r (Fin.ofNat 278 (p i)) = true := by
  classical
  let pick (s : ℕ) : ℕ :=
    if hs : s + 16 < 278 then s + (hit r hb s hs).choose.val else s
  have pick_lo (s) : s ≤ pick s := by simp only [pick]; split <;> omega
  have pick_hi (s) : pick s ≤ s + 16 := by
    simp only [pick]; split
    · rename_i hs; have := (hit r hb s hs).choose.isLt; omega
    · omega
  have pick_red (s) (hs : s + 16 < 278) : r (Fin.ofNat 278 (pick s)) = true := by
    simpa only [pick, dif_pos hs] using (hit r hb s hs).choose_spec
  let p : ℕ → ℕ := Nat.rec (pick 0) (fun _ x => pick (x + 1))
  have step (i) : p (i+1) = pick (p i + 1) := rfl
  have inc : StrictMono p := strictMono_nat_of_lt_succ (fun i => by
    rw [step]; have := pick_lo (p i + 1); omega)
  have span1 (i) : p (i+1) ≤ p i + 17 := by
    rw [step]; have := pick_hi (p i + 1); omega
  have first : p 0 ≤ 16 := pick_hi 0
  have rough (i) : p i ≤ 16 + 17*i := by
    induction i with
    | zero => simpa using first
    | succ i ih => have := span1 i; omega
  have red15 (i) (hi : i ≤ 15) : r (Fin.ofNat 278 (p i)) = true := by
    cases i with
    | zero => exact pick_red 0 (by decide)
    | succ i => rw [step]; apply pick_red; have := rough i; omega
  have neq (m : ℕ) (red : ∀ i ≤ m, r (Fin.ofNat 278 (p i)) = true)
      (limit : p m < 278) (h : ℕ) (pos : 0 < h) (i : ℕ) (hi : i + 2*h ≤ m) :
      p i + p (i+2*h) ≠ 2*p (i+h) := by
    exact red_unequal hr (inc (by omega : i < i+h))
      (lt_of_le_of_lt (inc.monotone hi) limit)
      (red i (by omega)) (red (i+h) (by omega)) (red (i+2*h) hi)
  have lim15 : p 15 < 278 := by have := rough 15; omega
  have bound (m : ℕ) (red : ∀ i ≤ m, r (Fin.ofNat 278 (p i)) = true)
      (limit : p m < 278) (j : ℕ) :
      ∀ i, i + 2^j ≤ m → p (i + 2^j) ≤ p i + (16 * 2^j + 1) := by
    induction j with
    | zero =>
      intro i _
      first | exact span1 i | (rw [pow_zero, Nat.mul_one]; exact span1 i) | (have hs := span1 i; change p (i+1) ≤ p i + 17; omega)
    | succ j ih =>
      have pos : 0 < 2^j := by positivity
      have h := double_span (neq m red limit (2^j) pos) ih
      rw [pow_succ]
      intro i hi
      have target := h i (by omega)
      rw [Nat.mul_comm 2 (2^j)] at target
      omega
  have b := bound 15 red15 lim15
  have b8 := b 3 0 (by decide)
  have b4 := b 2 8 (by decide)
  have b2 := b 1 12 (by decide)
  have b1 := b 0 14 (by decide)
  norm_num at b8 b4 b2 b1
  have last15 : p 15 ≤ 260 := by omega
  have red16 (i) (hi : i ≤ 16) : r (Fin.ofNat 278 (p i)) = true := by
    by_cases h : i ≤ 15
    · exact red15 i h
    · have eqn : i = 15+1 := by omega
      rw [eqn,step]; apply pick_red; omega
  have lim16 : p 16 < 278 := by have h := span1 15; norm_num at h; omega
  have b16 := bound 16 red16 lim16 4 0 (by decide)
  norm_num at b16
  exact ⟨p, inc, by omega, red16⟩

/-- Seventeen distinct red positions already occur by the zero-based index 273. -/
theorem seventeen_before_274 (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    17 ≤ ((redPoints r).filter (fun i => i.val ≤ 273)).card := by
  obtain ⟨p,inc,last,red⟩ := sequence r hr hb
  let f (i : Fin 17) : Fin 278 := ⟨p i.val, by
    have := inc.monotone (show i.val ≤ 16 by omega); omega⟩
  have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 17)))
    (t := (redPoints r).filter (fun i => i.val ≤ 273)) f (by
      intro i hi
      have h16 : i.val ≤ 16 := by omega
      have hp : p i.val ≤ 273 := le_trans (inc.monotone h16) last
      have hr' := red i.val h16
      have val : Fin.ofNat 278 (p i.val) = f i := by ext; simp [f, Fin.ofNat, Nat.mod_eq_of_lt (show p i.val < 278 by omega)]
      rw [val] at hr'
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr'⟩,hp⟩) (by
      intro i hi j hj eqn
      exact Fin.ext (inc.injective (congrArg Fin.val eqn)))
  simpa using h

theorem at_least_seventeen (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r) :
    17 ≤ (redPoints r).card :=
  le_trans (seventeen_before_274 r hr hb) (Finset.card_le_card (Finset.filter_subset _ _))

/-- In particular either of the last two outer first-red cases (274,275) requires 18 reds. -/
theorem eighteen_of_late_red (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (k : Fin 278) (hpos : 273 < k.val) (hk : r k = true) : 18 ≤ (redPoints r).card := by
  let s := (redPoints r).filter (fun i => i.val ≤ 273)
  have lower : 17 ≤ s.card := seventeen_before_274 r hr hb
  have outside : k ∉ s := by intro hm; have := (Finset.mem_filter.mp hm).2; omega
  have sub : insert k s ⊆ redPoints r := by
    apply Finset.insert_subset
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    · exact Finset.filter_subset _ _
  have h := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem outside] at h
  omega

#print axioms seventeen_before_274
#print axioms eighteen_of_late_red
end Green17Dyadic
