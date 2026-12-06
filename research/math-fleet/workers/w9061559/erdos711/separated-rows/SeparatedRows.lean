import Init

/-! Sharp uniform windows for divisor families separated by suffix divisors.
The public Erdős 711 statement uses `m < x ∧ x < m + L`, so the width in
this file, which counts slots, corresponds to `L = width + 1`. -/
namespace SeparatedRows

def InWindow (m width x : Nat) : Prop := m < x ∧ x ≤ m + width

inductive Representatives (m width : Nat) : List Nat → List Nat → Prop
  | nil : Representatives m width [] []
  | cons {d x rows xs} : InWindow m width x → d ∣ x → x ∉ xs →
      Representatives m width rows xs → Representatives m width (d :: rows) (x :: xs)

theorem Representatives.has_row {m width rows xs y}
    (h : Representatives m width rows xs) (hy : y ∈ xs) : ∃ d ∈ rows, d ∣ y := by
  induction h with
  | nil => simp at hy
  | @cons d x rows xs _ hd _ _ ih =>
    rcases List.mem_cons.mp hy with h | h
    · exact ⟨d, List.mem_cons_self, h.symm ▸ hd⟩
    · obtain ⟨e, he, hdiv⟩ := ih h
      exact ⟨e, List.mem_cons_of_mem d he, hdiv⟩

/-- Each direction has a nondivisor common to the remaining directions. -/
def Separated : List Nat → Prop
  | [] => True
  | d :: ds => (∃ p : Nat, ¬ p ∣ d ∧ ∀ e ∈ ds, p ∣ e) ∧ Separated ds

theorem first_hit (m d : Nat) (hd : 0 < d) :
    ∃ a, m < a ∧ a ≤ m + d ∧ d ∣ a := by
  let a := d * (m / d) + d
  have hdiv := Nat.div_add_mod m d
  have hmod := Nat.mod_lt m hd
  exact ⟨a, by dsimp [a]; omega, by dsimp [a]; omega,
    Nat.dvd_add (Nat.dvd_mul_right d (m / d)) (Nat.dvd_refl d)⟩

/-- Consecutive multiples give two choices. At least one cannot represent
any later direction because it is indivisible by their common divisor. -/
theorem two_hits {m width d p : Nat} (hd : 0 < d) (hw : 2 * d ≤ width)
    (hp : ¬ p ∣ d) : ∃ a b, InWindow m width a ∧ InWindow m width b ∧
    d ∣ a ∧ d ∣ b ∧ a ≠ b ∧ ¬ p ∣ a := by
  obtain ⟨a, hm, hupper, hdiv⟩ := first_hit m d hd
  have ha : InWindow m width a := ⟨hm, by omega⟩
  have hb : InWindow m width (a + d) := ⟨by omega, by omega⟩
  have hnext := Nat.dvd_add hdiv (Nat.dvd_refl d)
  by_cases hpa : p ∣ a
  · have hpb : ¬ p ∣ a + d := by
      intro h
      exact hp (by simpa using Nat.dvd_sub h hpa)
    exact ⟨a + d, a, hb, ha, hnext, hdiv, by omega, hpb⟩
  · exact ⟨a, a + d, ha, hb, hdiv, hnext, by omega, hpa⟩

/-- Two hits per row in a separated family suffice even with one prescribed
unavailable integer. This supplies the largest direction with its own hit. -/
theorem avoid_one (m width : Nat) (rows : List Nat) (sep : Separated rows)
    (hsize : ∀ d ∈ rows, 0 < d ∧ 2 * d ≤ width) (forbidden : Nat) :
    ∃ xs, Representatives m width rows xs ∧ forbidden ∉ xs := by
  induction rows generalizing forbidden with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons d ds ih =>
    obtain ⟨⟨p, hpd, hpds⟩, hsep⟩ := sep
    obtain ⟨hpos, hwidth⟩ := hsize d List.mem_cons_self
    obtain ⟨a, b, ha, hb, hda, hdb, hab, hpa⟩ :=
      two_hits (m := m) (p := p) hpos hwidth hpd
    have ht : ∀ e ∈ ds, 0 < e ∧ 2 * e ≤ width :=
      fun e he => hsize e (List.mem_cons_of_mem _ he)
    have safe {xs} (h : Representatives m width ds xs) : a ∉ xs := by
      intro hmem
      obtain ⟨e, he, hea⟩ := h.has_row hmem
      exact hpa (Nat.dvd_trans (hpds e he) hea)
    by_cases hf : forbidden = a
    · obtain ⟨xs, hx, hfree⟩ := ih hsep ht b
      refine ⟨b :: xs, .cons hb hdb hfree hx, ?_⟩
      simpa [hf, hab] using safe hx
    · obtain ⟨xs, hx, hfree⟩ := ih hsep ht forbidden
      exact ⟨a :: xs, .cons ha hda (safe hx) hx, by simp [hf, hfree]⟩

/-- The singled-out row needs one hit, while all separated rows need two. -/
theorem uniform_upper {width largest : Nat} (rows : List Nat)
    (hlarge : 0 < largest ∧ largest ≤ width) (sep : Separated rows)
    (hsize : ∀ d ∈ rows, 0 < d ∧ 2 * d ≤ width) (m : Nat) :
    ∃ xs, Representatives m width (largest :: rows) xs := by
  obtain ⟨x, hl, hu, hd⟩ := first_hit m largest hlarge.1
  obtain ⟨xs, hxs, free⟩ := avoid_one m width rows sep hsize x
  exact ⟨x :: xs, .cons ⟨hl, by omega⟩ hd free hxs⟩


theorem Representatives.value_for_row {m width rows xs d}
    (h : Representatives m width rows xs) (hd : d ∈ rows) :
    ∃ x ∈ xs, InWindow m width x ∧ d ∣ x := by
  induction h with
  | nil => simp at hd
  | @cons e x ds ys hx he _ _ ih =>
    rcases List.mem_cons.mp hd with h | h
    · exact ⟨x, List.mem_cons_self, hx, h.symm ▸ he⟩
    · obtain ⟨y, hy, hwin, hdiv⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem x hy, hwin, hdiv⟩

private theorem center_unique {x c d gap : Nat} (_hd : 0 < d) (hg : gap ≤ d)
    (hcd : d ∣ c) (hxd : d ∣ x) (hlo : c < x + gap) (hhi : x < c + gap) : x = c := by
  by_cases h : x < c
  · have hmin := Nat.le_of_dvd (show 0 < c - x by omega) (Nat.dvd_sub hcd hxd)
    omega
  · by_cases h' : c < x
    · have hmin := Nat.le_of_dvd (show 0 < x - c by omega) (Nat.dvd_sub hxd hcd)
      omega
    · omega

/-- The two largest directions force twice the smaller of them in the worst
translate: a short interval about a common multiple contains just one hit
for either direction. Every direction also forces at least one full period. -/
theorem uniform_lower {width largest second : Nat} (rows : List Nat)
    (hsecond : 0 < second) (hle : second ≤ largest) (hrow : second ∈ rows)
    (hall : ∀ m, ∃ xs, Representatives m width (largest :: rows) xs) :
    max largest (2 * second) ≤ width := by
  have hL : largest ≤ width := by
    obtain ⟨_, h⟩ := hall 0
    cases h with
    | cons hx hd _ _ =>
      have : 0 < _ := hx.1
      have upper := hx.2
      have := Nat.le_of_dvd this hd
      omega
  have hS : 2 * second ≤ width := by
    apply Nat.le_of_not_lt
    intro short
    let c := largest * second
    have hc : second ≤ c := by
      change second ≤ largest * second
      have := Nat.mul_le_mul_right second (show 1 ≤ largest by omega)
      simpa using this
    have hD : largest ∣ c := Nat.dvd_mul_right _ _
    have hd : second ∣ c := by dsimp [c]; exact Nat.dvd_mul_left _ _
    obtain ⟨_, h⟩ := hall (c - second)
    cases h with
    | @cons _ x _ xs hwin hx hfree hrest =>
      obtain ⟨y, hy, hwin', hydiv⟩ := hrest.value_for_row hrow
      obtain ⟨h1, h2⟩ := hwin
      obtain ⟨h3, h4⟩ := hwin'
      have hxc : x = c := center_unique (gap := second) (by omega) hle hD hx (by omega) (by omega)
      have hyc : y = c := center_unique (gap := second) hsecond (Nat.le_refl _) hd hydiv (by omega) (by omega)
      exact hfree (by rw [hxc, ← hyc]; exact hy)
  exact Nat.max_le.mpr ⟨hL, hS⟩

theorem sharp_uniform_width {width largest second : Nat} (rows : List Nat)
    (hsecond : 0 < second) (hle : second ≤ largest) (hrow : second ∈ rows)
    (sep : Separated rows) (hsize : ∀ d ∈ rows, 0 < d ∧ d ≤ second) :
    (∀ m, ∃ xs, Representatives m width (largest :: rows) xs) ↔
      max largest (2 * second) ≤ width := by
  constructor
  · exact uniform_lower rows hsecond hle hrow
  · intro h m
    have hh := Nat.max_le.mp h
    apply uniform_upper rows ⟨by omega, hh.1⟩ sep _ m
    intro d hd
    have := hsize d hd
    omega


/-- Scaling preserves the separating divisibility tests. -/
theorem Separated.scale {rows : List Nat} (hs : Separated rows) {c : Nat} (hc : 0 < c) :
    Separated (rows.map (c * ·)) := by
  induction rows with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨⟨p, hp, htail⟩, hs'⟩ := hs
    refine ⟨⟨c * p, ?_, ?_⟩, ih hs'⟩
    · rintro ⟨q, hq⟩
      rw [Nat.mul_assoc] at hq
      exact hp ⟨q, Nat.eq_of_mul_eq_mul_left hc hq⟩
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      obtain ⟨q, hq⟩ := htail e' he'
      exact ⟨q, by rw [hq, Nat.mul_assoc]⟩

/-- Shifted binary powers in strictly increasing order. -/
def binaryRows (t : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => (t * 2^(k+1) + 1) :: (binaryRows t k).map (2 * ·)

private theorem next_base (t k : Nat) : t * 2^(k+1) = 2 * (t * 2^k) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2]

theorem binaryRows_separated (t k : Nat) : Separated (binaryRows t k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨⟨2, ?_, ?_⟩, ih.scale (by decide : 0 < 2)⟩
    · rintro ⟨j, hj⟩
      rw [next_base] at hj
      omega
    · intro y hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact Nat.dvd_mul_right _ _

theorem mem_binaryRows {t k x : Nat} : x ∈ binaryRows t k ↔
    ∃ j, j < k ∧ x = t * 2^k + 2^j := by
  induction k generalizing x with
  | zero => simp [binaryRows]
  | succ k ih =>
    rw [binaryRows, List.mem_cons, List.mem_map]
    constructor
    · rintro (hx | ⟨z, hz, hz'⟩)
      · exact ⟨0, by omega, by simpa using hx⟩
      · obtain ⟨j, hj, hz⟩ := ih.mp hz
        refine ⟨j+1, by omega, ?_⟩
        rw [← hz', hz, next_base, Nat.pow_succ 2 j]
        omega
    · rintro ⟨j, hj, hx⟩
      cases j with
      | zero => exact Or.inl (by simpa using hx)
      | succ j =>
        right
        refine ⟨t * 2^k + 2^j, ih.mpr ⟨j, by omega, rfl⟩, ?_⟩
        rw [hx, next_base, Nat.pow_succ 2 j]
        omega

/-- For N=t*2^(k+1), use all k+2 distinct directions N+2^j, 0≤j≤k+1.
The sharp uniform number of slots is twice the second-largest direction. -/
theorem binary_sharp_width (t k width : Nat) :
    (∀ m, ∃ xs, Representatives m width
      ((t * 2^(k+1) + 2^(k+1)) :: binaryRows t (k+1)) xs) ↔
      2 * (t * 2^(k+1) + 2^k) ≤ width := by
  let N := t * 2^(k+1)
  let d := N + 2^k
  let D := N + 2^(k+1)
  have hpos : 0 < 2^k := Nat.two_pow_pos k
  have hsucc := Nat.pow_succ 2 k
  have hd : 0 < d := by dsimp [d]; omega
  have hle : d ≤ D := by dsimp [d, D]; omega
  have hD : D ≤ 2 * d := by dsimp [D, d]; omega
  have hrow : d ∈ binaryRows t (k+1) := mem_binaryRows.mpr ⟨k, by omega, rfl⟩
  have hsize (e : Nat) (he : e ∈ binaryRows t (k+1)) : 0 < e ∧ e ≤ d := by
    obtain ⟨j, hj, rfl⟩ := mem_binaryRows.mp he
    have hpos' := Nat.two_pow_pos j
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j ≤ k by omega)
    dsimp [d, N]
    omega
  exact (sharp_uniform_width (largest := D) (width := width) _ hd hle hrow
    (binaryRows_separated t (k+1)) hsize).trans (by rw [Nat.max_eq_right hD])

#print axioms sharp_uniform_width
#print axioms binary_sharp_width
end SeparatedRows
