import OMAReductions.R_OeisA247824_conjecture_2_R1
import OMAReductions.R_OeisA247824_conjecture_2_R2_H2_R1
import Mathlib.Tactic

/-! Transfer the checked absolute prime counts and forward iterates to @steveDOTdigital's
original finite interval criterion for Khai-Hoan Nguyen-Dang's A247824 counterexample.
@connoranderson supplied the rank traps and @Wrosoly the four-slope subdivision. -/
namespace W854.OriginalCover

def argument (k m : ℕ) : ℕ := k * (m + 1322164) - 20868473

def admissible (k : ℕ) (b : ℕ × ℕ) : Prop :=
  Nat.primeCounting (argument k b.2) < b.1 ∨
    b.2 ≤ Nat.primeCounting' (argument k b.1) ∨
    (b.1 = b.2 ∧ ¬ Nat.Prime (argument k b.1))

def covered (S : Finset (ℕ × ℕ)) (m : ℕ) : Prop :=
  ∃ b ∈ S, b.1 ≤ m ∧ m ≤ b.2

theorem covered_left {S T : Finset (ℕ × ℕ)} {m : ℕ} (h : covered S m) :
    covered (S ∪ T) m := by
  obtain ⟨b, hb, hlo, hhi⟩ := h
  exact ⟨b, Finset.mem_union.mpr (Or.inl hb), hlo, hhi⟩

theorem covered_right {S T : Finset (ℕ × ℕ)} {m : ℕ} (h : covered T m) :
    covered (S ∪ T) m := by
  obtain ⟨b, hb, hlo, hhi⟩ := h
  exact ⟨b, Finset.mem_union.mpr (Or.inr hb), hlo, hhi⟩

def cut (k X : ℕ) : ℕ := (X + 20868473) / k - 1322164

theorem cut_spec {k m X : ℕ} (hk : 0 < k) (hm : 0 < m) :
    m ≤ cut k X ↔ argument k m ≤ X := by
  unfold cut argument
  constructor
  · intro below
    have h : m + 1322164 ≤ (X + 20868473) / k := by omega
    have mul := (Nat.le_div_iff_mul_le hk).mp h
    rw [Nat.mul_comm (m + 1322164) k] at mul
    omega
  · intro below
    have mul : k * (m + 1322164) ≤ X + 20868473 := by omega
    rw [Nat.mul_comm k (m + 1322164)] at mul
    have h := (Nat.le_div_iff_mul_le hk).mpr mul
    omega

def interval (k : ℕ) (a : ℕ × ℕ) : ℕ × ℕ :=
  (min a.2 (cut k a.1) + 1, max a.2 (cut k a.1))

theorem interval_valid {k X M : ℕ} (hk : 0 < k)
    (rank : Nat.primeCounting X = M) (diff : M ≠ cut k X) :
    admissible k (interval k (X,M)) := by
  rcases lt_or_gt_of_ne diff with lo | hi
  · apply Or.inl
    change Nat.primeCounting (argument k (max M (cut k X))) < min M (cut k X) + 1
    rw [max_eq_right lo.le, min_eq_left lo.le]
    have a := (cut_spec (k := k) (X := X) (m := cut k X) hk (by omega)).mp (le_refl _)
    have h := Nat.monotone_primeCounting a
    omega
  · apply Or.inr
    apply Or.inl
    change max M (cut k X) ≤ Nat.primeCounting' (argument k (min M (cut k X) + 1))
    rw [max_eq_left hi.le, min_eq_right hi.le]
    have a : X < argument k (cut k X + 1) := by
      by_contra! bad
      have impossible := (cut_spec (k := k) (X := X) (m := cut k X + 1) hk (Nat.zero_lt_succ _)).mpr bad
      omega
    have h := Nat.monotone_primeCounting' (show X+1 ≤ argument k (cut k X+1) by omega)
    change Nat.primeCounting X ≤ Nat.primeCounting' (argument k (cut k X+1)) at h
    omega

def anchorBlocks (k : ℕ) (A : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (A.filter (fun a => a.2 ≠ cut k a.1)).image (interval k)

theorem anchor_valid {A : Finset (ℕ × ℕ)} {k : ℕ} (hk : 0 < k)
    (ranks : ∀ a ∈ A, Nat.primeCounting a.1 = a.2) :
    ∀ b ∈ anchorBlocks k A, admissible k b := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨ha, diff⟩ := Finset.mem_filter.mp ha
  exact interval_valid hk (ranks a ha) diff

theorem aligned_of_uncovered {A : Finset (ℕ × ℕ)} {k m : ℕ}
    (out : ¬ covered (anchorBlocks k A) m) {a : ℕ × ℕ} (ha : a ∈ A) :
    m ≤ a.2 ↔ m ≤ cut k a.1 := by
  by_cases same : a.2 = cut k a.1
  · rw [same]
  have member : interval k a ∈ anchorBlocks k A :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, same⟩, rfl⟩
  have outside : ¬ ((interval k a).1 ≤ m ∧ m ≤ (interval k a).2) :=
    fun bounds => out ⟨_, member, bounds⟩
  change ¬ (min a.2 (cut k a.1) + 1 ≤ m ∧ m ≤ max a.2 (cut k a.1)) at outside
  rcases le_total a.2 (cut k a.1) with h | h
  · rw [min_eq_left h, max_eq_right h] at outside
    omega
  · rw [min_eq_right h, max_eq_left h] at outside
    omega

theorem jump_cover (f rank : ℕ → ℕ) (first : ℕ)
    (jump : ∀ a, a < f a → f a ≤ rank a + 1) (j : ℕ) :
    ∃ blocks : Finset (ℕ × ℕ),
      (∀ m, first ≤ m → m < f^[j] first → covered blocks m) ∧
      ∀ b ∈ blocks, b.2 ≤ rank b.1 := by
  induction j with
  | zero =>
    refine ⟨∅, ?_, by simp⟩
    intro m low high
    change m < first at high
    omega
  | succ j ih =>
    obtain ⟨blocks, past, valid⟩ := ih
    let a := f^[j] first
    let b := f a
    have last : f^[j+1] first = b := by simp only [Function.iterate_succ_apply']
    by_cases grows : a < b
    · refine ⟨insert (a,b-1) blocks, ?_, ?_⟩
      · intro m low high
        rw [last] at high
        by_cases old : m < a
        · obtain ⟨c, hc, hl, hr⟩ := past m low old
          exact ⟨c, Finset.mem_insert_of_mem hc, hl, hr⟩
        · exact ⟨(a,b-1), Finset.mem_insert_self _ _, by change a ≤ m; omega,
              by change m ≤ b-1; omega⟩
      · intro c hc
        rcases Finset.mem_insert.mp hc with same | hc
        · subst c
          change b-1 ≤ rank a
          have h : b ≤ rank a+1 := jump a grows
          omega
        · exact valid c hc
    · refine ⟨blocks, ?_, valid⟩
      intro m low high
      rw [last] at high
      apply past m low
      change m < a
      omega

def forward (k a : ℕ) : ℕ :=
  max a (min 1748116320732 (Nat.primeCounting' (argument k a)+1))

theorem prefix_at {t k endPoint : ℕ} (hk : t ≤ k)
    (reach : endPoint ≤ (forward t)^[850] 1) :
    ∃ blocks : Finset (ℕ × ℕ),
      (∀ m, 1 ≤ m → m < endPoint → covered blocks m) ∧ ∀ b ∈ blocks, admissible k b := by
  have jump (a : ℕ) (h : a < forward t a) :
      forward t a ≤ Nat.primeCounting' (argument t a)+1 := by
    unfold forward at h ⊢
    have inc : a < min 1748116320732 (Nat.primeCounting' (argument t a)+1) :=
      (lt_max_iff.mp h).resolve_left (lt_irrefl a)
    exact (max_eq_right inc.le).le.trans (min_le_right _ _)
  obtain ⟨S, cover, good⟩ := jump_cover (forward t)
    (fun a => Nat.primeCounting' (argument t a)) 1 jump 850
  refine ⟨S, fun m lo hi => cover m lo (hi.trans_le reach), ?_⟩
  intro b hb
  have mul := Nat.mul_le_mul_right (b.1+1322164) hk
  have args : argument t b.1 ≤ argument k b.1 := Nat.sub_le_sub_right mul _
  exact Or.inr (Or.inl ((good b hb).trans (Nat.monotone_primeCounting' args)))

def milestone (k : ℕ) : ℕ :=
  if k < 16 then 1 else if k = 16 then 1868322 else if k = 17 then 5439831
  else if k = 18 then 13035617 else 30841311

theorem all_prefixes (known : OMA.R_OeisA247824_conjecture_2_R2_H2_R1.H1) (k : ℕ) :
    ∃ blocks : Finset (ℕ × ℕ),
      (∀ m, 1 ≤ m → m < milestone k → covered blocks m) ∧ ∀ b ∈ blocks, admissible k b := by
  by_cases low : k < 16
  · refine ⟨∅, ?_, by simp⟩
    intro m lo hi
    rw [show milestone k = 1 by simp [milestone, low]] at hi
    omega
  by_cases k16 : k = 16
  · subst k
    exact prefix_at (t := 16) (k := 16) (endPoint := 1868322) (by decide) (known 16 (by decide) (by decide))
  by_cases k17 : k = 17
  · subst k
    exact prefix_at (t := 17) (k := 17) (endPoint := 5439831) (by decide) (known 17 (by decide) (by decide))
  by_cases k18 : k = 18
  · subst k
    exact prefix_at (t := 18) (k := 18) (endPoint := 13035617) (by decide) (known 18 (by decide) (by decide))
  rw [show milestone k = 30841311 by simp [milestone, low, k16, k17, k18]]
  exact prefix_at (t := 19) (k := k) (endPoint := 30841311) (by omega) (known 19 (by decide) (by decide))

def Residual (A : Finset (ℕ × ℕ)) (bound : ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 64 → ∃ blocks : Finset (ℕ × ℕ),
    (∀ m : ℕ, 1 ≤ m → m < 1748116320732 → bound k ≤ m →
      (∀ a ∈ A, m ≤ a.2 ↔ m ≤ cut k a.1) → covered blocks m) ∧
    ∀ b ∈ blocks, admissible k b

theorem residual_suffices (A : Finset (ℕ × ℕ)) (ranks : ∀ a ∈ A, Nat.primeCounting a.1 = a.2)
    (bound : ℕ → ℕ) (prefix : ∀ k : ℕ, ∃ S : Finset (ℕ × ℕ),
      (∀ m, 1 ≤ m → m < bound k → covered S m) ∧ ∀ b ∈ S, admissible k b)
    (tail : Residual A bound) : OMA.R_OeisA247824_conjecture_2_R1.H2 := by
  classical
  intro k hk top
  obtain ⟨S, sc, sv⟩ := prefix k
  obtain ⟨T, tc, tv⟩ := tail k hk top
  refine ⟨(S ∪ anchorBlocks k A) ∪ T, ?_, ?_⟩
  · intro m lo hi
    by_cases small : m < bound k
    · exact covered_left (covered_left (sc m lo small))
    by_cases middle : covered (anchorBlocks k A) m
    · exact covered_left (covered_right middle)
    exact covered_right (tc m lo hi (by omega) (fun a ha => aligned_of_uncovered middle ha))
  · intro b hb
    rcases Finset.mem_union.mp hb with hm | ht
    · rcases Finset.mem_union.mp hm with hs | ha
      · exact sv b hs
      · exact anchor_valid hk ranks b ha
    · exact tv b ht

end W854.OriginalCover

#print axioms W854.OriginalCover.cut_spec
#print axioms W854.OriginalCover.interval_valid
#print axioms W854.OriginalCover.jump_cover
#print axioms W854.OriginalCover.all_prefixes
#print axioms W854.OriginalCover.residual_suffices
