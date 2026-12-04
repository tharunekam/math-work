import DecidablePrefixes

/-!
# Five-term obstruction for cubic deadlines

A strictly increasing B₃ prefix cannot meet the inclusive deadlines
`[0, 1, 6, 14, 29]`. The finite calculation first tests all four-term prefixes,
leaving four possible pairs of middle terms, then tests their fifth terms.
The row `[0, 1, 4, 15, 24]` attains the resulting ratio bound of `15/64`.
-/

namespace Erdos41.PrefixSearch

private abbrev Triple := Fin 5 × Fin 5 × Fin 5

private def shape (t : Triple) : Multiset (Fin 5) := t.1 ::ₘ t.2.1 ::ₘ t.2.2 ::ₘ 0

private def score (f : Fin 5 → ℕ) (t : Triple) := f t.1 + f t.2.1 + f t.2.2

private def triples4 : List Triple :=
  [(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 1, 1),
   (0, 1, 2), (0, 1, 3), (0, 2, 2), (0, 2, 3), (0, 3, 3),
   (1, 1, 1), (1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 2, 3),
   (1, 3, 3), (2, 2, 2), (2, 2, 3), (2, 3, 3), (3, 3, 3)]

private def triples5 : List Triple :=
  triples4 ++ [(0, 0, 4), (0, 1, 4), (0, 2, 4), (0, 3, 4), (0, 4, 4),
   (1, 1, 4), (1, 2, 4), (1, 3, 4), (1, 4, 4), (2, 2, 4),
   (2, 3, 4), (2, 4, 4), (3, 3, 4), (3, 4, 4), (4, 4, 4)]

private theorem distinct_scores {f : Fin 5 → ℕ} (hf : StrictMono f)
    (hB : NtupleCondition (Set.range f) 3) (ts : List Triple)
    (hshape : (ts.map shape).Nodup) : (ts.map (score f)).Nodup := by
  let s (I : Multiset (Fin 5)) := (I.map f).sum
  have he (t : Triple) : s (shape t) = score f t := by
    simp [s, shape, score, Nat.add_assoc]
  have hn : ((ts.map shape).map s).Nodup := by
    apply List.Nodup.map_on _ hshape
    intro I hI J hJ hsum
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hI
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hJ
    apply Multiset.map_injective hf.injective
    apply hB _ _ _ _ (by simp [shape]) (by simp [shape]) hsum
    all_goals
      intro x hx
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
      exact ⟨i, rfl⟩
  simpa only [List.map_map, Function.comp_def, he] using hn

private def row (c d e : ℕ) (i : Fin 5) : ℕ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => c
  | 3 => d
  | _ => e

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem four_choices :
    ∀ (c : Fin 7) (d : Fin 15), 1 < c.val → c.val < d.val →
      (triples4.map (score (row c d 0))).Nodup →
      (c.val, d.val) ∈ [(4,13), (4,14), (5,12), (6,14)] := by decide

set_option maxRecDepth 2048 in
set_option maxHeartbeats 2000000 in
private theorem five_choices :
    ∀ p ∈ ([(4,13), (4,14), (5,12), (6,14)] : List (ℕ × ℕ)), ∀ e : Fin 30, p.2 < e.val →
      ¬(triples5.map (score (row p.1 p.2 e))).Nodup := by decide

/-- The inclusive deadlines obtained by requiring every ratio in depth five to be
strictly below `15/64`. -/
def depthFiveCap : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 6
  | 3 => 14
  | _ => 29

/-- No five-term `B₃` prefix can meet the strict `15/64` ratio bound. -/
theorem no_depthFive_prefix : ¬ Nonempty (Prefix depthFiveCap 5) := by
  rintro ⟨p⟩
  let f (i : Fin 5) : ℕ := (p.val i).val
  have h0 : f 0 < 1 := (p.val 0).isLt
  have h1 : f 1 < 2 := (p.val 1).isLt
  have h01 : f 0 < f 1 := p.property.1 (by decide : (0 : Fin 5) < 1)
  have h12 : f 1 < f 2 := p.property.1 (by decide : (1 : Fin 5) < 2)
  have h23 : f 2 < f 3 := p.property.1 (by decide : (2 : Fin 5) < 3)
  have h34 : f 3 < f 4 := p.property.1 (by decide : (3 : Fin 5) < 4)
  have hf0 : f 0 = 0 := by omega
  have hf1 : f 1 = 1 := by omega
  have hrow : f = row (f 2) (f 3) (f 4) := by
    funext i
    fin_cases i <;> first | exact hf0 | exact hf1 | rfl
  have h4 := distinct_scores (f := f) p.property.1 p.property.2 triples4 (by decide)
  have h5 := distinct_scores (f := f) p.property.1 p.property.2 triples5 (by decide)
  rw [hrow] at h4 h5
  have he4 : ∀ c d e : ℕ, triples4.map (score (row c d e)) =
      triples4.map (score (row c d 0)) := by intros; rfl
  rw [he4] at h4
  have h2 : 1 < f 2 := hf1 ▸ h12
  exact five_choices (f 2, f 3)
    (four_choices (p.val 2) (p.val 3) h2 h23 h4) (p.val 4) h34 h5

/-- In every five-term B₃ sequence, one of the five ratios
`f i / (i + 1)³` is at least `15/64`, stated without division. -/
theorem depthFive_ratio_bound {f : Fin 5 → ℕ} (hf : StrictMono f)
    (hB : NtupleCondition (Set.range f) 3) :
    ∃ i : Fin 5, 15 * (i.val + 1) ^ 3 ≤ 64 * f i := by
  by_contra hn
  push Not at hn
  have hcap (i : Fin 5) : f i < depthFiveCap i + 1 := by
    have hi := hn i
    fin_cases i <;> norm_num [depthFiveCap] at hi ⊢ <;> omega
  exact no_depthFive_prefix ⟨⟨fun i => ⟨f i, hcap i⟩, hf, hB⟩⟩

/-- The lower bound is attained by the five-term B₃ set `{0,1,4,15,24}`. -/
theorem depthFive_ratio_attained :
    ∃ f : Fin 5 → ℕ, StrictMono f ∧ NtupleCondition (Set.range f) 3 ∧
      ∀ i, 64 * f i ≤ 15 * (i.val + 1) ^ 3 := by
  let f (i : Fin 5) : ℕ :=
    match i.val with
    | 0 => 0
    | 1 => 1
    | 2 => 4
    | 3 => 15
    | _ => 24
  refine ⟨f, ?_, (tripleTest_spec f).mp ?_, ?_⟩
  · change ∀ i j : Fin 5, i < j → f i < f j
    decide
  · set_option maxRecDepth 2048 in
    set_option maxHeartbeats 4000000 in
    decide
  · decide

end Erdos41.PrefixSearch
