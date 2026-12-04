import GhostSwitch

noncomputable section

open Set
open scoped BigOperators

namespace WastlundGhostCompetitor
open WastlundGhostDeletion WastlundGhostPhysical WastlundGhostSwitch

/- The cyclic counting identity below is the private sum_translates proof
of W08, CostBounds.lean, commit 79d546b, with the Costs abbreviation expanded and Equiv.sum_comp disambiguated.
Here it selects an actual physical-support competitor in both matching families. -/
private theorem sum_translates {k m n : ℕ} [NeZero m] [NeZero n]
    (row : Fin k → Fin m) (col : Fin k → Fin n) (a : Fin m → Fin n → ℝ) :
    (∑ r : Fin m, ∑ s : Fin n, ∑ i : Fin k, a (row i + r) (col i + s)) =
      (k : ℝ) * ∑ r, ∑ s, a r s := by
  classical
  calc
    _ = ∑ r, ∑ i, ∑ s, a (row i + r) (col i + s) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ r, ∑ s, a (row i + r) (col i + s) := Finset.sum_comm
    _ = ∑ _i : Fin k, ∑ r, ∑ s, a r s := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ r, ∑ s, a (row i + r) s := by
          apply Finset.sum_congr rfl
          intro r _
          exact Equiv.sum_comp (Equiv.addLeft (col i)) (a (row i + r))
        _ = ∑ r, ∑ s, a r s :=
          Equiv.sum_comp (Equiv.addLeft (row i)) (fun r => ∑ s, a r s)
    _ = _ := by simp [nsmul_eq_mul]

theorem ordinaryTemplate {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n)
    (w : Fin m → Fin n → ℝ) :
    ∃ (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n),
      (∑ i, w (r i) (c i)) ≤ ((k:ℝ)/((m:ℝ)*n))*(∑ x, ∑ y, w x y) := by
  classical
  let row := Fin.castLEEmb hkm
  let col := Fin.castLEEmb hkn
  by_cases hk : k=0
  · subst k
    exact ⟨row,col,by simp⟩
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  let T := (Fin k ↪ Fin m) × (Fin k ↪ Fin n)
  let top : T := (row,col)
  let score (p : T) := ∑ i, w (p.1 i) (p.2 i)
  have he : (Finset.univ : Finset T).Nonempty := ⟨top,Finset.mem_univ _⟩
  obtain ⟨p,_,hmin⟩ := Finset.univ.exists_min_image score he
  refine ⟨p.1,p.2,?_⟩
  have hsh (x : Fin m) (y : Fin n) :
      score p ≤ ∑ i, w (row i + x) (col i + y) :=
    hmin (row.trans (Equiv.addRight x).toEmbedding,col.trans (Equiv.addRight y).toEmbedding) (Finset.mem_univ _)
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m)))
    (fun x _ => Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun y _ => hsh x y))
  rw [sum_translates] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  dsimp [score] at hsum
  linarith only [hsum]

def allOrdinary {k m n : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n) :
    Finset (Option (Fin m) × Fin n) :=
  edges (r.trans ⟨Sum.inl,Sum.inl_injective⟩) c

theorem supportTemplate {k m n : ℕ} (r : Fin k ↪ Fin m) (c : Fin k ↪ Fin n)
    (w : Fin m → Fin n → ℝ) (x : Fin n → ℝ) :
    allOrdinary r c ∈ family k (∅ : Set (Fin n)) ∧
    amount w x (allOrdinary r c) = ∑ i, w (r i) (c i) := by
  classical
  let lift : Fin k ↪ Fin m ⊕ Fin n := r.trans ⟨Sum.inl,Sum.inl_injective⟩
  have hr : respects lift c := by intro i y e; cases e
  have hg : enabled (∅ : Set (Fin n)) (edges lift c) := by
    intro b hb
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
    have ho := congrArg Prod.fst hi
    change some (r i) = none at ho
    cases ho
  exact ⟨⟨edges_legal lift c hr,by simp [allOrdinary,edgesCard],hg⟩,price lift c w x⟩

theorem fullBase {k m n : ℕ} (hkm : k ≤ m) (hkn : k ≤ n) (w : Fin m → Fin n → ℝ) :
    ∃ s ∈ family (R:=Fin m) k (∅ : Set (Fin n)), ∀ x,
      amount w x s ≤ ((k:ℝ)/((m:ℝ)*n))*(∑ i, ∑ j, w i j) := by
  obtain ⟨r,c,h⟩ := ordinaryTemplate hkm hkn w
  refine ⟨allOrdinary r c,(supportTemplate r c w (fun _ => 0)).1,fun x => ?_⟩
  rw [(supportTemplate r c w x).2]
  exact h

theorem deletedBase {k m n : ℕ} (hkm : k+1 ≤ m) (hkn : k ≤ n) (b : Fin (n+1))
    (w : Fin m → Fin (n+1) → ℝ) (hw : ∀ r c, 0 ≤ w r c) :
    ∃ s ∈ small (R:=Fin m) k (∅ : Set (Fin (n+1))) b, ∀ x,
      amount w x s ≤ (((k:ℝ)+1)/((m:ℝ)*(n+1)))*(∑ i, ∑ j, w i j) := by
  classical
  let reduced (r : Fin m) (j : Fin n) := w r (b.succAbove j)
  obtain ⟨r,c,h⟩ := ordinaryTemplate (show k ≤ m by omega) hkn reduced
  let c' := c.trans b.succAboveEmb
  have hav (e) (he : e ∈ allOrdinary r c') : e.2 ≠ b := by
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp he
    exact (congrArg Prod.snd hi) ▸ b.succAbove_ne (c i)
  refine ⟨allOrdinary r c',⟨(supportTemplate r c' w (fun _ => 0)).1,hav⟩,fun x => ?_⟩
  rw [(supportTemplate r c' w x).2]
  have htot : (∑ i, ∑ j, reduced i j) ≤ ∑ i, ∑ j, w i j := by
    apply Finset.sum_le_sum
    intro i _
    rw [Fin.sum_univ_succAbove (w i) b]
    exact le_add_of_nonneg_left (hw i b)
  have hpos : 0 ≤ ∑ i, ∑ j, reduced i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hw i _
  have hf : (k:ℝ)/((m:ℝ)*n) ≤ ((k:ℝ)+1)/((m:ℝ)*(n+1)) := by
    by_cases hn : n=0
    · have hk : k=0 := by omega
      simp [hn,hk]; positivity
    · have hm : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmineq := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ n by exact_mod_cast hkn) hm.le
      nlinarith
  exact h.trans ((mul_le_mul_of_nonneg_right hf hpos).trans
    (mul_le_mul_of_nonneg_left htot (by positivity)))

end WastlundGhostCompetitor
