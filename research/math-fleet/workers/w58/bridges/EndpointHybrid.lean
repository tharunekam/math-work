import RowReplacement

/-! Canonical cube row hybrids and one-pass compression. The matching formula
and cofinal graph extremality argument remain separate. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2
open MathFleet.W58.AlternatingLayers

namespace MathFleet.W58.EndpointHybrid

variable {n : ℕ}

def rowGraph (R : Fin n → SimpleGraph (Cube n)) : SimpleGraph (Cube n) where
  Adj x y := ∃ i, y = flip x i ∧ (R i).Adj x y
  symm := ⟨by
    rintro x y ⟨i, rfl, h⟩
    exact ⟨i, (flip_invol x i).symm, h.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact flip_ne_self x i hi.symm⟩

theorem rowGraph_le (R : Fin n → SimpleGraph (Cube n)) :
    rowGraph R ≤ hypercube n := by
  rintro x y ⟨i, hi, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, hi⟩

theorem rowGraph_adj (R : Fin n → SimpleGraph (Cube n)) (v : Cube n) (i : Fin n) :
    (rowGraph R).Adj v (flip v i) ↔ (R i).Adj v (flip v i) := by
  constructor
  · rintro ⟨j, hj, ha⟩
    by_cases h : i = j
    · subst j
      exact ha
    · exact (flip_ne_flip v h hj).elim
  · intro ha
    exact ⟨i, rfl, ha⟩

def pair (H : SimpleGraph (Cube n)) (v : Cube n) (i j : Fin n) : Prop :=
  H.Adj v (flip v i) ∧ H.Adj (flip v j) (flip (flip v j) i)

theorem no_full_pair (H : SimpleGraph (Cube n)) (hf : ¬ cycleGraph 4 ⊑ H)
    (v : Cube n) {i j : Fin n} (hij : i ≠ j) :
    ¬ (pair H v i j ∧ pair H v j i) := by
  rintro ⟨⟨a, b⟩, c, d⟩
  apply no_square_of_c4_free H hf v hij
  refine ⟨a, d, ?_, c.symm⟩
  rw [flip_comm v hij]
  exact b.symm

theorem free_of_no_pair (H : SimpleGraph (Cube n)) (hle : H ≤ hypercube n)
    (h : ∀ v i j, i ≠ j → ¬ (pair H v i j ∧ pair H v j i)) :
    ¬ cycleGraph 4 ⊑ H := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ hle
  rintro v i j hij ⟨a, b, c, d⟩
  apply h v i j hij
  refine ⟨⟨a, ?_⟩, d.symm, b⟩
  change H.Adj (flip v j) (flip (flip v j) i)
  have hc : H.Adj (flip (flip v i) j) (flip v j) := c
  have hcomm : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
  exact (congrArg (fun z => H.Adj (flip v j) z) hcomm).mp hc.symm

def hybrid (A B : SimpleGraph (Cube n)) (S : Finset (Fin n)) :
    SimpleGraph (Cube n) := rowGraph (fun i => if i ∈ S then B else A)

theorem pair_hybrid (A B : SimpleGraph (Cube n)) (S : Finset (Fin n))
    (v : Cube n) (i j : Fin n) :
    pair (hybrid A B S) v i j ↔ if i ∈ S then pair B v i j else pair A v i j := by
  by_cases hi : i ∈ S
  · simp only [hybrid, pair, rowGraph_adj, if_pos hi]
  · simp only [hybrid, pair, rowGraph_adj, if_neg hi]

theorem hybrid_free_iff (A B : SimpleGraph (Cube n)) (S : Finset (Fin n))
    (hA : ¬ cycleGraph 4 ⊑ A) (hB : ¬ cycleGraph 4 ⊑ B) :
    (¬ cycleGraph 4 ⊑ hybrid A B S) ↔
      ∀ v i j, i ∈ S → j ∉ S → ¬ (pair B v i j ∧ pair A v j i) := by
  constructor
  · intro hf v i j hi hj hp
    have hne : i ≠ j := by
      intro he
      exact hj (he ▸ hi)
    apply no_full_pair _ hf v hne
    simpa only [pair_hybrid, if_pos hi, if_neg hj] using hp
  · intro hm
    apply free_of_no_pair _ (rowGraph_le _)
    intro v i j hij hp
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have h₁ := (pair_hybrid A B S v i j).mp hp.1
        have h₂ := (pair_hybrid A B S v j i).mp hp.2
        rw [if_pos hi] at h₁
        rw [if_pos hj] at h₂
        exact no_full_pair B hB v hij ⟨h₁, h₂⟩
      · have h₁ := (pair_hybrid A B S v i j).mp hp.1
        have h₂ := (pair_hybrid A B S v j i).mp hp.2
        rw [if_pos hi] at h₁
        rw [if_neg hj] at h₂
        exact hm v i j hi hj ⟨h₁, h₂⟩
    · by_cases hj : j ∈ S
      · have h₁ := (pair_hybrid A B S v i j).mp hp.1
        have h₂ := (pair_hybrid A B S v j i).mp hp.2
        rw [if_neg hi] at h₁
        rw [if_pos hj] at h₂
        exact hm v j i hj hi ⟨h₂, h₁⟩
      · have h₁ := (pair_hybrid A B S v i j).mp hp.1
        have h₂ := (pair_hybrid A B S v j i).mp hp.2
        rw [if_neg hi] at h₁
        rw [if_neg hj] at h₂
        exact no_full_pair A hA v hij ⟨h₁, h₂⟩

def RowSub (A B : SimpleGraph (Cube n)) (i : Fin n) : Prop :=
  ∀ v, A.Adj v (flip v i) → B.Adj v (flip v i)

theorem rowSub_interval (G : ℕ → SimpleGraph (Cube n)) (i : Fin n) (p a b : ℕ)
    (hstep : ∀ t, t ≠ p → RowSub (G (t + 1)) (G t) i) :
    a ≤ b → (∀ t, a ≤ t → t < b → t ≠ p) → RowSub (G b) (G a) i := by
  induction b with
  | zero =>
    intro hab _
    have he : a = 0 := by omega
    subst a
    exact fun _ h => h
  | succ b ih =>
    intro hab hav
    by_cases he : a = b + 1
    · subst a
      exact fun _ h => h
    · have hab' : a ≤ b := by omega
      have hb : b ≠ p := hav b hab' (by omega)
      have hs := ih hab' (fun t ht htb => hav t ht (by omega))
      exact fun v h => hs v (hstep b hb v h)

def compressed (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ) (N t : ℕ) :
    SimpleGraph (Cube n) :=
  rowGraph (fun i => if pos i < t then G N else G (pos i))

theorem compressed_pair (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ)
    (N t : ℕ) (v : Cube n) (i j : Fin n) :
    pair (compressed G pos N t) v i j ↔
      pair (if pos i < t then G N else G (pos i)) v i j := by
  simp only [pair, compressed, rowGraph_adj]

theorem compressed_le (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ) (N t : ℕ)
    (ht : t ≤ N)
    (hstep : ∀ i u, u ≠ pos i → RowSub (G (u + 1)) (G u) i) :
    compressed G pos N t ≤ G t := by
  rintro x y ⟨i, rfl, h⟩
  change (if pos i < t then G N else G (pos i)).Adj x (flip x i) at h
  by_cases hi : pos i < t
  · rw [if_pos hi] at h
    have hs := rowSub_interval G i (pos i) t N (hstep i) ht
      (fun u hu _ => by omega)
    exact hs x h
  · rw [if_neg hi] at h
    have hs := rowSub_interval G i (pos i) t (pos i) (hstep i)
      (by omega) (fun u _ hu => by omega)
    exact hs x h

theorem compressed_free (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ) (N t : ℕ)
    (ht : t ≤ N) (hstep : ∀ i u, u ≠ pos i → RowSub (G (u + 1)) (G u) i)
    (hf : ¬ cycleGraph 4 ⊑ G t) : ¬ cycleGraph 4 ⊑ compressed G pos N t := by
  have hle := compressed_le G pos N t ht hstep
  apply free_of_no_pair _ (rowGraph_le _)
  intro v i j hij hp
  exact no_full_pair (G t) hf v hij
    ⟨⟨hle hp.1.1, hle hp.1.2⟩, hle hp.2.1, hle hp.2.2⟩

theorem compressed_unchanged (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ)
    (N t : ℕ) (v : Cube n) (j : Fin n) (hj : pos j ≠ t) :
    (compressed G pos N t).Adj v (flip v j) ↔
      (compressed G pos N (t + 1)).Adj v (flip v j) := by
  simp only [compressed, rowGraph_adj]
  by_cases he : pos j < t
  · have he' : pos j < t + 1 := by omega
    simp only [if_pos he, if_pos he']
  · have he' : ¬ pos j < t + 1 := by omega
    simp only [if_neg he, if_neg he']

theorem compressed_end (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ) (N : ℕ)
    (hpos : ∀ i, pos i < N) (hG : G N ≤ hypercube n) :
    compressed G pos N N = G N := by
  ext x y
  constructor
  · rintro ⟨i, rfl, h⟩
    change (if pos i < N then G N else G (pos i)).Adj x (flip x i) at h
    rw [if_pos (hpos i)] at h
    exact h
  · intro h
    obtain ⟨i, hi⟩ := hypercube_adj_iff_exists_flip.mp (hG h)
    refine ⟨i, hi, ?_⟩
    change (if pos i < N then G N else G (pos i)).Adj x y
    rw [if_pos (hpos i)]
    exact h

theorem firstTouch_hits (G : ℕ → SimpleGraph (Cube n)) (pos : Fin n → ℕ)
    (N : ℕ) (v : Cube n) (i j : Fin n) (hij : pos i < pos j)
    (hj : pos j ≤ N) (hstep : ∀ k u, u ≠ pos k → RowSub (G (u + 1)) (G u) k)
    (hf : ¬ cycleGraph 4 ⊑ G (pos j)) :
    ¬ (pair (G N) v i j ∧ pair (G (pos j)) v j i) := by
  intro hp
  have hne : i ≠ j := by
    intro he
    subst j
    omega
  have hc := compressed_free G pos N (pos j) hj hstep hf
  apply no_full_pair _ hc v hne
  simpa only [compressed_pair, if_pos hij, if_neg (Nat.lt_irrefl (pos j))] using hp

theorem one_sided_variation {I : Type*} (s : Finset I) (x y : I → ℝ)
    (l M : ℝ) (hx : ∀ i ∈ s, l ≤ x i) (hy : ∀ i ∈ s, l ≤ y i)
    (hM : (∑ i ∈ s, x i) ≤ M) :
    (∑ i ∈ s, max (x i - y i) 0) ≤ M - (s.card : ℝ) * l := by
  have hi : ∀ i ∈ s, max (x i - y i) 0 ≤ x i - l := by
    intro i hm
    exact max_le (by linarith [hy i hm]) (by linarith [hx i hm])
  calc
    (∑ i ∈ s, max (x i - y i) 0) ≤ ∑ i ∈ s, (x i - l) := Finset.sum_le_sum hi
    _ = (∑ i ∈ s, x i) - (s.card : ℝ) * l := by
      simp [Finset.sum_sub_distrib, nsmul_eq_mul]
    _ ≤ M - (s.card : ℝ) * l := by linarith

#print axioms rowGraph_le
#print axioms rowGraph_adj
#print axioms no_full_pair
#print axioms free_of_no_pair
#print axioms pair_hybrid
#print axioms hybrid_free_iff
#print axioms rowSub_interval
#print axioms compressed_pair
#print axioms compressed_le
#print axioms compressed_free
#print axioms compressed_unchanged
#print axioms compressed_end
#print axioms firstTouch_hits
#print axioms one_sided_variation

end MathFleet.W58.EndpointHybrid
