import CubeFaceBridge

/-! Rooted rank transport for an actual subgraph of the finite cube. A backward
arc at a retained neighbor counts one unit in the transport error. -/

open Finset SimpleGraph
open scoped BigOperators Classical
open OMA.R_Erdos86_erdos_86_R2

noncomputable section

namespace MathFleet.W58.LinkRankTransport

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev flip {n : ℕ} (x : Cube n) (i : Fin n) := Function.update x i (!x i)

variable {n : ℕ}

def axes (G : SimpleGraph (Cube n)) (x : Cube n) : Finset (Fin n) :=
  univ.filter fun i => G.Adj x (flip x i)

theorem mem_axes (G : SimpleGraph (Cube n)) (x : Cube n) (i : Fin n) :
    i ∈ axes G x ↔ G.Adj x (flip x i) := by simp [axes]

def degree (G : SimpleGraph (Cube n)) (x : Cube n) := (axes G x).card

theorem degree_eq (G : SimpleGraph (Cube n)) (hG : G ≤ hypercube n) (x : Cube n) :
    degree G x = G.degree x := (degree_eq_card_flip G hG x).symm

theorem degree_le (G : SimpleGraph (Cube n)) (x : Cube n) : degree G x ≤ n := by
  simpa only [degree, Fintype.card_fin] using card_le_univ (axes G x)

/-- An arc j → i uses the two retained root edges and the outer edge at x_i. -/
def Arc (G : SimpleGraph (Cube n)) (x : Cube n) (j i : Fin n) : Prop :=
  j ≠ i ∧ i ∈ axes G x ∧ j ∈ axes G x ∧ j ∈ axes G (flip x i)

theorem arc_asymm {G : SimpleGraph (Cube n)} (hG : ¬ cycleGraph 4 ⊑ G)
    {x : Cube n} {j i : Fin n} (h : Arc G x j i) : ¬ Arc G x i j := by
  rintro ⟨_, _, _, hc⟩
  obtain ⟨hji, hi, hj, hb⟩ := h
  have hd := (mem_axes _ _ _).mp hc
  rw [← show flip (flip x i) j = flip (flip x j) i from flip_comm x hji.symm] at hd
  exact no_square_of_c4_free G hG x hji.symm
    ⟨(mem_axes _ _ _).mp hi, (mem_axes _ _ _).mp hb, hd.symm, ((mem_axes _ _ _).mp hj).symm⟩

/-- The input permutation ranks the unretained directions before the retained ones. -/
def Suffix (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n) : Prop :=
  ∀ i, i ∈ axes G x ↔ n - degree G x ≤ (r i).val

def backward (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n) (i : Fin n) :
    Finset (Fin n) := univ.filter fun j => Arc G x j i ∧ r i < r j

def feedback (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n) : ℕ :=
  ∑ i ∈ axes G x, (backward G x r i).card

theorem neighbor_rank (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n)
    (hr : Suffix G x r) {i : Fin n} (hi : i ∈ axes G x) :
    degree G (flip x i) ≤ ((r i).val + 1) + (backward G x r i).card := by
  let early := univ.filter fun j => r j ≤ r i
  have cap : early.card ≤ (r i).val + 1 := by
    calc
      early.card ≤ (Iic (r i)).card := card_le_card_of_injOn r
        (fun j hj => mem_Iic.mpr (mem_filter.mp hj).2) r.injective.injOn
      _ = _ := Fin.card_Iic _
  have sub : axes G (flip x i) ⊆ early ∪ backward G x r i := by
    intro j hj
    by_cases he : r j ≤ r i
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, he⟩)
    · have hgt := lt_of_not_ge he
      have ha : j ∈ axes G x := (hr j).mpr (le_trans ((hr i).mp hi) hgt.le)
      have hji : j ≠ i := fun e => (ne_of_lt hgt) (congrArg r e.symm)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨hji, hi, ha, hj⟩, hgt⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_right cap _))

def tail (n d : ℕ) (φ : ℕ → ℝ) : ℝ :=
  ∑ j : Fin n, if n - d ≤ j.val then φ (j.val + 1) else 0

private theorem rank_sum (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n)
    (hr : Suffix G x r) (φ : ℕ → ℝ) :
    (∑ i ∈ axes G x, φ ((r i).val + 1)) = tail n (degree G x) φ := by
  calc
    _ = ∑ i : Fin n, if G.Adj x (flip x i) then φ ((r i).val+1) else 0 := by
      rw [axes, Finset.sum_filter]
    _ = ∑ i : Fin n, if n-degree G x ≤ (r i).val then φ ((r i).val+1) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← mem_axes G x i, hr i]
      by_cases h : n - degree G x ≤ (r i).val <;> simp [h]
    _ = _ := Equiv.sum_comp r (fun j : Fin n => if n-degree G x ≤ j.val then φ (j.val+1) else 0)

private theorem grow (φ : ℕ → ℝ) (Λ : ℝ) (hφ : Monotone φ)
    (hstep : ∀ t, φ (t+1) ≤ φ t + Λ) {a b k : ℕ} (h : a ≤ b+k) :
    φ a ≤ φ b + Λ*(k : ℝ) := by
  apply (hφ h).trans
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hstep (b+k)
    rw [Nat.cast_succ, mul_add, mul_one]
    exact hs.trans (by linarith)

theorem local_transport (G : SimpleGraph (Cube n)) (x : Cube n) (r : Fin n ≃ Fin n)
    (hr : Suffix G x r) (φ : ℕ → ℝ) (Λ : ℝ) (hφ : Monotone φ)
    (hstep : ∀ t, φ (t+1) ≤ φ t+Λ) :
    (∑ i ∈ axes G x, φ (degree G (flip x i))) ≤
      tail n (degree G x) φ + Λ*(feedback G x r : ℝ) := by
  calc
    _ ≤ ∑ i ∈ axes G x, (φ ((r i).val+1) + Λ*((backward G x r i).card : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact grow φ Λ hφ hstep (neighbor_rank G x r hr hi)
    _ = _ := by
      simp only [Finset.sum_add_distrib, rank_sum G x r hr, feedback, Nat.cast_sum, Finset.mul_sum]

private theorem endpoint_count (G : SimpleGraph (Cube n)) (φ : ℕ → ℝ) :
    (∑ x : Cube n, ∑ i ∈ axes G x, φ (degree G (flip x i))) =
      ∑ x : Cube n, (degree G x : ℝ)*φ (degree G x) := by
  have perm (i : Fin n) :
      (∑ x : Cube n, if G.Adj x (flip x i) then φ (degree G (flip x i)) else 0) =
      ∑ x : Cube n, if G.Adj x (flip x i) then φ (degree G x) else 0 := by
    let e : Cube n ≃ Cube n :=
      ⟨fun x => flip x i, fun x => flip x i, fun x => flip_invol x i, fun x => flip_invol x i⟩
    let f : Cube n → ℝ := fun x => if G.Adj x (flip x i) then φ (degree G x) else 0
    calc
      _ = ∑ x : Cube n, f (flip x i) := by
        apply Finset.sum_congr rfl
        intro x _
        simp only [f, flip_invol]
        rw [G.adj_comm (flip x i) x]
      _ = _ := Equiv.sum_comp e f
  calc
    _ = ∑ i : Fin n, ∑ x : Cube n, if G.Adj x (flip x i) then φ (degree G (flip x i)) else 0 := by
      simp only [axes, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = ∑ i : Fin n, ∑ x : Cube n, if G.Adj x (flip x i) then φ (degree G x) else 0 :=
      Finset.sum_congr rfl (fun i _ => perm i)
    _ = ∑ x : Cube n, ∑ _i ∈ axes G x, φ (degree G x) := by
      simp only [axes, Finset.sum_filter]
      rw [Finset.sum_comm]
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, degree]

theorem transport (G : SimpleGraph (Cube n)) (r : Cube n → Fin n ≃ Fin n)
    (hr : ∀ x, Suffix G x (r x)) (φ : ℕ → ℝ) (Λ : ℝ) (hφ : Monotone φ)
    (hstep : ∀ t, φ (t+1) ≤ φ t+Λ) :
    (∑ x : Cube n, (degree G x : ℝ)*φ (degree G x)) ≤
      (∑ x : Cube n, tail n (degree G x) φ) + Λ*∑ x : Cube n, (feedback G x (r x) : ℝ) := by
  rw [← endpoint_count]
  have h := Finset.sum_le_sum (s := (univ : Finset (Cube n)))
    (fun x _ => local_transport G x (r x) (hr x) φ Λ hφ hstep)
  simpa only [Finset.sum_add_distrib, Finset.mul_sum] using h

/-- A pointwise finite dual certificate bounds the actual number of retained edges. -/
theorem edge_bound (G : SimpleGraph (Cube n)) (hG : G ≤ hypercube n)
    (r : Cube n → Fin n ≃ Fin n) (hr : ∀ x, Suffix G x (r x))
    (φ : ℕ → ℝ) (Λ C : ℝ) (hφ : Monotone φ) (hstep : ∀ t, φ (t+1) ≤ φ t+Λ)
    (hdual : ∀ d ≤ n, (d : ℝ) - (d : ℝ)*φ d + tail n d φ ≤ C) :
    2*(G.edgeSet.ncard : ℝ) ≤ (2:ℝ)^n*C + Λ*∑ x : Cube n, (feedback G x (r x) : ℝ) := by
  have ht := transport G r hr φ Λ hφ hstep
  have hd := Finset.sum_le_sum (s := (univ : Finset (Cube n)))
    (fun x _ => hdual (degree G x) (degree_le G x))
  have hc : (∑ _x : Cube n, C) = (2:ℝ)^n*C := by
    simp [Cube, Fintype.card_pi, nsmul_eq_mul]
  have he : (∑ x : Cube n, degree G x) = 2*G.edgeSet.ncard := by
    simpa only [degree_eq G hG] using sum_degree_eq_twice_ncard G
  have heR : (∑ x : Cube n, (degree G x : ℝ)) = 2*(G.edgeSet.ncard : ℝ) := by
    exact_mod_cast he
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hc, heR] at hd
  linarith

#print axioms arc_asymm
#print axioms neighbor_rank
#print axioms transport
#print axioms edge_bound

end MathFleet.W58.LinkRankTransport
