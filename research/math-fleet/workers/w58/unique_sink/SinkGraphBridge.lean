import SinkBinomial
import CubeFaceBridge

/-! The even-to-odd retained edges of a separating Boolean outmap form an
actual square-free subgraph of the canonical hypercube. Its graph-theoretic
degree agrees pointwise with the outmap's retained degree. -/

open Finset SimpleGraph
open scoped BigOperators Classical
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.SinkGraphBridge

open MathFleet.W58.SinkOutmap

variable {n : ℕ}

private abbrev toggle (x : Cube (Fin n)) (i : Fin n) : Cube (Fin n) :=
  Function.update x i (!x i)

private theorem weight_toggle_false (x : Cube (Fin n)) (i : Fin n) (hx : x i = false) :
    weight (toggle x i) = weight x + 1 := by
  have he : supportEquiv (toggle x i) = insert i (supportEquiv x) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [supportEquiv, toggle, hx]
    · simp [supportEquiv, toggle, hj]
  have hi : i ∉ supportEquiv x := by simp [supportEquiv, hx]
  change (supportEquiv (toggle x i)).card = (supportEquiv x).card + 1
  rw [he, card_insert_of_notMem hi]

private theorem parity_toggle (x : Cube (Fin n)) (i : Fin n) :
    Even (weight (toggle x i)) ↔ ¬ Even (weight x) := by
  cases hx : x i with
  | false =>
    have hw := weight_toggle_false x i hx
    simp only [Nat.even_iff]
    omega
  | true =>
    have hi : toggle x i i = false := by simp [toggle, hx]
    have hw := weight_toggle_false (toggle x i) i hi
    rw [show toggle (toggle x i) i = x from flip_invol x i] at hw
    simp only [Nat.even_iff]
    omega

/-- At an even vertex an outgoing edge is retained, and at an odd vertex an
incoming edge is retained. -/
def present (F : Cube (Fin n) → Cube (Fin n)) (x : Cube (Fin n)) (i : Fin n) : Prop :=
  F x i = true ↔ Even (weight x)

private theorem present_toggle {F : Cube (Fin n) → Cube (Fin n)} (hF : Separates F)
    (x : Cube (Fin n)) (i : Fin n) : present F (toggle x i) i ↔ present F x i := by
  obtain ⟨j, hj, hO⟩ := hF (flip_ne_self x i).symm
  have hji : j = i := by
    by_contra h
    exact hj (flip_ne x h).symm
  subst j
  have hb : F (toggle x i) i = !(F x i) := by
    change F x i ≠ F (toggle x i) i at hO
    cases h₁ : F x i <;> cases h₂ : F (toggle x i) i <;> simp_all
  unfold present
  rw [hb, parity_toggle]
  cases F x i <;> simp

/-- The graph retained by the parity orientation of a separating outmap. -/
def graph (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F) :
    SimpleGraph (Cube (Fin n)) where
  Adj x y := ∃ i, y = toggle x i ∧ present F x i
  symm := ⟨by
    rintro x y ⟨i, rfl, hp⟩
    exact ⟨i, (flip_invol x i).symm, (present_toggle hF x i).mpr hp⟩⟩
  loopless := ⟨by
    rintro x ⟨i, hi, _⟩
    exact flip_ne_self x i hi.symm⟩

theorem graph_le (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F) :
    graph F hF ≤ hypercube n := by
  rintro x y ⟨i, h, _⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨i, h⟩

theorem graph_adj (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F)
    (x : Cube (Fin n)) (i : Fin n) :
    (graph F hF).Adj x (Function.update x i (!x i)) ↔ present F x i := by
  constructor
  · rintro ⟨j, hj, hp⟩
    by_cases h : i = j
    · subst j
      exact hp
    · exact (flip_ne_flip x h hj).elim
  · intro hp
    exact ⟨i, rfl, hp⟩

private theorem same_out {F : Cube (Fin n) → Cube (Fin n)}
    {u v : Cube (Fin n)} {i : Fin n} (hu : present F u i) (hv : present F v i)
    (hp : Even (weight u) ↔ Even (weight v)) : F u i = F v i := by
  have he : F u i = true ↔ F v i = true := hu.trans (hp.trans hv.symm)
  cases ha : F u i <;> cases hb : F v i <;> simp_all

theorem graph_free (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F) :
    ¬ cycleGraph 4 ⊑ graph F hF := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (graph_le F hF)
  rintro v i j hij ⟨a, b, c, d⟩
  have hpi : present F (toggle v i) i :=
    (present_toggle hF v i).mpr ((graph_adj F hF v i).mp a)
  have hpj : present F (toggle v j) j :=
    (present_toggle hF v j).mpr ((graph_adj F hF v j).mp d.symm)
  have hcrossj : present F (toggle v i) j := (graph_adj F hF (toggle v i) j).mp b
  have hc : (graph F hF).Adj (toggle v j) (toggle (toggle v j) i) := by
    rw [← show toggle (toggle v i) j = toggle (toggle v j) i from flip_comm v hij]
    exact c.symm
  have hcrossi : present F (toggle v j) i := (graph_adj F hF (toggle v j) i).mp hc
  have hpar := (parity_toggle v i).trans (parity_toggle v j).symm
  obtain ⟨k, hx, hout⟩ := hF (flip_ne_flip v hij)
  by_cases hi : k = i
  · subst k
    exact hout (same_out hpi hcrossi hpar)
  by_cases hj : k = j
  · subst k
    exact hout (same_out hcrossj hpj hpar)
  exact hx ((flip_ne v hi).trans (flip_ne v hj).symm)

theorem graph_degree (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F)
    (x : Cube (Fin n)) : (graph F hF).degree x = retainedDegree F x := by
  classical
  rw [degree_eq_card_flip _ (graph_le F hF) x]
  have he : (univ.filter fun i => (graph F hF).Adj x (toggle x i)) =
      univ.filter (present F x) := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    exact graph_adj F hF x i
  rw [he]
  by_cases hx : Even (weight x)
  · have hpos : univ.filter (present F x) = supportEquiv (F x) := by
      ext i
      simp [present, hx, supportEquiv]
    rw [hpos]
    exact (if_pos hx).symm
  · have hneg : univ.filter (present F x) = (supportEquiv (F x))ᶜ := by
      ext i
      simp [present, hx, supportEquiv]
    rw [hneg, card_compl]
    exact (if_neg hx).symm

theorem edge_count (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F) :
    2 * (graph F hF).edgeSet.ncard = ∑ x : Cube (Fin n), retainedDegree F x := by
  rw [← sum_degree_eq_twice_ncard (graph F hF)]
  exact sum_congr rfl (fun x _ => graph_degree F hF x)

/-- A graph edge contributes twice to ordinary degree and four times to the
sum of the centered degrees. -/
theorem signed_edge_count (F : Cube (Fin n) → Cube (Fin n)) (hF : Separates F) :
    (4 : ℤ) * ((graph F hF).edgeSet.ncard : ℤ) - 2^n * (n : ℤ) =
      ∑ x : Cube (Fin n), centeredDegree F x := by
  have hedges : (2 : ℤ) * ((graph F hF).edgeSet.ncard : ℤ) =
      ∑ x : Cube (Fin n), (retainedDegree F x : ℤ) := by
    exact_mod_cast edge_count F hF
  have hconst : (∑ _x : Cube (Fin n), (n : ℤ)) = 2^n * (n : ℤ) := by
    simp [Cube, Fintype.card_pi, nsmul_eq_mul]
  simp only [centeredDegree, Fintype.card_fin, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, hconst, ← hedges]
  ring

/-- Exact central-binomial upper bound on the number of actual retained edges. -/
theorem graph_central_upper (n : ℕ) (F : Cube (Fin (n+1)) → Cube (Fin (n+1)))
    (hF : Separates F) :
    (4 : ℤ) * ((graph F hF).edgeSet.ncard : ℤ) - 2^(n+1) * ((n : ℤ)+1) ≤
      2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (show (4 : ℤ) * ((graph F hF).edgeSet.ncard : ℤ) -
        2^(n+1) * ((n+1 : ℕ) : ℤ) ≤ 2*((n : ℤ)+1)*(n.choose (n/2) : ℤ) from
      (signed_edge_count F hF).trans_le (signed_central_upper hF))

#print axioms graph_le
#print axioms graph_free
#print axioms graph_degree
#print axioms edge_count
#print axioms graph_central_upper

end MathFleet.W58.SinkGraphBridge
