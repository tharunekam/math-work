import AlternatingLayers

/-! An explicit regular square-free subgraph of every hypercube, with any
prescribed degree at most half the number of axes. -/

open SimpleGraph Finset
open scoped Classical BigOperators
open OMA.R_Erdos86_erdos_86_R2

namespace MathFleet.W58.RegularPairs

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev flip {n : ℕ} (v : Cube n) (i : Fin n) := Function.update v i (!v i)

variable {n d : ℕ}

/-- Pair k consists of directions 2k and 2k+1. -/
def outside (n : ℕ) (k : Fin d) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.val / 2 ≠ k.val

def selector (v : Cube n) (k : Fin d) : ℕ :=
  (∑ j ∈ outside n k, (v j).toNat) % 2

def axis (hd : 2*d ≤ n) (v : Cube n) (k : Fin d) : Fin n :=
  ⟨2*k.val + selector v k, by
    have hk := k.isLt
    have hs : selector v k < 2 := Nat.mod_lt _ (by decide)
    omega⟩

@[simp] theorem axis_pair (hd : 2*d ≤ n) (v : Cube n) (k : Fin d) :
    (axis hd v k).val / 2 = k.val := by
  have hs : selector v k < 2 := Nat.mod_lt _ (by decide)
  change (2*k.val + selector v k) / 2 = k.val
  omega

private theorem selector_inside (v : Cube n) (k : Fin d) (i : Fin n)
    (hi : i.val / 2 = k.val) : selector (flip v i) k = selector v k := by
  unfold selector
  apply congrArg (fun z : ℕ => z % 2)
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    exact (Finset.mem_filter.mp hj).2 hi
  simp [flip, hji]

private theorem selector_outside (v : Cube n) (k : Fin d) (i : Fin n)
    (hi : i.val / 2 ≠ k.val) : selector (flip v i) k ≠ selector v k := by
  let t := outside n k
  have hit : i ∈ t := by simp [t, outside, hi]
  let r := ∑ j ∈ t.erase i, (v j).toNat
  have hold : (∑ j ∈ t, (v j).toNat) = r + (v i).toNat :=
    (Finset.sum_erase_add (s := t) (fun j => (v j).toNat) hit).symm
  have hrest : (∑ j ∈ t.erase i, ((flip v i) j).toNat) = r := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [flip, (Finset.mem_erase.mp hj).1]
  have hnew : (∑ j ∈ t, ((flip v i) j).toNat) = r + (!v i).toNat := by
    have h := (Finset.sum_erase_add (s := t) (fun j => ((flip v i) j).toNat) hit).symm
    rw [hrest] at h
    exact h.trans (by simp [flip])
  change (∑ j ∈ t, ((flip v i) j).toNat) % 2 ≠ (∑ j ∈ t, (v j).toNat) % 2
  rw [hnew, hold]
  cases hv : v i <;> simp <;> omega

private theorem axis_own (hd : 2*d ≤ n) (v : Cube n) (k : Fin d) :
    axis hd (flip v (axis hd v k)) k = axis hd v k := by
  apply Fin.ext
  change 2*k.val + selector (flip v (axis hd v k)) k = 2*k.val + selector v k
  rw [selector_inside v k _ (axis_pair hd v k)]

/-- Exactly one undirected edge incident to each vertex for each active pair. -/
def graph (hd : 2*d ≤ n) : SimpleGraph (Cube n) where
  Adj v w := ∃ k : Fin d, w = flip v (axis hd v k)
  symm := ⟨by
    rintro v w ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    rw [axis_own]
    exact (flip_invol v _).symm⟩
  loopless := ⟨by
    rintro v ⟨k,h⟩
    exact flip_ne_self v _ h.symm⟩

theorem graph_le (hd : 2*d ≤ n) : graph hd ≤ hypercube n := by
  rintro v w ⟨k,h⟩
  exact hypercube_adj_iff_exists_flip.mpr ⟨_,h⟩

theorem graph_adj (hd : 2*d ≤ n) (v : Cube n) (i : Fin n) :
    (graph hd).Adj v (flip v i) ↔ ∃ k : Fin d, i = axis hd v k := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,?_⟩
    by_contra hne
    exact flip_ne_flip v hne h
  · rintro ⟨k,rfl⟩
    exact ⟨k,rfl⟩

theorem graph_square_free (hd : 2*d ≤ n) : ¬ cycleGraph 4 ⊑ graph hd := by
  apply MathFleet.W33.CubeBridge.c4_free_of_no_square _ (graph_le hd)
  rintro v i j hij ⟨hi, _, hfar, hj⟩
  have hroot : (graph hd).Adj v (flip v j) := by first | exact hj | exact hj.symm
  obtain ⟨k,hk⟩ := (graph_adj hd v i).mp hi
  obtain ⟨l,hl⟩ := (graph_adj hd v j).mp hroot
  have hother : j.val / 2 ≠ k.val := by
    rw [hl, axis_pair]
    intro h
    have hsame : l = k := Fin.ext h
    subst l
    exact hij (hk.trans hl.symm)
  have hop : (graph hd).Adj (flip v j) (flip (flip v j) i) := by
    have hcomm : flip (flip v i) j = flip (flip v j) i := flip_comm v hij
    rw [← hcomm]
    exact hfar.symm
  obtain ⟨k',hk'⟩ := (graph_adj hd (flip v j) i).mp hop
  have he : k = k' := by
    apply Fin.ext
    calc
      k.val = (axis hd v k).val / 2 := (axis_pair _ _ _).symm
      _ = i.val / 2 := by rw [← hk]
      _ = (axis hd (flip v j) k').val / 2 := by rw [← hk']
      _ = k'.val := axis_pair _ _ _
  subst k'
  have hvals := congrArg Fin.val (hk'.symm.trans hk)
  change 2*k.val + selector (flip v j) k = 2*k.val + selector v k at hvals
  exact selector_outside v k j hother (Nat.add_left_cancel hvals)

theorem graph_degree (hd : 2*d ≤ n) (v : Cube n) : (graph hd).degree v = d := by
  classical
  let f : Fin d ↪ Cube n :=
    ⟨fun k => flip v (axis hd v k), by
      intro k l he
      have ha : axis hd v k = axis hd v l := by
        by_contra hne
        exact flip_ne_flip v hne he
      apply Fin.ext
      simpa only [axis_pair] using congrArg (fun j : Fin n => j.val / 2) ha⟩
  have hn : (graph hd).neighborFinset v = Finset.univ.map f := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
    constructor
    · rintro ⟨k,h⟩
      exact ⟨k, Finset.mem_univ _, h.symm⟩
    · rintro ⟨k, _, h⟩
      exact ⟨k, h.symm⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn]
  simp

theorem exists_regular (n d : ℕ) (hd : 2*d ≤ n) :
    ∃ H : SimpleGraph (Fin n → Bool), H ≤ hypercube n ∧
      (¬ cycleGraph 4 ⊑ H) ∧ ∀ v, H.degree v = d :=
  ⟨graph hd, graph_le hd, graph_square_free hd, graph_degree hd⟩

#print axioms exists_regular
end MathFleet.W58.RegularPairs
