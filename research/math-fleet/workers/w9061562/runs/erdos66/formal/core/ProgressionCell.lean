import Init

/-! Degree control for the residue-class cells used by a block of an arithmetic
progression. A cell contains the numbers `a + d * (i * B + s)` with `s < B`.
All results include boundary cells, since restricting a cell can only remove hits. -/
namespace Erdos66.ProgressionCell

/-- A pair of cells meets one of the first `B` targets of the progression
starting at `n` with stride `d`. The two cell residues are `a` and `b`. -/
structure Hit (n d B a b i j : Nat) : Prop where
  exists_offsets : ∃ s t k : Nat, s < B ∧ t < B ∧ k < B ∧
    a + d * (i * B + s) + (b + d * (j * B + t)) = n + d * k

/-- Two hits involving the same left residue determine the same right residue
when the right residues are represented in the half-open interval `[0,d)`. -/
theorem partner_residue_unique {n d B a b b' i j i' j' : Nat}
    (hb : b < d) (hb' : b' < d)
    (h : Hit n d B a b i j) (h' : Hit n d B a b' i' j') : b = b' := by
  obtain ⟨s,t,k,_,_,_,hs⟩ := h.exists_offsets
  obtain ⟨s',t',k',_,_,_,hs'⟩ := h'.exists_offsets
  have e : b + d * ((i * B + s) + (j * B + t) + k') =
      b' + d * ((i' * B + s') + (j' * B + t') + k) := by
    simp only [Nat.mul_add] at hs hs' ⊢
    omega
  have em := congrArg (fun x => x % d) e
  simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb,
    Nat.mod_eq_of_lt hb'] using em

private theorem width_bound {B i j i' j' s t k s' t' k' : Nat}
    (hs' : s' < B) (ht' : t' < B) (hk : k < B)
    (e : i * B + s + (j * B + t) + k' =
      i' * B + s' + (j' * B + t') + k) : i + j ≤ i' + j' + 2 := by
  apply Classical.byContradiction
  intro hn
  have scaled : i' * B + j' * B + B + B + B ≤ i * B + j * B := by
    calc
      _ = (i' + j' + 1 + 1 + 1) * B := by simp only [Nat.add_mul, Nat.one_mul]
      _ ≤ (i + j) * B := Nat.mul_le_mul_right B (by omega)
      _ = _ := Nat.add_mul i j B
  omega

/-- For fixed residues the sums of the two cell indices have diameter at most
two. Thus all feasible sums lie among three consecutive integers. -/
theorem cell_sum_range {n d B a b i j i' j' : Nat} (hd : 0 < d)
    (h : Hit n d B a b i j) (h' : Hit n d B a b i' j') :
    i + j ≤ i' + j' + 2 ∧ i' + j' ≤ i + j + 2 := by
  obtain ⟨s,t,k,hs,ht,hk,eq⟩ := h.exists_offsets
  obtain ⟨s',t',k',hs',ht',hk',eq'⟩ := h'.exists_offsets
  have scaled : d * ((i * B + s) + (j * B + t) + k') =
      d * ((i' * B + s') + (j' * B + t') + k) := by
    simp only [Nat.mul_add] at eq eq' ⊢
    omega
  have e := Nat.eq_of_mul_eq_mul_left hd scaled
  exact ⟨width_bound hs' ht' hk e, width_bound hs ht hk' e.symm⟩

/-- For a fixed left cell, every partner has the same residue and the partner
indices have diameter at most two. This is the degree-three bound. -/
theorem partner_range {n d B a b b' i j j' : Nat}
    (hb : b < d) (hb' : b' < d)
    (h : Hit n d B a b i j) (h' : Hit n d B a b' i j') :
    b = b' ∧ j ≤ j' + 2 ∧ j' ≤ j + 2 := by
  have e := partner_residue_unique hb hb' h h'
  subst b'
  have hr := cell_sum_range (by omega) h h'
  omega

#print axioms partner_residue_unique
#print axioms cell_sum_range
#print axioms partner_range

end Erdos66.ProgressionCell
