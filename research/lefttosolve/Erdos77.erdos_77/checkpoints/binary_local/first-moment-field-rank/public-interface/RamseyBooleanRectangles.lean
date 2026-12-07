module
public import RamseyBooleanDiagonal
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Erdos77BinaryDiagonal

/-- A cover of a diagonal by monochromatic rectangles has at least one
rectangle per k−1 covered vertices in a graph avoiding both k-cliques. -/
theorem rectangle_trace_bound {V I : Type} [Fintype I] {k : ℕ}
    (G : SimpleGraph V) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (S : Finset V) (A B : I → Finset V) (shade : I → Bool)
    (cover : ∀ x∈S, ∃ i, x∈A i ∧ x∈B i)
    (mono : ∀ i x∈A i, ∀ y∈B i, x≠y → (G.Adj x y ↔ shade i=true)) :
    S.card ≤ Fintype.card I*(k-1) := by
  classical
  let U (i : I) := A i ∩ B i
  have cap (i : I) : (U i).card≤k-1 := by
    by_contra contrary
    have large : k≤(U i).card := by omega
    cases col : shade i with
    | false =>
      apply (blue.mono large) (U i)
      refine ⟨?_,rfl⟩
      intro x hx y hy ne
      refine ⟨ne,?_⟩
      intro adj
      have impossible := (mono i x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).2 ne).1 adj
      rw [col] at impossible
      contradiction
    | true =>
      apply (red.mono large) (U i)
      refine ⟨?_,rfl⟩
      intro x hx y hy ne
      exact (mono i x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).2 ne).2 col
  have incl : S ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨i,ha,hb⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_inter.mpr ⟨ha,hb⟩⟩
  calc
    S.card ≤ (Finset.univ.biUnion U).card := Finset.card_le_card incl
    _ ≤ ∑ i, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : I, (k-1) := Finset.sum_le_sum (fun i _ => cap i)
    _ = _ := by simp

/-- A rank-r fit with arbitrary field-valued diagonal needs many
monochromatic rectangles to cover the diagonal of its Boolean part. -/
theorem fit_order_from_rectangles {V I K : Type} [Fintype V] [Fintype I] [Field K]
    {k : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (M : Matrix V V K) (fit : ∀ x y,x≠y → M x y=if G.Adj x y then 1 else 0)
    (A B : I → Finset V) (shade : I → Bool)
    (cover : ∀ x, (M x x=0 ∨ M x x=1) → ∃ i, x∈A i ∧ x∈B i)
    (mono : ∀ i x∈A i, ∀ y∈B i, x≠y → M x y=if shade i then 1 else 0) :
    Fintype.card V ≤ M.rank*(M.rank+1)+Fintype.card I*(k-1) := by
  classical
  let bad (x : V) := M x x≠0 ∧ M x x≠1
  have exc := exceptional_diagonal M (fun x y h => by
    rw [fit x y h]
    by_cases adj : G.Adj x y <;> simp [adj])
  have exc' : (Finset.univ.filter bad).card≤M.rank*(M.rank+1) := by
    simpa only [Fintype.card_subtype,bad] using exc
  have good := rectangle_trace_bound G red blue (Finset.univ.filter (fun x => ¬bad x)) A B shade
    (fun x hx => cover x (by
      have h := (Finset.mem_filter.mp hx).2
      by_cases z : M x x=0
      · exact Or.inl z
      · exact Or.inr (Classical.not_not.mp (fun o => h ⟨z,o⟩))))
    (fun i x hx y hy ne => by
      have v := (fit x y ne).symm.trans (mono i x hx y hy ne)
      cases c : shade i <;> by_cases a : G.Adj x y <;> simp_all)
  have partition := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V)) bad
  rw [Finset.card_univ] at partition
  omega

end Erdos77BinaryDiagonal

#print axioms Erdos77BinaryDiagonal.rectangle_trace_bound
#print axioms Erdos77BinaryDiagonal.fit_order_from_rectangles
