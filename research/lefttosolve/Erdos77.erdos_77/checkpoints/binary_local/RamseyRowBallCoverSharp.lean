import RamseyRowBallCriticalLoss
import RamseyRowBallSharp

namespace Erdos77RowBalls.CoverExample

abbrev Rows (p : ℕ) := Bool ⊕ Fin p
abbrev Vertex (p : ℕ) := Rows p × Fin (p+2)

def component {p : ℕ} : Rows p → Option (Fin p)
  | .inl _ => none
  | .inr i => some i

/-- An (p+2)-by-(p+2) array. The first two rows form one complete
multipartite component with column parts of size two. Every other row
is a separate red clique. -/
def graph (p : ℕ) : SimpleGraph (Vertex p) where
  Adj x y := component x.1=component y.1 ∧ x.2≠y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

theorem covers_and_avoids (p : ℕ) :
    (graph p).CliqueFree (p+3) ∧ (graph p)ᶜ.CliqueFree (p+3) ∧
      ∀v : Vertex p,(∃P : Finset (Vertex p),v∈P ∧ (graph p).IsNClique (p+2) P) ∧
        (∃Q : Finset (Vertex p),v∈Q ∧ (graph p)ᶜ.IsNClique (p+2) Q) := by
  classical
  have rowSize : Fintype.card (Rows p)=p+2 := by
    change Fintype.card (Bool⊕Fin p)=_
    simp [Nat.add_comm]
  have red := Erdos77RowBalls.Sharp.cap_of_coloring (graph p) Prod.snd (fun _ _ h => h.2)
  have blue := Erdos77RowBalls.Sharp.cap_of_coloring (graph p)ᶜ Prod.fst (by
    intro x y edge eqn
    apply edge.2
    exact ⟨congrArg component eqn,fun col => edge.1 (Prod.ext eqn col)⟩)
  rw [Fintype.card_fin] at red
  rw [rowSize] at blue
  refine ⟨red,blue,?_⟩
  intro v
  let row : Fin (p+2) ↪ Vertex p := ⟨fun i => (v.1,i),fun _ _ eqn => congrArg Prod.snd eqn⟩
  let col : Rows p ↪ Vertex p := ⟨fun j => (j,v.2),fun _ _ eqn => congrArg Prod.fst eqn⟩
  constructor
  · refine ⟨Finset.univ.map row,Finset.mem_map.mpr ⟨v.2,Finset.mem_univ _,rfl⟩,?_,?_⟩
    · intro x hx y hy ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨rfl,fun h => ne (congrArg row h)⟩
    · rw [Finset.card_map,Finset.card_univ,Fintype.card_fin]
  · refine ⟨Finset.univ.map col,Finset.mem_map.mpr ⟨v.1,Finset.mem_univ _,rfl⟩,?_,?_⟩
    · intro x hx y hy ne
      obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hy
      exact ⟨ne,fun h => h.2 rfl⟩
    · rw [Finset.card_map,Finset.card_univ,rowSize]

private def twin {p : ℕ} (b : Bool) (i : Fin (p+2)) : Vertex p := (.inl (!b),i)

theorem two_rows_close {p : ℕ} (b c : Bool) (i j : Fin (p+2)) :
    externalDistance (graph p) (.inl b,i) (.inl c,j)≤2 := by
  classical
  rw [←mismatch_count]
  have inside : mismatches (graph p) (.inl b,i) (.inl c,j)
      ⊆{twin b i,twin c j} := by
    intro x h
    obtain ⟨notA,notB,rel⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨s,z⟩ := x
    cases s with
    | inr s =>
      exfalso
      apply rel
      simp [graph,component]
    | inl r =>
      by_cases zi : z=i
      · subst z
        have no : r≠b := fun eqn => notA (eqn ▸ rfl)
        have opp : r=(!b) := by cases r <;> cases b <;> simp_all
        apply Finset.mem_insert.mpr
        exact Or.inl (congrArg (fun h : Bool => ((Sum.inl h,i) : Vertex p)) opp)
      by_cases zj : z=j
      · subst z
        have no : r≠c := fun eqn => notB (eqn ▸ rfl)
        have opp : r=(!c) := by cases r <;> cases c <;> simp_all
        apply Finset.mem_insert.mpr
        exact Or.inr (Finset.mem_singleton.mpr (congrArg (fun h : Bool => ((Sum.inl h,j) : Vertex p)) opp))
      · exfalso
        apply rel
        simp [graph,component,Ne.symm zi,Ne.symm zj]
  exact (Finset.card_le_card inside).trans (by
    simpa only [Finset.card_singleton] using Finset.card_insert_le (twin b i) ({twin c j} : Finset _))

/-- The covered-graph bound mD+1 at D=2 is attained for every m≥3,
even when both maximum clique covers are present at every single vertex. -/
theorem covered_bound_attained (p : ℕ) (large : 2≤p) (b : Bool) (i : Fin (p+2)) :
    (puncturedBall (graph p) (.inl b,i) 2).card=2*(p+1)+1 := by
  classical
  let v : Vertex p := (.inl b,i)
  obtain ⟨red,blue,cover⟩ := covers_and_avoids p
  obtain ⟨rc,bc⟩ := cover v
  have upper := covered_ball_linear_loss (graph p) v 2 (m:=p+1) (by omega) (by decide) red blue rc bc
  let em : (Bool × Fin (p+2)) ↪ Vertex p :=
    ⟨fun z => (.inl z.1,z.2),fun x y eqn => Prod.ext (Sum.inl.inj (congrArg Prod.fst eqn)) (congrArg Prod.snd eqn)⟩
  let S := Finset.univ.map em
  have member : v∈S := Finset.mem_map.mpr ⟨(b,i),Finset.mem_univ _,rfl⟩
  have include : S.erase v ⊆ puncturedBall (graph p) v 2 := by
    intro z hz
    obtain ⟨ne,inside⟩ := Finset.mem_erase.mp hz
    obtain ⟨⟨c,j⟩,_,rfl⟩ := Finset.mem_map.mp inside
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,two_rows_close b c i j⟩
  have lower := Finset.card_le_card include
  rw [Finset.card_erase_of_mem member,show S.card=2*(p+2) by simp [S]] at lower
  change (puncturedBall (graph p) v 2).card=2*(p+1)+1
  omega

end Erdos77RowBalls.CoverExample

#print axioms Erdos77RowBalls.CoverExample.covers_and_avoids
#print axioms Erdos77RowBalls.CoverExample.two_rows_close
#print axioms Erdos77RowBalls.CoverExample.covered_bound_attained
