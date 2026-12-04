/- SPDX-License-Identifier: Apache-2.0 -/
import W19StableTreeFilters
import W19FairPruning
import W19PersistentOrdinalTree

namespace W19TreeFilterSeparation
open W19PrefixTree W19StableTreeFilters W19PersistentOrdinalTree W19FairPruning Set Filter
universe u
variable {V : Type u}
noncomputable section

abbrev Below (p q : Node V) := Reaches p branch child q
abbrev filterAt (base : V) (p : Node V) := label base p.1 p.2

def Separate [LT V] (F D : Ultrafilter V) : Prop :=
  ∃ A∈F,∃ B∈D, (∀ a∈A,∀ b∈B,a<b) ∨ (∀ a∈A,∀ b∈B,b<a)

private theorem flip [LT V] {F D : Ultrafilter V} (h : Separate F D) : Separate D F := by
  obtain ⟨A,fa,B,db,lt|gt⟩ := h
  · exact ⟨B,db,A,fa,Or.inr (fun b hb a ha=>lt a ha b hb)⟩
  · exact ⟨B,db,A,fa,Or.inl (fun b hb a ha=>gt a ha b hb)⟩

private theorem first {p q : Node V} (h : Below p q) :
    q=p ∨ ∃ i,branch p ∧ Below (child p i) q := by
  induction h with
  | rootMem => exact Or.inl rfl
  | @next v h active n ih =>
    rcases ih with eq|⟨i,hp,rest⟩
    · subst v
      exact Or.inr ⟨n,active,.rootMem⟩
    · exact Or.inr ⟨i,hp,.next rest active n⟩

private theorem subrange {p q : Node V} (h : Below p q) : range q.2⊆range p.2 := by
  induction h with
  | rootMem => exact Subset.rfl
  | @next v h active n ih =>
    apply Subset.trans _ ih
    rcases v with ⟨t,j⟩
    cases t with
    | empty => exact active.elim
    | leaf => exact active.elim
    | node f => rintro _ ⟨y,rfl⟩; exact ⟨toLex ⟨n,y⟩,rfl⟩

private theorem descNE {p q : Node V} (h : Below p q) (hp : NoEmpty p.1) : NoEmpty q.1 := by
  induction h with
  | rootMem => exact hp
  | @next v h active n prev =>
    rcases v with ⟨t,j⟩
    cases t with
    | empty => exact active.elim
    | leaf => exact active.elim
    | node f => exact prev n

theorem range_mem (base : V) (t : Tree) (j : Leaf t→V) (hne : NoEmpty t) : range j ∈ label base t j := by
  induction t with
  | empty => exact hne.elim
  | leaf => exact ⟨PUnit.unit,rfl⟩
  | node f ih =>
    change range j∈Filter.bind (hyperfilter ℕ : Filter ℕ) _
    rw [Filter.mem_bind']
    exact Filter.Eventually.of_forall (fun n =>
      Filter.mem_of_superset (ih n (fun x=>j (toLex ⟨n,x⟩)) (hne n)) (by
        rintro _ ⟨x,rfl⟩;exact ⟨toLex ⟨n,x⟩,rfl⟩))

private def kid (f : ℕ→Tree) (j : Leaf (.node f)→V) (i : ℕ) : Leaf (f i)→V :=
  fun x=>j (toLex ⟨i,x⟩)

private theorem kid_mem (base : V) (f : ℕ→Tree) (j : Leaf (.node f)→V) (nf : NoEmpty (.node f))
    {i : ℕ} {q : Node V} (hq : Below (child ⟨.node f,j⟩ i) q) : range (kid f j i)∈filterAt base q :=
  Filter.mem_of_superset (range_mem base q.1 q.2 (descNE hq (nf i))) (subrange hq)

private theorem kid_lt [Preorder V] (f : ℕ→Tree) (j : Leaf (.node f)→V) (mono : StrictMono j)
    {i k : ℕ} (lt : i<k) {a b : V} (ha : a∈range (kid f j i)) (hb : b∈range (kid f j k)) : a<b := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  apply mono
  exact Sigma.Lex.lt_def.mpr (Or.inl lt)

private theorem root_kid [Preorder V] (base : V) (f : ℕ→Tree) (j : Leaf (.node f)→V)
    (mono : StrictMono j) (nf : NoEmpty (.node f)) (i : ℕ)
    {q : Node V} (hq : Below (child ⟨.node f,j⟩ i) q) :
    Separate (label base (.node f) j) (filterAt base q) := by
  let A := {v : V | ∃ k>i,v∈range (kid f j k)}
  have high : A∈label base (.node f) j := by
    change A∈Filter.bind (hyperfilter ℕ : Filter ℕ) _
    rw [Filter.mem_bind']
    have late : ∀ᶠ k in (hyperfilter ℕ : Filter ℕ),i<k := Nat.hyperfilter_le_atTop (eventually_gt_atTop i)
    exact late.mono (fun k hk => Filter.mem_of_superset (range_mem base (f k) (kid f j k) (nf k))
      (fun _ hv=>⟨k,hk,hv⟩))
  refine ⟨A,high,_,kid_mem base f j nf hq,Or.inr ?_⟩
  rintro a ⟨k,hk,ha⟩ b hb
  exact kid_lt f j mono hk hb ha

/-- All genuinely distinct reachable nodes in an ordered, nonempty presentation have
separated filter-large supports, also if one is an ancestor of the other. -/
theorem separates [Preorder V] (base : V) (t : Tree) (j : Leaf t→V) (mono : StrictMono j)
    (nt : NoEmpty t) {p q : Node V} (rp : Below ⟨t,j⟩ p) (rq : Below ⟨t,j⟩ q) (ne : p≠q) :
    Separate (filterAt base p) (filterAt base q) := by
  induction t generalizing p q with
  | empty => exact nt.elim
  | leaf =>
    rcases first rp with eq|⟨_,h,_⟩
    · rcases first rq with eq'|⟨_,h,_⟩
      · exact (ne (eq.trans eq'.symm)).elim
      · exact h.elim
    · exact h.elim
  | node f ih =>
    rcases first rp with ep|⟨i,_,hp⟩
    · subst p
      rcases first rq with eq|⟨k,_,hq⟩
      · exact (ne eq.symm).elim
      · exact root_kid base f j mono nt k hq
    · rcases first rq with eq|⟨k,_,hq⟩
      · subst q
        exact flip (root_kid base f j mono nt i hp)
      · rcases lt_trichotomy i k with lt|eq|gt
        · exact ⟨_,kid_mem base f j nt hp,_,kid_mem base f j nt hq,
            Or.inl (fun _ ha _ hb => kid_lt f j mono lt ha hb)⟩
        · subst k
          exact ih i (kid f j i) (fun x y h=>mono (Sigma.Lex.right _ _ h)) (nt i) hp hq ne
        · exact ⟨_,kid_mem base f j nt hp,_,kid_mem base f j nt hq,
            Or.inr (fun _ ha _ hb => kid_lt f j mono gt hb ha)⟩

end
end W19TreeFilterSeparation
