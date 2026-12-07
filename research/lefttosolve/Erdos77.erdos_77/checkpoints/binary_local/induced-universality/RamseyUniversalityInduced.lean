prelude
import RamseyUniversalityGreedy
import Init.Data.List.Nat.TakeDrop

namespace Erdos77Universality

/-- Split a list without repetition into h marked disjoint buckets of size b. -/
theorem make_parts {V : Type} (h b : Nat) (T : List V) (uniq : T.Nodup) (len : h*b≤T.length) :
    ∃ P : Fin h → List V, Parts P T ∧ ∀ i, b≤(P i).length := by
  induction h generalizing T with
  | zero => exact ⟨Fin.elim0,⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
  | succ h ih =>
    rw [Nat.succ_mul] at len
    let A := T.take b
    let B := T.drop b
    have a : A.Sublist T := List.take_sublist _ _
    have u : B.Sublist T := List.drop_sublist _ _
    have apart : ∀ x∈A, ∀ y∈B, x≠y := by
      have comb : (A++B).Nodup := by simpa only [A,B,List.take_append_drop] using uniq
      exact (List.pairwise_append.mp comb).2.2
    obtain ⟨P,parts,sz⟩ := ih B (u.nodup uniq) (by simp [B]; omega)
    let Q : Fin (h+1) → List V := Fin.cases A P
    refine ⟨Q,⟨Fin.cases (a.nodup uniq) parts.nodup,?_,?_⟩,?_⟩
    · exact Fin.cases a.subset (fun i _ hx => u.subset (parts.inside i hx))
    · intro i j
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => intro hn; exact False.elim (hn rfl)
        | succ j =>
          intro _ x hx y hy
          exact apart x hx y (parts.inside j hy)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          intro _ x hx y hy
          exact Ne.symm (apart y hy x (parts.inside i hx))
        | succ j =>
          intro hn
          exact parts.separate i j (fun eq => hn (congrArg Fin.succ eq))
    · exact Fin.cases (by change b≤(T.take b).length; rw [List.length_take_of_le (by omega)]; exact Nat.le_refl _) sz

/-- A labelled induced copy in S. Every pair of distinct vertices is
constrained in its unique increasing order. -/
def Induced {V : Type} {h : Nat} (R : V → V → Bool) (H : Fin h → Fin h → Bool) (S : List V) :=
  ∃ e : Fin h → V, (∀ i j, i≠j → e i≠e j) ∧ (∀ i, e i∈S) ∧
    ∀ i j, i.val<j.val → R (e i) (e j)=H i j

/-- An H-free host satisfies the clique-product splitting hypothesis on
every subset at scale K=h*C^h. -/
theorem splits_of_no_induced {V : Type} {h : Nat} (R : V → V → Bool) (H : Fin h → Fin h → Bool)
    (k C : Nat) (cpos : 0<C) (slack : k+1≤C) (width : h≤C) (S : List V)
    (absent : ¬Induced R H S) : Splits R k (h*C^h) S := by
  intro T uniq sub m mpos large
  obtain ⟨P,parts,sizes⟩ := make_parts h (C^h*m) T uniq (by simpa only [Nat.mul_assoc] using large)
  rcases embed_or_fork R k C m cpos slack mpos h H P T parts width sizes with emb|fork
  · obtain ⟨e,hm,hc⟩ := emb
    exact False.elim (absent ⟨e,fun i j ne => parts.separate i j ne _ (hm i) _ (hm j),
      fun i => sub (parts.inside i (hm i)),hc⟩)
  · exact fork

/-- Explicit finite induced universality. Every prescribed h-vertex pattern
occurs as an actual induced copy once the two monochromatic size caps and
the displayed inequalities hold. -/
theorem induced {V : Type} {h : Nat} (R : V → V → Bool) (H : Fin h → Fin h → Bool)
    (k C d : Nat) (hpos : 0<h) (cpos : 0<C) (slack : k+1≤C) (width : h≤C)
    (S : List V) (uniq : S.Nodup) (cap : ∀ c L, Mono R c S L → L.length≤k)
    (large : (h*C^h)^d≤S.length) (gap : k*k<2^d) : Induced R H S := by
  apply Classical.byContradiction
  intro no
  exact forbidden_splits R k (h*C^h) (Nat.mul_pos hpos (Nat.pow_pos cpos)) S uniq cap d
    large gap (splits_of_no_induced R H k C cpos slack width S no)

end Erdos77Universality
#print axioms Erdos77Universality.make_parts
#print axioms Erdos77Universality.splits_of_no_induced
#print axioms Erdos77Universality.induced
