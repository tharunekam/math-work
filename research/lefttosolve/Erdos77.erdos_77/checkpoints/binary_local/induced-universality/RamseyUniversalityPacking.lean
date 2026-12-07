prelude
import RamseyUniversalityInduced
import Init.Data.List.OfFn
import Init.Data.List.Perm

namespace Erdos77Universality

private theorem split_count {V : Type} (p : V → Bool) (B : List V) :
    (B.filter p).length+(B.filter (fun y => !(p y))).length=B.length := by
  induction B with
  | nil => rfl
  | cons a B ih => cases h:p a <;> simp [List.filter,h] <;> omega

/-- Removing the image of an h-vertex copy loses at most h host vertices. -/
theorem remove_copy {V : Type} {h : Nat} (e : Fin h → V) (S : List V) (uniq : S.Nodup) :
    ∃ T : List V, T.Sublist S ∧ S.length≤T.length+h ∧ ∀ i, e i∉T := by
  classical
  let A := List.ofFn e
  let p (x : V) := decide (x∈A)
  let D := S.filter p
  let T := S.filter (fun x => !(p x))
  have sub : D.Sublist S := List.filter_sublist
  have lost : D.length≤h := by
    have inc : D⊆A := fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
    simpa only [A,List.length_ofFn] using (sub.nodup uniq).length_le_of_subset inc
  have eq : D.length+T.length=S.length := split_count p S
  refine ⟨T,List.filter_sublist,by omega,?_⟩
  intro i hi
  have a : e i∈A := List.mem_ofFn.mpr ⟨i,rfl⟩
  have bad := (List.mem_filter.mp hi).2
  simp [p,a] at bad

/-- A single k-clique-capped host contains q pairwise vertex-disjoint prescribed
induced patterns. Each of the q patterns can be chosen independently. -/
theorem disjoint_patterns {V : Type} {h : Nat} (R : V → V → Bool) (k C d : Nat)
    (hpos : 0<h) (cpos : 0<C) (slack : k+1≤C) (width : h≤C) (gap : k*k<2^d)
    (q : Nat) (H : Fin q → Fin h → Fin h → Bool) (S : List V) (uniq : S.Nodup)
    (cap : ∀ c L, Mono R c S L → L.length≤k) (sz : (h*C^h)^d+h*(q-1)≤S.length) :
    ∃ e : Fin q → Fin h → V,
      (∀ j i, e j i∈S) ∧
      (∀ j i l, i≠l → e j i≠e j l) ∧
      (∀ j l, j≠l → ∀ u v, e j u≠e l v) ∧
      ∀ j u v, u.val<v.val → R (e j u) (e j v)=H j u v := by
  induction q generalizing S with
  | zero => exact ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩
  | succ q ih =>
    obtain ⟨a,ai,am,ac⟩ := induced R (H 0) k C d hpos cpos slack width S uniq cap
      (Nat.le_trans (Nat.le_add_right _ _) sz) gap
    by_cases empty : q=0
    · subst q
      exact ⟨fun _ => a,fun _ => am,fun _ => ai,fun i j ne => False.elim (ne (Fin.ext (by omega))),
        fun j => by have eq : j=0 := Fin.ext (by omega); subst j; exact ac⟩
    obtain ⟨T,sub,lost,none⟩ := remove_copy a S uniq
    have capT (c L) (cl : Mono R c T L) : L.length≤k :=
      cap c L ⟨cl.distinct,fun _ h => sub.subset (cl.supported h),cl.pairs⟩
    have len : (h*C^h)^d+h*(q-1)≤T.length := by
      have eq : q=(q-1)+1 := by omega
      simp only [Nat.add_sub_cancel] at sz
      have eqmul : h*q=h*(q-1)+h := by conv => lhs; rw [eq,Nat.mul_add,Nat.mul_one]
      omega
    obtain ⟨b,bm,bi,bd,bc⟩ := ih (fun j => H j.succ) T (sub.nodup uniq) capT len
    let e : Fin (q+1) → Fin h → V := Fin.cases a b
    refine ⟨e,Fin.cases am (fun j i => sub.subset (bm j i)),Fin.cases ai bi,?_,Fin.cases ac bc⟩
    intro j l
    induction j using Fin.cases with
    | zero =>
      induction l using Fin.cases with
      | zero => intro ne; exact False.elim (ne rfl)
      | succ l =>
        intro _ u v eq
        change a u=b l v at eq
        exact none u (eq.symm ▸ bm l v)
    | succ j =>
      induction l using Fin.cases with
      | zero =>
        intro _ u v eq
        change b j u=a v at eq
        exact none v (eq ▸ bm j u)
      | succ l =>
        intro ne
        exact bd j l (fun eq => ne (congrArg Fin.succ eq))

end Erdos77Universality
#print axioms Erdos77Universality.remove_copy
#print axioms Erdos77Universality.disjoint_patterns
