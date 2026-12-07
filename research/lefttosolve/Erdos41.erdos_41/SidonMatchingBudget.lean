module
prelude
public import SidonSignedMatches
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace Erdos41.SidonMatchingBudget
open SidonSignedMatches
open scoped BigOperators

private theorem filter_sum {α : Type} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    (S.filter p).card=∑ x ∈ S,if p x then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s fresh ih =>
    by_cases hit : p a <;> simp [Finset.filter_insert,hit,fresh,ih]

private theorem light {P : Nat → Prop} {target : Int} (sidon : PairUnique P) (S : Finset Row)
    (valid : ∀ r∈S,Valid P target r) (inhabited : S.Nonempty) :
    ∃ r∈S, (S.filter (fun x => Positive r x.c)).card≤1 := by
  classical
  have out (r : Row) : (S.filter (Arc r)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro s hs u hu
    obtain ⟨os,as'⟩ := Finset.mem_filter.mp hs
    obtain ⟨ou,au⟩ := Finset.mem_filter.mp hu
    exact functional sidon (valid _ os) (valid _ ou) as' au
  have total : (∑ r ∈ S,(S.filter (fun x => Positive r x.c)).card)≤S.card := calc
    _ = ∑ r ∈ S,∑ x ∈ S,if Arc x r then 1 else 0 :=
      Finset.sum_congr rfl (fun r _ => filter_sum S (fun x => Arc x r))
    _ = ∑ x ∈ S,∑ r ∈ S,if Arc x r then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ S,(S.filter (Arc x)).card :=
      Finset.sum_congr rfl (fun x _ => (filter_sum S (Arc x)).symm)
    _ ≤ ∑ _x ∈ S,1 := Finset.sum_le_sum (fun x _ => out x)
    _ = S.card := by simp
  by_contra absent
  have each (r : Row) (hr : r∈S) : 2≤(S.filter (fun x => Positive r x.c)).card := by
    by_contra no
    exact absent ⟨r,hr,by omega⟩
  have doubled : S.card*2≤∑ r ∈ S,(S.filter (fun x => Positive r x.c)).card := calc
    _ = ∑ _r ∈ S,(2:Nat) := by simp
    _ ≤ _ := Finset.sum_le_sum each
  have pos := Finset.card_pos.mpr inhabited
  omega

def Independent (M : Finset Row) : Prop :=
  ∀ r∈M,∀ s∈M,r≠s → ∀ v,Site r v → ¬Site s v

/-- Site-disjoint proper signed representations constitute at least one third
of any finite fixed-target family in a genuine ordinary Sidon set. -/
theorem third {P : Nat → Prop} (sidon : PairUnique P) (target : Int) (S : Finset Row)
    (valid : ∀ r∈S,Valid P target r) : ∃ M ⊆ S,Independent M ∧ S.card≤3*M.card := by
  classical
  suffices go : ∀ n : Nat,∀ S : Finset Row,S.card=n → (∀ r∈S,Valid P target r) →
      ∃ M ⊆ S,Independent M ∧ S.card≤3*M.card by
    exact go S.card S rfl valid
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S size old
    rcases S.eq_empty_or_nonempty with empty|inhabited
    · subst S
      exact ⟨∅,by simp,by simp [Independent],by simp⟩
    obtain ⟨r,hr,incoming⟩ := light sidon S old inhabited
    let ins := S.filter (fun x => Positive r x.c)
    let outs := S.filter (Arc r)
    let cut := insert r (ins∪outs)
    have out : outs.card≤1 := by
      apply Finset.card_le_one.mpr
      intro u hu v hv
      obtain ⟨su,au⟩ := Finset.mem_filter.mp hu
      obtain ⟨sv,av⟩ := Finset.mem_filter.mp hv
      exact functional sidon (old _ su) (old _ sv) au av
    have cutoff : cut.card≤3 := by
      have union := Finset.card_union_le ins outs
      have i : ins.card≤1 := incoming
      have a := Finset.card_insert_le r (ins∪outs)
      change (insert r (ins∪outs)).card≤3
      omega
    have self : r∈cut := Finset.mem_insert_self _ _
    have inside : cut⊆S := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|both
      · exact hr
      · rcases Finset.mem_union.mp both with hx|hx
        · exact (Finset.mem_filter.mp hx).1
        · exact (Finset.mem_filter.mp hx).1
    let rest := S \ cut
    have sum : rest.card+cut.card=S.card := Finset.card_sdiff_add_card_eq_card inside
    have pos := Finset.card_pos.mpr (show cut.Nonempty from ⟨r,self⟩)
    have smaller : rest.card<n := by omega
    have restOld : rest⊆S := fun _ hx => (Finset.mem_sdiff.mp hx).1
    obtain ⟨M,ms,ind,bound⟩ := ih rest.card smaller rest rfl (fun _ hx => old _ (restOld hx))
    have outside {x : Row} (hx : x∈M) : x∉cut := (Finset.mem_sdiff.mp (ms hx)).2
    have newSite : r∉M := fun h => outside h self
    have noPair {x : Row} (hx : x∈M) {v : Nat} (rv : Site r v) (xv : Site x v) : False := by
      have ne : r≠x := fun eq => newSite (eq.symm ▸ hx)
      have xold := restOld (ms hx)
      rcases orient sidon (old _ hr) (old _ xold) ne rv xv with one|two
      · exact outside hx (Finset.mem_insert_of_mem (Finset.mem_union.mpr
          (Or.inr (Finset.mem_filter.mpr ⟨xold,one⟩))))
      · exact outside hx (Finset.mem_insert_of_mem (Finset.mem_union.mpr
          (Or.inl (Finset.mem_filter.mpr ⟨xold,two⟩))))
    refine ⟨insert r M,?_,?_,?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|old'
      · exact hr
      · exact restOld (ms old')
    · intro x hx y hy ne v vx vy
      rcases Finset.mem_insert.mp hx with rfl|ox <;> rcases Finset.mem_insert.mp hy with rfl|oy
      · exact ne rfl
      · exact noPair oy vx vy
      · exact noPair ox vy vx
      · exact ind x ox y oy ne v vx vy
    · rw [Finset.card_insert_of_notMem newSite]
      omega

end Erdos41.SidonMatchingBudget
#print axioms Erdos41.SidonMatchingBudget.third
