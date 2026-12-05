import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.CircumcenterPeeling

open Finset
open scoped Classical

/-- Witnesses of an erased point may use earlier erased points but never that
point itself or a later point in the reconstruction list. -/
def Ordered {α : Type*} [DecidableEq α] (w : α → Finset α) : List α → Prop
  | [] => True
  | x::l => x∉w x ∧ (∀ y ∈ l, y∉w x) ∧ Ordered w l

/-- Protecting at most three witnesses at each erasure gives a reconstruction
order containing at least a quarter of any collection of dependent sites. -/
theorem select {α : Type*} [DecidableEq α] (T : Finset α) (w : α → Finset α)
    (small : ∀ x ∈ T, (w x).card ≤ 3) (outside : ∀ x ∈ T, x∉w x) :
    ∃ l : List α, l.Nodup ∧ (∀ y∈l, y∈T) ∧ T.card ≤ 4*l.length ∧ Ordered w l := by
  classical
  suffices general : ∀ n : ℕ, ∀ U : Finset α, U.card=n → U⊆T →
      ∃ l : List α, l.Nodup ∧ (∀ y∈l, y∈U) ∧ U.card ≤ 4*l.length ∧ Ordered w l from
    general T.card T rfl (fun _ h => h)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U size sub
    rcases U.eq_empty_or_nonempty with empty|nonempty
    · subst U
      exact ⟨[],by simp,by simp,by simp,trivial⟩
    obtain ⟨x,xU⟩ := nonempty
    let V := (U.erase x) \ w x
    have smaller : V.card < n := by
      have c : V.card ≤ (U.erase x).card := card_le_card sdiff_subset
      rw [card_erase_of_mem xU] at c
      have pos : 0 < U.card := card_pos.mpr ⟨x,xU⟩
      omega
    have subV : V ⊆ U := fun y hy => (mem_erase.mp (mem_sdiff.mp hy).1).2
    obtain ⟨l,nd,contained,cost,ordered⟩ := ih V.card smaller V rfl (subV.trans sub)
    have next (y : α) (hy : y∈l) : y∈U.erase x ∧ y∉w x := mem_sdiff.mp (contained y hy)
    have cover : U ⊆ insert x (w x ∪ V) := by
      intro y hU
      by_cases eq : y=x
      · exact mem_insert.mpr (Or.inl eq)
      · by_cases hit : y∈w x
        · exact mem_insert_of_mem (mem_union_left _ hit)
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,hU⟩,hit⟩))
    have budget := (card_le_card cover).trans (card_insert_le _ _)
    have sides := card_union_le (w x) V
    have three := small x (sub xU)
    refine ⟨x::l,List.nodup_cons.mpr ⟨?_,nd⟩,?_,?_,outside x (sub xU),?_,ordered⟩
    · intro hx
      exact (mem_erase.mp (next x hx).1).1 rfl
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|tail
      · exact xU
      · exact subV (contained y tail)
    · simp only [List.length_cons]
      omega
    · exact fun y hy => (next y hy).2

/-- Any set closed under the stated reconstruction rules and containing the
unselected sites contains the full configuration. -/
theorem recover {α : Type*} [DecidableEq α] (A : Finset α) (w : α → Finset α)
    (l : List α) (order : Ordered w l) (Z : Set α)
    (seed : ∀ y∈A, y∉l → y∈Z)
    (rule : ∀ x∈l, w x ⊆ A ∧ ((∀ y∈w x, y∈Z) → x∈Z)) : ∀ y∈A, y∈Z := by
  induction l with
  | nil => exact fun y hy => seed y hy (by simp)
  | cons x l ih =>
    obtain ⟨self,others,tail⟩ := order
    have first := rule x (List.mem_cons_self _ _)
    have xZ : x∈Z := first.2 (by
      intro y hy
      apply seed y (first.1 hy)
      intro hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact self hy
      · exact others y later hy)
    apply ih tail
    · intro y hy out
      by_cases same : y=x
      · simpa only [same] using xZ
      · exact seed y hy (fun h => (List.mem_cons.mp h).elim same out)
    · exact fun y hy => rule y (List.mem_cons_of_mem _ hy)

end Erdos132.CircumcenterPeeling
#print axioms Erdos132.CircumcenterPeeling.select
#print axioms Erdos132.CircumcenterPeeling.recover
