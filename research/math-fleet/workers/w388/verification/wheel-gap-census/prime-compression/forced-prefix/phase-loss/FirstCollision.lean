import BoundedPhaseLoss
import Mathlib.Data.Fintype.Pigeonhole

/-! Exact transition from one survivor per fresh prime to an improved
completion. A single congruent pair is necessary and sufficient at r+1. -/
namespace WheelPrefix
open WheelAdmissible

def AssignedRows (S R : Finset ℕ) : Prop :=
  ∃ a : ℕ → ℕ, ∀ n ∈ S, ∃ p ∈ R, n ≡ a p [MOD p]

def HasCollision (S R : Finset ℕ) : Prop :=
  ∃ p ∈ R, ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ i ≡ j [MOD p]

theorem one_row_each {S R : Finset ℕ} (enough : S.card ≤ R.card) :
    AssignedRows S R := by
  classical
  obtain ⟨e : S ↪ R⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card R by simpa only [Fintype.card_coe] using enough)
  let a (p : ℕ) := if h : ∃ n : S, (e n).1 = p then h.choose.1 else 0
  refine ⟨a,?_⟩
  intro n hn
  let t : S := ⟨n,hn⟩
  have yes : ∃ v : S, (e v).val = (e t).val := ⟨t,rfl⟩
  have only : yes.choose = t := e.injective (Subtype.ext yes.choose_spec)
  exact ⟨(e t).val,(e t).property,by simpa only [a,dif_pos yes,only] using (Nat.ModEq.rfl : n ≡ n [MOD (e t).val])⟩

theorem first_collision {S R : Finset ℕ} (size : S.card = R.card + 1) :
    AssignedRows S R ↔ HasCollision S R := by
  classical
  constructor
  · rintro ⟨a,assign⟩
    let which (n : S) : R := ⟨(assign n.val n.property).choose,(assign n.val n.property).choose_spec.1⟩
    have spec (n : S) : n.val ≡ a (which n).val [MOD (which n).val] :=
      (assign n.val n.property).choose_spec.2
    obtain ⟨i,j,different,same⟩ := Fintype.exists_ne_map_eq_of_card_lt which
      (show Fintype.card R < Fintype.card S by simp only [Fintype.card_coe]; omega)
    have eq : (which i).val=(which j).val := congrArg Subtype.val same
    have yes := spec i
    rw [eq] at yes
    exact ⟨(which j).val,(which j).property,i.val,i.property,j.val,j.property,
      fun h => different (Subtype.ext h),yes.trans (spec j).symm⟩
  · rintro ⟨p,hp,i,hi,j,hj,ne,congruent⟩
    have hj' : j ∈ S.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
    have small : ((S.erase i).erase j).card ≤ (R.erase p).card := by
      rw [Finset.card_erase_of_mem hj',Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hp]
      omega
    obtain ⟨a,cover⟩ := one_row_each small
    refine ⟨fun q => if q=p then j else a q,?_⟩
    intro n hn
    by_cases at_i : n=i
    · subst n
      exact ⟨p,hp,by simpa only [if_pos rfl] using congruent⟩
    by_cases at_j : n=j
    · subst n
      exact ⟨p,hp,by simpa only [if_pos rfl] using (Nat.ModEq.rfl : j ≡ j [MOD p])⟩
    obtain ⟨q,hq,hit⟩ := cover n (Finset.mem_erase.mpr ⟨at_j,Finset.mem_erase.mpr ⟨at_i,hn⟩⟩)
    have pair := Finset.mem_erase.mp hq
    exact ⟨q,pair.2,by simpa only [if_neg pair.1] using hit⟩

def laterRows (u x : ℕ) : Finset ℕ := (Nat.primesLE x).filter (fun p => u<p)

theorem phase_iff_assigned {u x H : ℕ} (ux : u≤x) (b : ℕ → ℕ) :
    PhaseCover u x H b ↔ AssignedRows (residual b u 0 H) (laterRows u x) := by
  classical
  constructor
  · rintro ⟨a,fixed,cover⟩
    refine ⟨a,?_⟩
    intro n hn
    obtain ⟨positive,upto,missing⟩ := mem_residual.mp hn
    obtain ⟨p,px,prime,hit⟩ := cover n (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have large : u<p := by
      by_contra! small
      exact missing ⟨p,small,prime,hit.trans (fixed p small prime)⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨px,prime⟩,large⟩,hit⟩
  · rintro ⟨a,later⟩
    let choice (p : ℕ) := if p≤u then b p else a p
    refine ⟨choice,fun p small _ => ?_,?_⟩
    · simpa only [choice,if_pos small] using (Nat.ModEq.rfl : b p ≡ b p [MOD p])
    intro n hn
    by_cases old : Hits b u n
    · obtain ⟨p,pu,prime,hit⟩ := old
      exact ⟨p,pu.trans ux,prime,by simpa only [choice,if_pos pu] using hit⟩
    · have bounds := Finset.mem_Icc.mp hn
      obtain ⟨p,member,hit⟩ := later n (mem_residual.mpr ⟨by omega,by omega,old⟩)
      obtain ⟨hp,large⟩ := Finset.mem_filter.mp member
      obtain ⟨px,prime⟩ := Nat.mem_primesLE.mp hp
      exact ⟨p,px,prime,by simpa only [choice,if_neg (Nat.not_le_of_lt large)] using hit⟩

theorem canonical_first_collision {u x H : ℕ} (ux : u≤x) (b : ℕ → ℕ)
    (size : (residual b u 0 H).card = (laterRows u x).card+1) :
    PhaseCover u x H b ↔ HasCollision (residual b u 0 H) (laterRows u x) :=
  (phase_iff_assigned ux b).trans (first_collision size)

#print axioms one_row_each
#print axioms first_collision
#print axioms phase_iff_assigned
#print axioms canonical_first_collision
end WheelPrefix
