import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Ramsey.Diagonal

namespace FleetHelpers.RamseyReservoir

open Finset

variable {V : Type*} [DecidableEq V]

/-- Thin a reservoir to a common binary profile on all selected coordinates. -/
theorem common_profile (P T : Finset V) (colour : V → V → Bool) :
    ∃ U⊆T, T.card≤2^P.card*U.card ∧
      ∀ i∈P,∀ x∈U,∀ y∈U,colour i x=colour i y := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨T,Finset.Subset.rfl,by simp,by simp⟩
  | @insert i P fresh ih =>
    obtain ⟨U,sub,size,stable⟩ := ih
    let A := U.filter (fun x => colour i x=true)
    let B := U \ A
    have split : A.card+B.card=U.card := by
      have inc : A⊆U := Finset.filter_subset _ _
      rw [show B.card=U.card-A.card from Finset.card_sdiff_of_subset inc]
      have := Finset.card_le_card inc
      omega
    have choose : ∃ M⊆U,U.card≤2*M.card ∧ ∀ x∈M,∀ y∈M,colour i x=colour i y := by
      by_cases big : B.card≤A.card
      · refine ⟨A,Finset.filter_subset _ _,by omega,?_⟩
        intro x hx y hy
        exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm
      · refine ⟨B,Finset.sdiff_subset,by omega,?_⟩
        have no (x) (hx : x∈B) : colour i x=false := by
          obtain ⟨inU,out⟩ := Finset.mem_sdiff.mp hx
          cases h : colour i x with
          | false => rfl
          | true => exact (out (Finset.mem_filter.mpr ⟨inU,h⟩)).elim
        intro x hx y hy
        rw [no x hx,no y hy]
    obtain ⟨M,hM,sz,mon⟩ := choose
    refine ⟨M,hM.trans sub,?_,?_⟩
    · rw [Finset.card_insert_of_notMem fresh,pow_succ,Nat.mul_assoc]
      exact size.trans (Nat.mul_le_mul_left _ sz)
    · intro a ha x hx y hy
      rcases Finset.mem_insert.mp ha with eq|inside
      · subst a; exact mon x hx y hy
      · exact stable a inside x (hM hx) y (hM hy)

def reserve : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,s => 1+2^s*reserve k (s+1)

def PairStable (c : Finset V → Bool) (P T : Finset V) : Prop :=
  ∀ p⊆P,p.card=2 → ∀ y∈T,∀ z∈T,c (insert y p)=c (insert z p)

def Covered (c : Finset V → Bool) (P T : Finset V) : Prop :=
  ∀ e⊆P,e.card=3 → ∀ z∈T,∃ p⊆e,p.card=2 ∧ c (insert z p)=c e

theorem step (c : Finset V → Bool) (P T : Finset V) (x : V) (hx : x∈T)
    (away : Disjoint P T) (pair : PairStable c P T) (old : Covered c P T) :
    ∃ U⊆T.erase x,(T.erase x).card≤2^P.card*U.card ∧
      PairStable c (insert x P) U ∧ Covered c (insert x P) U := by
  classical
  obtain ⟨U,sub,sz,new⟩ := common_profile P (T.erase x) (fun a y => c (insert y {x,a}))
  have parent : U⊆T := sub.trans (Finset.erase_subset _ _)
  have fresh : x∉P := fun h => Finset.disjoint_left.mp away h hx
  refine ⟨U,sub,sz,?_,?_⟩
  · intro p inc tw y hy z hz
    by_cases xin : x∈p
    · have one : (p.erase x).card=1 := by rw [Finset.card_erase_of_mem xin,tw]
      obtain ⟨a,eq⟩ := Finset.card_eq_one.mp one
      have mem : a∈p.erase x := by rw [eq]; simp
      have aP : a∈P := (Finset.mem_insert.mp (inc (Finset.mem_of_mem_erase mem))).resolve_left
        (Finset.mem_erase.mp mem).1
      have form : p={x,a} := by rw [← eq,Finset.insert_erase xin]
      rw [form]
      exact new a aP y hy z hz
    · have pP : p⊆P := by
        intro a ha
        exact (Finset.mem_insert.mp (inc ha)).resolve_left (fun h => xin (h ▸ ha))
      exact pair p pP tw y (parent hy) z (parent hz)
  · intro e inc three z hz
    by_cases xin : x∈e
    · let p := e.erase x
      have tw : p.card=2 := by dsimp [p]; rw [Finset.card_erase_of_mem xin,three]
      have pP : p⊆P := by
        intro a ha
        obtain ⟨ne,inside⟩ := Finset.mem_erase.mp ha
        exact (Finset.mem_insert.mp (inc inside)).resolve_left ne
      refine ⟨p,Finset.erase_subset _ _,tw,?_⟩
      have q := pair p pP tw z (parent hz) x hx
      simpa [p,Finset.insert_erase xin] using q
    · have eP : e⊆P := by
        intro a ha
        exact (Finset.mem_insert.mp (inc ha)).resolve_left (fun h => xin (h ▸ ha))
      exact old e eP three z (parent hz)

end FleetHelpers.RamseyReservoir
