/- SPDX-License-Identifier: Apache-2.0 -/
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Basic

namespace W19StableUltrafilter
open Filter Set
universe u v w
variable {V : Type u}

def Lift (G : SimpleGraph V) (F D : Ultrafilter V) : Prop :=
  {a | G.neighborSet a∈D}∈F

def Half (G : SimpleGraph V) : Prop :=
  ∃ a b : ℕ→V,∀ i j,G.Adj (a i) (b j) ↔ i≤j

theorem pure_pure (G : SimpleGraph V) (x y : V) :
    Lift G (pure x) (pure y) ↔ G.Adj x y := Iff.rfl

theorem no_diagonal (G : SimpleGraph V) (free : G.CliqueFree 3) (F : Ultrafilter V) :
    ¬Lift G F F := by
  intro h
  change ∀ᶠ a in (F : Filter V),G.neighborSet a∈F at h
  obtain ⟨a,ha⟩ := h.exists
  have ha' : ∀ᶠ b in (F : Filter V),G.Adj a b := ha
  obtain ⟨b,ab,hb⟩ := (ha'.and h).exists
  have hb' : ∀ᶠ c in (F : Filter V),G.Adj b c := hb
  obtain ⟨c,ac,bc⟩ := (ha'.and hb').exists
  exact G.isIndepSet_neighborSet_of_triangleFree free a ab ac bc.ne bc

/-- An asymmetry of the two iterated ultrafilter decisions constructs a single actual
infinite ladder, using only finite intersections at each stage. -/
theorem half_of_asymmetry (G : SimpleGraph V) (F D : Ultrafilter V)
    (yes : Lift G F D) (no : ¬Lift G D F) : Half G := by
  classical
  let P (p : V×V) := G.neighborSet p.1∈D ∧ (G.neighborSet p.2)ᶜ∈F ∧ G.Adj p.1 p.2
  let r (p q : V×V) := G.Adj p.1 q.2 ∧ ¬G.Adj q.1 p.2
  have left : ∀ᶠ a in (F : Filter V), G.neighborSet a∈D := yes
  have right : ∀ᶠ b in (D : Filter V), (G.neighborSet b)ᶜ∈F := by
    have h := Ultrafilter.compl_mem_iff_notMem.mpr no
    exact (show ∀ᶠ b in (D : Filter V), G.neighborSet b∉F from h).mono
      (fun _ hb=>Ultrafilter.compl_mem_iff_notMem.mpr hb)
  obtain ⟨f,hf,links⟩ := exists_seq_of_forall_finset_exists P r (by
    intro s past
    have far : ∀ᶠ a in (F : Filter V),∀ p∈s,¬G.Adj p.2 a :=
      (eventually_all_finset s).mpr (fun p hp => (past p hp).2.1)
    obtain ⟨a,ag,far⟩ := (left.and far).exists
    have near : ∀ᶠ b in (D : Filter V),∀ p∈s,G.Adj p.1 b :=
      (eventually_all_finset s).mpr (fun p hp => (past p hp).1)
    have ag' : ∀ᶠ b in (D : Filter V),G.Adj a b := ag
    obtain ⟨b,bg,ab,all⟩ := (right.and (ag'.and near)).exists
    exact ⟨(a,b),⟨ag,bg,ab⟩,fun p hp=>⟨all p hp,fun h=>far p hp h.symm⟩⟩)
  refine ⟨fun i=>(f i).1,fun j=>(f j).2,fun i j=>?_⟩
  rcases lt_trichotomy i j with lt|eq|gt
  · exact iff_of_true (links i j lt).1 lt.le
  · subst j
    exact iff_of_true (hf i).2.2 le_rfl
  · exact iff_of_false (links j i gt).2 (Nat.not_le_of_gt gt)

theorem commutes (G : SimpleGraph V) (no : ¬Half G) (F D : Ultrafilter V) :
    Lift G F D ↔ Lift G D F := by
  constructor
  · intro h
    by_contra hn
    exact no (half_of_asymmetry G F D h hn)
  · intro h
    by_contra hn
    exact no (half_of_asymmetry G D F h hn)

theorem child_nonadj {I : Type v} (G : SimpleGraph V) (U : Ultrafilter I)
    (child : I → Ultrafilter V) (D : Ultrafilter V) :
    ¬Lift G (U.bind child) D ↔ {i | ¬Lift G (child i) D}∈U := by
  change ¬({a | G.neighborSet a∈D} ∈ Filter.bind (U : Filter I) (fun i => (child i : Filter V))) ↔ _
  rw [Filter.mem_bind']
  exact (Ultrafilter.compl_mem_iff_notMem (f:=U) (s:={i | Lift G (child i) D})).symm

theorem fresh_child {I : Type v} (G : SimpleGraph V) (U : Ultrafilter ℕ)
    (child : ℕ → Ultrafilter V) (old : Finset I) (q : I→Ultrafilter V)
    (past : ∀ i∈old,¬Lift G (U.bind child) (q i)) (Ule : (U : Filter ℕ)≤atTop) (m : ℕ) :
    ∃ n>m,∀ i∈old,¬Lift G (child n) (q i) := by
  have safe : ∀ᶠ n in (U : Filter ℕ),∀ i∈old,¬Lift G (child n) (q i) :=
    (eventually_all_finset old).mpr (fun i hi => (child_nonadj G U child (q i)).mp (past i hi))
  have high : ∀ᶠ n in (U : Filter ℕ),m<n := Ule (eventually_gt_atTop m)
  exact (high.and safe).exists

end W19StableUltrafilter
