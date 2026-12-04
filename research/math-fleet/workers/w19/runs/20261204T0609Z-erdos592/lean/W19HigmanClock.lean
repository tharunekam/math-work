/- SPDX-License-Identifier: Apache-2.0
A shared thinning makes countably many observers eventually monotone in
any well-quasi-order. Applications include nested ordered physical tables
and pairs of complete numerical records.
-/
import Mathlib.Order.WellFoundedSet
import W19SingleClockBarrier
namespace W19HigmanClock
open Set W19FixedOrEscaping W19PhysicalRecordTable

private theorem family (R : α→α→Prop) [IsPreorder α R] (wqo : WellQuasiOrdered R)
    (x : ℕ→ℕ→α) : ∃ h : ℕ→ℕ,StrictMono h ∧
      ∀ i j k,i≤j → j≤k → R (x i (h j)) (x i (h k)) := by
  classical
  let step (i : ℕ) (s : ℕ ↪o ℕ) := (wqo.exists_monotone_subseq fun n => x i (s n)).choose
  let stages : ℕ→(ℕ ↪o ℕ) := Nat.rec (RelEmbedding.refl _) fun i s => (step i s).trans s
  have stageOK (i j k : ℕ) (le : j≤k) : R (x i (stages (i+1) j)) (x i (stages (i+1) k)) :=
    (wqo.exists_monotone_subseq fun n => x i (stages i n)).choose_spec j k le
  have descend {n m : ℕ} (le : n≤m) : ∀ i,∃ t≥i,stages m i=stages n t := by
    induction m,le using Nat.le_induction with
    | base => exact fun i => ⟨i,le_rfl,rfl⟩
    | succ m _ ih =>
      intro i
      let j := step m (stages m) i
      obtain ⟨t,ht,he⟩ := ih j
      exact ⟨t,((step m (stages m)).strictMono.id_le i).trans ht,he⟩
  let h (n : ℕ) := stages (n+1) n
  have mono : StrictMono h := by
    apply strictMono_nat_of_lt_succ
    intro k
    obtain ⟨l,hl,eq⟩ := descend (n:=k+1) (m:=k+2) (by omega) (k+1)
    exact ((stages (k+1)).strictMono (Nat.lt_of_succ_le hl)).trans_eq eq.symm
  refine ⟨h,mono,?_⟩
  intro i j k ij jk
  obtain ⟨a,_,ea⟩ := descend (Nat.succ_le_succ ij) j
  obtain ⟨b,_,eb⟩ := descend (Nat.succ_le_succ (ij.trans jk)) k
  have le := mono.monotone jk
  change stages (j+1) j≤stages (k+1) k at le
  rw [ea,eb] at le
  exact (show R (x i (stages (j+1) j)) (x i (stages (k+1) k)) by
    rw [ea,eb]; exact stageOK i a b ((stages (i+1)).le_iff_le.mp le))

theorem list_wqo {α : Type*} (R : α→α→Prop) [IsPreorder α R] (q : WellQuasiOrdered R) :
    WellQuasiOrdered (List.SublistForall₂ R) := by
  apply Set.partiallyWellOrderedOn_univ_iff.mp
  simpa using Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ R
    (Set.partiallyWellOrderedOn_univ_iff.mpr q)

abbrev digitLE := List.SublistForall₂ ((·≤·) : ℕ→ℕ→Prop)
abbrev tableLE := List.SublistForall₂ digitLE
def keyLE (a b : Key) := digitLE a.1 b.1 ∧ digitLE a.2 b.2
def tablesLE (a b : Table×Table) := tableLE a.1 b.1 ∧ tableLE a.2 b.2

private instance subPre {α : Type*} {R : α→α→Prop} [IsPreorder α R] :
    IsPreorder (List α) (List.SublistForall₂ R) := ⟨⟩

private instance : IsPreorder Key keyLE where
  refl a := ⟨refl a.1,refl a.2⟩
  trans _ _ _ x y := ⟨_root_.trans x.1 y.1,_root_.trans x.2 y.2⟩

private instance : IsPreorder (Table×Table) tablesLE where
  refl a := ⟨refl a.1,refl a.2⟩
  trans _ _ _ x y := ⟨_root_.trans x.1 y.1,_root_.trans x.2 y.2⟩

theorem digit_pair_wqo : WellQuasiOrdered keyLE :=
  (list_wqo _ wellQuasiOrdered_le).prod (list_wqo _ wellQuasiOrdered_le)

theorem table_pair_wqo : WellQuasiOrdered tablesLE :=
  (list_wqo _ (list_wqo _ wellQuasiOrdered_le)).prod (list_wqo _ (list_wqo _ wellQuasiOrdered_le))

theorem record_clocks (x : ℕ→ℕ→Key) : ∃ h : ℕ→ℕ,StrictMono h ∧
    ∀ i j k,i≤j → j≤k → keyLE (x i (h j)) (x i (h k)) :=
  family _ digit_pair_wqo x

theorem table_clocks (x : ℕ→ℕ→Table×Table) : ∃ h : ℕ→ℕ,StrictMono h ∧
    ∀ i j k,i≤j → j≤k → tablesLE (x i (h j)) (x i (h k)) :=
  family _ table_pair_wqo x
end W19HigmanClock
