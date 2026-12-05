prelude
import ProjectRow
import ActualWindow0x4

namespace SparseWindow0x4

open W93Rup W138Projection

def vars0 : List Nat := [338,339,346]
def ids0 : List Nat := [8960,8958,1830]
def hints0 : List Clause := [[2],[1],[0,3,4]]
def claim0 : Clause := [4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step0 (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))
    (earlier : ∀ i, i < 8964 → Satisfied p (ActualWindow0x4.db i)) : Satisfied p (ActualWindow0x4.db 8964) :=
  global_row_covers ActualWindow0x4.db 8964 (fun i => ids0.getD i 0) (fun i => vars0.getD i 0)
    hints0 claim0 (by decide +kernel) (by decide +kernel) (by decide +kernel) p opposite earlier

def vars1 : List Nat := [304,311,373]
def ids1 : List Nat := [8963,8959,1677]
def hints1 : List Clause := [[0],[4],[1,2,5]]
def claim1 : Clause := [2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step1 (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))
    (earlier : ∀ i, i < 8965 → Satisfied p (ActualWindow0x4.db i)) : Satisfied p (ActualWindow0x4.db 8965) :=
  global_row_covers ActualWindow0x4.db 8965 (fun i => ids1.getD i 0) (fun i => vars1.getD i 0)
    hints1 claim1 (by decide +kernel) (by decide +kernel) (by decide +kernel) p opposite earlier

def vars2 : List Nat := [304,310,334,385,397,501]
def ids2 : List Nat := [8963,8791,8794,1703,1743]
def hints2 : List Clause := [[0],[6,11],[8,11],[1,2,7],[3,4,9]]
def claim2 : Clause := [11,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step2 (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))
    (earlier : ∀ i, i < 8966 → Satisfied p (ActualWindow0x4.db i)) : Satisfied p (ActualWindow0x4.db 8966) :=
  global_row_covers ActualWindow0x4.db 8966 (fun i => ids2.getD i 0) (fun i => vars2.getD i 0)
    hints2 claim2 (by decide +kernel) (by decide +kernel) (by decide +kernel) p opposite earlier

def vars3 : List Nat := [179,182,192,243,268,312,408,441,637,639]
def ids3 : List Nat := [873,7450,7598,3726]
def hints3 : List Clause := [[1,2,5],[1,7,11,17],[3,9,13,19],[10,12,14]]
def claim3 : Clause := [1,19,9,7,17,14,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem step3 (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))
    (earlier : ∀ i, i < 8967 → Satisfied p (ActualWindow0x4.db i)) : Satisfied p (ActualWindow0x4.db 8967) :=
  global_row_covers ActualWindow0x4.db 8967 (fun i => ids3.getD i 0) (fun i => vars3.getD i 0)
    hints3 claim3 (by decide +kernel) (by decide +kernel) (by decide +kernel) p opposite earlier

theorem verified_through (p : Nat → Prop) (opposite : ∀ l, p l → ¬p (flip l))
    (previous : ∀ i, i < 8964 → Satisfied p (ActualWindow0x4.db i)) :
    ∀ i, i < 8968 → Satisfied p (ActualWindow0x4.db i) := by
  apply prefix_of_rows ActualWindow0x4.db 8964 8968 p previous
  intro j lo hi earlier
  by_cases atRow : j = 8964
  · subst j; exact step0 p opposite earlier
  by_cases atRow : j = 8965
  · subst j; exact step1 p opposite earlier
  by_cases atRow : j = 8966
  · subst j; exact step2 p opposite earlier
  have eq : j = 8967 := by omega
  subst j; exact step3 p opposite earlier

end SparseWindow0x4

#print axioms SparseWindow0x4.step0
#print axioms SparseWindow0x4.step1
#print axioms SparseWindow0x4.step2
#print axioms SparseWindow0x4.step3
#print axioms SparseWindow0x4.verified_through
