module
prelude
public import ListTripleBridge
public import Init.Data.List.Erase
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm

@[expose] public section
namespace Erdos41.PairObservationLoss
open ListTripleBridge

abbrev Record := Nat × Nat × Nat

private theorem three {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ z∈[a,b,c], P z := by
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl <;> assumption

theorem read_pair {P : Nat → Prop} (B : Unique P) {a x p q : Nat}
    (ha : P a) (hx : P x) (hp : P p) (hq : P q) (same : a+x=p+q) :
    (a=p ∧ x=q) ∨ (a=q ∧ x=p) := by
  have eq := B [a,a,x] [a,p,q] (three ha ha hx) (three ha hp hq) rfl rfl
    (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have mem := eq.cons_inv.mem_iff.mp (show a∈[a,x] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  omega

def sortedRecord (site x other : Nat) : Record :=
  if site<other then (site,other,x) else (other,site,x)

/-- All potentially lost observations whose deleted sum used a specified early endpoint. -/
def fan (F : List Nat) (site x : Nat) : List Record :=
  if site∈F then (F.erase site).map (sortedRecord site x) else []

private theorem fan_mem (F : List Nat) (site x other : Nat) (hs : site∈F)
    (ho : other∈F) (ne : other≠site) : sortedRecord site x other ∈ fan F site x := by
  rw [fan,if_pos hs]
  exact List.mem_map.mpr ⟨other,(List.mem_erase_of_ne ne).mpr ho,rfl⟩

private theorem fan_length (F : List Nat) (site x : Nat) :
    (fan F site x).length≤F.length-1 := by
  unfold fan
  split
  next mem => simp only [List.length_map,List.length_erase_of_mem mem,Nat.le_refl]
  next => exact Nat.zero_le _

noncomputable def possibilities (F : List Nat) (missing : List (Nat × Nat)) : List Record :=
  missing.flatMap (fun s => fan F s.1 s.2 ++ fan F s.2 s.1)

theorem possible_length (F : List Nat) (missing : List (Nat × Nat)) :
    (possibilities F missing).length≤missing.length*(2*(F.length-1)) := by
  induction missing with
  | nil => simp [possibilities]
  | cons s tail ih =>
    change ((fan F s.1 s.2 ++ fan F s.2 s.1) ++ possibilities F tail).length ≤ _
    simp only [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    have left := fan_length F s.1 s.2
    have right := fan_length F s.2 s.1
    omega

def Lost (F : List Nat) (P : Nat → Prop) (missing : List (Nat × Nat)) : Record → Prop
  | (u,v,x) => u∈F ∧ v∈F ∧ u<v ∧ P x ∧
      ∃ s∈missing, u+x=s.1+s.2 ∨ v+x=s.1+s.2

theorem cover {P : Nat → Prop} (B : Unique P) (F : List Nat) (old : ∀ a∈F,P a)
    (missing : List (Nat × Nat)) (pair : ∀ s∈missing,P s.1 ∧ P s.2)
    (r : Record) (lost : Lost F P missing r) : r∈possibilities F missing := by
  rcases r with ⟨u,v,x⟩
  obtain ⟨hu,hv,ord,hx,s,hs,hit⟩ := lost
  apply List.mem_flatMap.mpr
  refine ⟨s,hs,?_⟩
  obtain ⟨hp,hq⟩ := pair s hs
  rw [List.mem_append]
  rcases hit with h|h
  · rcases read_pair B (old _ hu) hx hp hq h with ⟨h1,h2⟩|⟨h1,h2⟩
    · left
      rw [←h1,←h2]
      simpa only [sortedRecord,if_pos ord] using fan_mem F u x v hu hv (by omega)
    · right
      rw [←h1,←h2]
      simpa only [sortedRecord,if_pos ord] using fan_mem F u x v hu hv (by omega)
  · rcases read_pair B (old _ hv) hx hp hq h with ⟨h1,h2⟩|⟨h1,h2⟩
    · left
      rw [←h1,←h2]
      simpa only [sortedRecord,if_neg (Nat.not_lt.mpr (Nat.le_of_lt ord))] using
        fan_mem F v x u hv hu (by omega)
    · right
      rw [←h1,←h2]
      simpa only [sortedRecord,if_neg (Nat.not_lt.mpr (Nat.le_of_lt ord))] using
        fan_mem F v x u hv hu (by omega)

/-- A deleted unmarked pair-sum value can destroy at most two times the number
of other early endpoints, summed over *all* positive early native shifts. -/
theorem budget {P : Nat → Prop} (B : Unique P) (F : List Nat) (old : ∀ a∈F, P a)
    (missing : List (Nat × Nat)) (pair : ∀ s∈missing, P s.1 ∧ P s.2)
    (rows : List Record) (distinct : rows.Nodup)
    (lost : ∀ r∈rows, Lost F P missing r) :
    rows.length≤missing.length*(2*(F.length-1)) := by
  have contained : rows ⊆ possibilities F missing := fun r hr => cover B F old missing pair r (lost r hr)
  exact Nat.le_trans (distinct.length_le_of_subset contained) (possible_length F missing)

end Erdos41.PairObservationLoss
#print axioms Erdos41.PairObservationLoss.read_pair
#print axioms Erdos41.PairObservationLoss.possible_length
#print axioms Erdos41.PairObservationLoss.cover
#print axioms Erdos41.PairObservationLoss.budget
