import FleetHelpers.RestoredLinkBudgets

namespace RestoredLinkBudgets
open Finset

variable {V : Type*} [DecidableEq V]

def triangleIncidences (F : Finset (Finset V)) (u i j k : V) : ℕ :=
  edgeBit F u i j + edgeBit F u i k + edgeBit F u j k

/-- The two exterior rows have at most three incidences on an old triple
when their common pair is joined to each of that triple's vertices. -/
theorem exteriorPair (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (a b i j k : V)
    (hij : ({a,b,i,j} : Finset V).card = 4)
    (hik : ({a,b,i,k} : Finset V).card = 4)
    (hjk : ({a,b,j,k} : Finset V).card = 4)
    (hi : ({a,b,i} : Finset V) ∈ F) (hj : ({a,b,j} : Finset V) ∈ F)
    (hk : ({a,b,k} : Finset V) ∈ F) :
    triangleIncidences F a i j k + triangleIncidences F b i j k ≤ 3 := by
  have r := commonPair F safe a b i j hij hi hj
  have s := commonPair F safe a b i k hik hi hk
  have t := commonPair F safe a b j k hjk hj hk
  unfold triangleIncidences
  unfold linkSum at r s t
  omega

theorem exteriorSum (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (U : Finset V) (i j k : V) (ordinary : ({i,j,k} : Finset V) ∈ F)
    (outside : ∀ u ∈ U, ({u,i,j,k} : Finset V).card = 4) :
    ∑ u ∈ U, triangleIncidences F u i j k ≤
      U.card + (U.filter fun u => triangleIncidences F u i j k = 2).card := by
  calc
    _ ≤ ∑ u ∈ U, (1 + if triangleIncidences F u i j k = 2 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro u hu
      have upper : triangleIncidences F u i j k ≤ 2 :=
        triangleBudget F safe u i j k (outside u hu) ordinary
      by_cases equal : triangleIncidences F u i j k = 2
      · simp [equal]
      · simp [equal] <;> omega
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.card_filter]
      simp

theorem heavyIndependent (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (U : Finset V) (i j k : V)
    (distinct : ∀ a ∈ U, ∀ b ∈ U, a ≠ b →
      ({a,b,i,j} : Finset V).card = 4 ∧ ({a,b,i,k} : Finset V).card = 4 ∧
      ({a,b,j,k} : Finset V).card = 4)
    {a b : V}
    (ha : a ∈ U.filter fun u => triangleIncidences F u i j k = 2)
    (hb : b ∈ U.filter fun u => triangleIncidences F u i j k = 2)
    (hne : a ≠ b) :
    ¬ (({a,b,i} : Finset V) ∈ F ∧ ({a,b,j} : Finset V) ∈ F ∧
       ({a,b,k} : Finset V) ∈ F) := by
  obtain ⟨ua, ca⟩ := Finset.mem_filter.mp ha
  obtain ⟨ub, cb⟩ := Finset.mem_filter.mp hb
  obtain ⟨p,q,r⟩ := distinct a ua b ub hne
  rintro ⟨hi,hj,hk⟩
  have h := exteriorPair F safe a b i j k p q r hi hj hk
  omega


/-- Ordinary codegree on the specified ground set, counting possible third
vertices distinct from the marked pair. -/
def codegreeOn (F : Finset (Finset V)) (W : Finset V) (i j : V) : ℕ :=
  (W.filter fun u => u ≠ i ∧ u ≠ j ∧ ({u,i,j} : Finset V) ∈ F).card

theorem splitCodegree (F : Finset (Finset V)) (U : Finset V) (i j k : V)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (apart : Disjoint U ({i,j,k} : Finset V)) (old : ({i,j,k} : Finset V) ∈ F) :
    codegreeOn F (U ∪ {i,j,k}) i j = (∑ u ∈ U, edgeBit F u i j) + 1 := by
  have reorder : ({k,i,j} : Finset V) = {i,j,k} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have yes : ({k,i,j} : Finset V) ∈ F := by simpa only [reorder] using old
  unfold codegreeOn
  rw [Finset.card_filter, Finset.sum_union apart]
  have outside : (∑ u ∈ U, if u ≠ i ∧ u ≠ j ∧ ({u,i,j} : Finset V) ∈ F then 1 else 0) =
      ∑ u ∈ U, edgeBit F u i j := by
    apply Finset.sum_congr rfl
    intro u hu
    have notMem : u ∉ ({i,j,k} : Finset V) := fun h => Finset.disjoint_left.mp apart hu h
    have ui : u ≠ i := by rintro rfl; exact notMem (by simp)
    have uj : u ≠ j := by rintro rfl; exact notMem (by simp)
    simp [edgeBit, ui, uj]
  rw [outside]
  simp [ij, ik, jk, ij.symm, ik.symm, jk.symm, yes]

theorem codegreeSum (F : Finset (Finset V)) (safe : ¬ F.ContainsCompleteHypergraph 3 4)
    (U : Finset V) (i j k : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (apart : Disjoint U ({i,j,k} : Finset V)) (old : ({i,j,k} : Finset V) ∈ F)
    (outside : ∀ u ∈ U, ({u,i,j,k} : Finset V).card = 4) :
    codegreeOn F (U ∪ {i,j,k}) i j + codegreeOn F (U ∪ {i,j,k}) i k +
      codegreeOn F (U ∪ {i,j,k}) j k ≤
      3 + U.card + (U.filter fun u => triangleIncidences F u i j k = 2).card := by
  have eq₁ : ({i,k,j} : Finset V) = {i,j,k} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have eq₂ : ({j,k,i} : Finset V) = {i,j,k} := by
    ext v
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  have p := splitCodegree F U i j k ij ik jk apart old
  have q := splitCodegree F U i k j ik ij jk.symm (by simpa only [eq₁] using apart) (by simpa only [eq₁] using old)
  have r := splitCodegree F U j k i jk ij.symm ik.symm (by simpa only [eq₂] using apart) (by simpa only [eq₂] using old)
  rw [eq₁] at q
  rw [eq₂] at r
  rw [p,q,r]
  have h := exteriorSum F safe U i j k old outside
  have sumEq : (∑ u ∈ U, triangleIncidences F u i j k) =
      (∑ u ∈ U, edgeBit F u i j) + (∑ u ∈ U, edgeBit F u i k) +
      (∑ u ∈ U, edgeBit F u j k) := by simp [triangleIncidences, Finset.sum_add_distrib]
  rw [sumEq] at h
  omega

end RestoredLinkBudgets
