import W868Draft.WidthTwoMinimum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace W868.ThreeCoordinate

open W868.WidthTwoMinimum W868.TriangleRealization SimpleGraph

/-- 0 = spoke, 1 = square edge, 2 = diagonal. Diagonal entries are unused. -/
def tag (i j : Fin 5) : Fin 3 :=
  (![![0,0,0,0,0],![0,0,1,2,1],![0,1,0,1,2],
     ![0,2,1,0,1],![0,1,2,1,0]] : Fin 5 → Fin 5 → Fin 3) i j

def pair (i j : Fin 5) : Fin 3 × Fin 3 :=
  if tag i j = 0 then (0,2) else if tag i j = 1 then (0,1) else (1,2)

def template : Template 5 3 where
  graph := ⊤
  roles := pair
  symmetric := by decide
  ordered := by
    have all : ∀ i j : Fin 5, (pair i j).1 < (pair i j).2 := by decide
    exact fun i j _ => all i j

def point (a b c : Bool) : Fin 3 → Bool := ![a,b,c]

theorem point_ext (p : Fin 3 → Bool) : point (p 0) (p 1) (p 2) = p := by
  funext i
  fin_cases i <;> rfl

instance (p : Fin 3 → Bool) (i j : Fin 5) : Decidable (template.Active p i j) := by
  change Decidable (i ≠ j ∧ p (pair i j).1 = false ∧ p (pair i j).2 = true)
  infer_instance

def edgeBit (p : Fin 3 → Bool) (i j : Fin 5) : Bool := decide (template.Active p i j)

def triBit (p : Fin 3 → Bool) (i j k : Fin 5) : Bool :=
  edgeBit p i j && edgeBit p i k && edgeBit p j k

theorem triBit_iff (p : Fin 3 → Bool) (i j k : Fin 5) :
    triBit p i j k = true ↔ template.Active p i j ∧ template.Active p i k ∧
      template.Active p j k := by
  simp [triBit, edgeBit, Bool.and_eq_true, and_assoc]

/-- No world has a triangle entirely away from vertex zero. -/
theorem leaf_data : ∀ a b c : Bool, ∀ i j k : Fin 5,
    (decide (i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0) && triBit (point a b c) i j k) = false := by decide

theorem no_leaf (p : Fin 3 → Bool) {i j k : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (hk : k ≠ 0)
    (ij : template.Active p i j) (ik : template.Active p i k) (jk : template.Active p j k) :
    False := by
  have h := leaf_data (p 0) (p 1) (p 2) i j k
  rw [point_ext] at h
  have on := (triBit_iff p i j k).2 ⟨ij,ik,jk⟩
  simp [hi,hj,hk,on] at h

theorem avoids_four : template.AvoidsFour := by
  intro p i j k l ij ik il jk jl kl
  by_cases hi : i = 0
  · subst i
    exact no_leaf p ij.1.symm ik.1.symm il.1.symm jk jl kl
  by_cases hj : j = 0
  · subst j
    exact no_leaf p hi jk.1.symm jl.1.symm ik il kl
  by_cases hk : k = 0
  · subst k
    exact no_leaf p hi hj kl.1.symm ij il jl
  exact no_leaf p hi hj hk ij ik jk

def starPoint (i j : Fin 5) : Fin 3 → Bool := point false (decide (tag i j = 1)) true

theorem star_data : ∀ i j : Fin 5, (decide (i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j) &&
    !triBit (starPoint i j) 0 i j) = false := by decide

theorem star_active {i j : Fin 5} (hi : i ≠ 0) (hj : j ≠ 0) (ne : i ≠ j) :
    template.Active (starPoint i j) 0 i ∧ template.Active (starPoint i j) 0 j ∧
      template.Active (starPoint i j) i j := by
  apply (triBit_iff _ _ _ _).1
  have h := star_data i j
  simpa [hi,hj,ne] using h

/-- For increasing vertices, exactly the six triangles through 0 are feasible. -/
theorem compatible_iff {i j k : Fin 5} (ij : i < j) (jk : j < k) :
    (∃ p, template.Active p i j ∧ template.Active p i k ∧ template.Active p j k) ↔ i = 0 := by
  have hj : j ≠ 0 := by omega
  have hk : k ≠ 0 := by omega
  constructor
  · rintro ⟨p,a,b,c⟩
    by_contra h
    exact no_leaf p h hj hk a b c
  · rintro rfl
    exact ⟨starPoint j k,star_active hj hk jk.ne⟩

theorem six_count : (Finset.univ.filter (fun t : Fin 5 × Fin 5 × Fin 5 =>
    t.1 = 0 ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2)).card = 6 := by decide

theorem not_jointly_realizable : ¬template.JointlyRealizable := by
  rintro ⟨V,G,edge,free,_,faces⟩
  let e (i : Fin 4) := edge 0 i.succ
  have pairwise (i j : Fin 4) (ne : i ≠ j) : e i ≠ e j ∧
      ∃ t : Finset V, G.IsNClique 3 t ∧ e i ∈ t.powersetCard 2 ∧ e j ∈ t.powersetCard 2 := by
    have ns : i.succ ≠ j.succ := fun h => ne (Fin.succ_injective _ h)
    obtain ⟨a,b,c⟩ := star_active (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) ns
    obtain ⟨t,ht,mi,mj,_,neq,_,_⟩ := faces _ 0 i.succ j.succ a b c
    exact ⟨neq,t,ht,mi,mj⟩
  apply four_edges_force_clique G e _ _ free
  · intro i j eq
    by_contra ne
    exact (pairwise i j ne).1 eq
  · intro i j
    by_cases eq : i = j
    · subst j
      obtain ⟨k,ne⟩ := exists_ne i
      obtain ⟨t,ht,mi,_⟩ := (pairwise i k ne.symm).2
      exact ⟨t,ht,mi,mi⟩
    · exact (pairwise i j eq).2

end W868.ThreeCoordinate

#print axioms W868.ThreeCoordinate.leaf_data
#print axioms W868.ThreeCoordinate.avoids_four
#print axioms W868.ThreeCoordinate.star_active
#print axioms W868.ThreeCoordinate.compatible_iff
#print axioms W868.ThreeCoordinate.six_count
#print axioms W868.ThreeCoordinate.not_jointly_realizable
