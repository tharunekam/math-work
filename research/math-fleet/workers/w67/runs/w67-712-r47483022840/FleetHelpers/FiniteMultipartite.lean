import FleetHelpers.MultipartiteOrientation
import FleetHelpers.OrderedTripleCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace FleetHelpers.FiniteMultipartite
open Finset FleetHelpers.TournamentPattern
open FleetHelpers.BlockOrientation (entry)
variable {V I B : Type*} [Fintype V] [DecidableEq V] [Fintype B] [DecidableEq B]

def Face (c : I → B) (r : I → I → Prop) (i j k : I) : Prop :=
  ¬(c j=c i ∧ c k=c i) ∧ ¬(r i j ∧ r i k) ∧ ¬(r j k ∧ r j i) ∧ ¬(r k i ∧ r k j)

omit [DecidableEq V] in
/-- The exact labelled-word normalization, including words with repeated
positions when the specified target predicate accepts them. -/
theorem uniform_count (P : V → V → V → Prop)
    [dec : DecidablePred (fun t : V×V×V=>P t.1 t.2.1 t.2.2)] (n : 0<Fintype.card V) :
    ((Fintype.card V : ℕ):ℝ)^3 *
      score (fun i j k=>flag (P i j k)) (fun _=>(1:ℝ)/Fintype.card V) =
      ((univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card:ℝ) := by
  classical
  have word : (∑ t : V×V×V,flag (P t.1 t.2.1 t.2.2))=
      ((univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card:ℝ) := by
    calc
      _ = ∑ t ∈ univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2),(1:ℝ) := by
        rw [sum_filter]
        apply sum_congr rfl
        intro t _
        by_cases h : P t.1 t.2.1 t.2.2 <;> simp [flag,h]
      _ = _ := by simp
  simp only [Fintype.sum_prod_type] at word
  rw [← word]
  unfold score
  simp only [mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have nz : (Fintype.card V:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt n
  field_simp

/-- A finite 3-uniform family whose triples map to the complete multipartite
Fon-der-Flaass template has at most 5n³/54 edges. The map need not be injective. -/
theorem edge_bound (H : Finset (Finset V)) (hu : ∀ e∈H,e.card=3)
    (f : V → I) (c : I → B) (r : I → I → Prop)
    (asym : ∀ {i j},r i j → ¬r j i) (inside : ∀ {i j},c i=c j → ¬r i j)
    (across : ∀ {i j},c i≠c j → r i j ∨ r j i) (free : MultipartiteOrder.SquareFree c r)
    (sub : ∀ i j k,({i,j,k}:Finset V)∈H → Face c r (f i) (f j) (f k)) :
    54*H.card ≤ 5*(Fintype.card V)^3 := by
  classical
  let P := fun i j k : V=>Face c r (f i) (f j) (f k)
  have word := OrderedTripleCount.bound H hu P sub
  by_cases n : 0<Fintype.card V
  · let w := fun _ : V=>(1:ℝ)/Fintype.card V
    let R := fun i j : V=>r (f i) (f j)
    let C := fun i : V=>c (f i)
    have pos : 0<(Fintype.card V:ℝ) := by exact_mod_cast n
    have unit : ∑ i,w i=1 := by simp [w,div_eq_mul_inv,pos.ne']
    have upper := MultipartiteOrientation.upper C R (fun h=>asym h) (fun h=>inside h)
      (fun h=>across h) (fun i j k l=>free (f i) (f j) (f k) (f l)) w
      (fun _=>div_nonneg zero_le_one pos.le) unit
    have scaled := mul_le_mul_of_nonneg_left upper (pow_nonneg pos.le 3)
    have count := uniform_count P n
    change (Fintype.card V:ℝ)^3*score (entry C R) w=_ at count
    rw [count] at scaled
    have incl : (6:ℝ)*H.card ≤ ((univ.filter (fun t : V×V×V=>P t.1 t.2.1 t.2.2)).card:ℝ) := by
      exact_mod_cast word
    have bound : (54:ℝ)*H.card≤5*(Fintype.card V:ℝ)^3 := by linarith only [incl,scaled]
    exact_mod_cast bound
  · have z : Fintype.card V=0 := Nat.eq_zero_of_not_pos n
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp z
    have empty : H=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := hu e he
      have ee : e=∅ := Subsingleton.elim _ _
      simp [ee] at h
    simp [empty]

#print axioms uniform_count
#print axioms edge_bound
end FleetHelpers.FiniteMultipartite
