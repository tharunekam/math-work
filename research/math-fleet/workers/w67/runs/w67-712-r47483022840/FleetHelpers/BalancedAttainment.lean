import FleetHelpers.BalancedOrdinary
import FleetHelpers.FiniteMultipartite
import Mathlib.Tactic.NormNum

noncomputable section
namespace FleetHelpers.BalancedAttainment
open Finset FleetHelpers.BalancedOrdinary
open FleetHelpers.FiniteMultipartite (Face)
open FleetHelpers.RepeatedWords (distinct)

/-- The first t of the three classes have q−1 vertices, and the rest q. -/
def sizes (q t : ℕ) (i : Fin 3) : ℕ := if i.val<t then q-1 else q

theorem order (q t : ℕ) (hq : 1≤q) (ht : t≤2) :
    Fintype.card (Population (sizes q t))+t=3*q := by
  simp only [Population,Fintype.card_sigma,Fintype.card_fin,Fin.sum_univ_succ]
  obtain h|h|h : t=0 ∨ t=1 ∨ t=2 := by omega
  all_goals rw [h]; norm_num [sizes] <;> omega

/-- Exact ordinary edge total, with no divisibility restriction on n. -/
theorem attained (q t : ℕ) (hq : 1≤q) (ht : t≤2) :
    let n : ℤ := 3*(q:ℤ)-t
    6*((family (sizes q t)).card:ℤ)+(t:ℤ)*((q:ℤ)^2-1)+3*q*n^2+3*q*n =
      n^3+5*(q:ℤ)^2*n := by
  dsimp only
  have raw := raw_count (sizes q t)
  have cast := congrArg (fun z : ℕ=>(z:ℤ)) raw
  push_cast at cast
  have sub : ((q-1:ℕ):ℤ)=(q:ℤ)-1 := by omega
  obtain h|h|h : t=0 ∨ t=1 ∨ t=2 := by omega
  all_goals subst t; norm_num [sizes,sub] at cast ⊢ <;> linarith only [cast]

theorem color_face : ∀ a b c : Fin 3,use a b c ↔ Face id arc a b c := by
  unfold use Face arc
  decide

theorem color_oriented : (∀ i j : Fin 3, arc i j → ¬arc j i) ∧
    (∀ i j : Fin 3,i=j → ¬arc i j) ∧
    (∀ i j : Fin 3,i≠j → arc i j ∨ arc j i) ∧ MultipartiteOrder.SquareFree id arc := by
  unfold MultipartiteOrder.SquareFree arc
  decide

theorem represented (m : Fin 3→ℕ) :
    let c := (Sigma.fst : Population m→Fin 3)
    let r := fun i j : Population m=>arc (c i) (c j)
    (∀ i j,r i j→¬r j i) ∧ (∀ i j,c i=c j→¬r i j) ∧
    (∀ i j,c i≠c j→r i j∨r j i) ∧ MultipartiteOrder.SquareFree c r ∧
    ∀ i j k,({i,j,k}:Finset (Population m))∈family m → Face c r i j k := by
  obtain ⟨a,b,c,f⟩ := color_oriented
  refine ⟨fun i j=>a i.1 j.1,fun i j=>b i.1 j.1,fun i j=>c i.1 j.1,
    fun i j k l=>f i.1 j.1 k.1 l.1,?_⟩
  intro i j k he
  have ds : distinct (i,j,k) := by
    have size := uniform m _ he
    by_cases ij : i=j
    · subst j; by_cases ik : i=k <;> simp [ik] at size
    by_cases ik : i=k
    · subst k; simp [ij,Ne.symm ij] at size
    by_cases jk : j=k
    · subst k; simp [ij] at size
    exact ⟨ij,ik,jk⟩
  exact (color_face i.1 j.1 k.1).mp ((proper m i j k ds).mp he)

#print axioms attained
#print axioms represented
end FleetHelpers.BalancedAttainment
