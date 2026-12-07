import W868Draft.TenWeakProfiles
import W868Draft.PadTenColouring
import W868Draft.ThreeSingletons
import W868Draft.CriticalRemainder
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace W868.CriticalBlocks

open W868.SatProfiles SimpleGraph

def AllowsFour (s : Four) : Prop := ∀ G : SimpleGraph (Fin 10), G.CliqueFree 4 →
  (∀ (x y : Fin 10) (b : Bool), weakMask s x y=some b → (G.Adj x y ↔ b=true)) → G.Colorable 4

private theorem first_three (s : Four) (h : s ∈ [(1,1,1,6),(1,1,2,5),(1,1,3,4)]) : AllowsFour s := by
  intro G free mask
  let A (t : Fin 10) := 3 ≤ t.val ∧ t.val < 3+s.2.2.1
  let B (t : Fin 10) := 3+s.2.2.1 ≤ t.val
  have keys : (∀ x y : Fin 10, A x → A y → weakMask s x y=some false) ∧
      (∀ x y : Fin 10, B x → B y → weakMask s x y=some false) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> decide
  have avoid (x y : Fin 10) (off : weakMask s x y=some false) : ¬G.Adj x y := fun e =>
    Bool.noConfusion ((mask x y false off).mp e)
  have no4 (a b c d : Fin 10) (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
      (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
    let f : Fin 4 → Fin 10 := ![a,b,c,d]
    have linked (i j : Fin 4) (ne : i≠j) : G.Adj (f i) (f j) := by
      fin_cases i <;> fin_cases j <;> simp_all [f, SimpleGraph.adj_comm]
    let hom : completeGraph (Fin 4) →g G := ⟨f,fun e => linked _ _ e⟩
    have inj : Function.Injective f := fun i j eq => Classical.byContradiction
      (fun ne => (linked i j ne).ne eq)
    exact ((not_cliqueFree_iff_top_isContained 4).mpr ⟨hom.toCopy inj⟩) free
  obtain ⟨f,proper⟩ := W868.ThreeSingletons.colour_of_bipartite_remainder G.Adj
    (fun e => e.symm) (fun x => G.loopless.irrefl x) no4 0 1 2 A B
    (fun x y hx hy => avoid _ _ (keys.1 x y hx hy))
    (fun x y hx hy => avoid _ _ (keys.2 x y hx hy))
    (fun t => by
      by_cases ht : t.val < 3
      · have small : t=0 ∨ t=1 ∨ t=2 := by omega
        rcases small with h|h|h <;> simp [h]
      · by_cases stop : t.val < 3+s.2.2.1
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,stop⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by change 3+s.2.2.1 ≤ t.val; omega)))))
  exact ⟨SimpleGraph.Coloring.mk f (fun {x y} edge => proper x y edge)⟩

/-- Three partial-mask verifications imply that every K₄-free graph of
order at most ten is four-colourable, with no edge-count assumption. -/
theorem ten_of_three_templates (t1224 : AllowsFour (1,2,2,4)) (t1233 : AllowsFour (1,2,3,3))
    (t2223 : AllowsFour (2,2,2,3)) {V : Type*} [Fintype V] (G : SimpleGraph V)
    (small : Fintype.card V ≤ 10) (free : G.CliqueFree 4) : G.Colorable 4 := by
  classical
  by_contra hard
  obtain ⟨S,hardS,all⟩ := W868.CriticalRemainder.exists_critical_remainder G hard
  let H := G.induce (S : Set V)
  have existsV : Nonempty S := by
    by_contra no
    exact hardS ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 4))
      (fun {x _} _ => False.elim (no ⟨x⟩))⟩
  let v := Classical.choice existsV
  obtain ⟨c,off,seen,_⟩ := all v
  have smallS : Fintype.card S ≤ 10 := (show Fintype.card S ≤ Fintype.card V by
    simpa only [Fintype.card_coe] using Finset.card_le_univ S).trans small
  have freeS : H.CliqueFree 4 := (G.cliqueFree_induce_iff _ _).mpr free.cliqueFreeOn
  obtain ⟨J,u,d,noK,bad,offJ,seenJ⟩ := pad_ten_colouring H smallS freeS hardS v c off seen
  obtain ⟨s,f,member,numbering⟩ := weak_ten_numbering J u d offJ seenJ
  let K := J.comap f
  let eqv : K ≃g J := SimpleGraph.Iso.comap f J
  have kfree : K.CliqueFree 4 := SimpleGraph.CliqueFree.comap eqv.toCopy.isContained noK
  have ok : AllowsFour s := by
    simp only [tenShapes,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · exact first_three _ (by decide)
    · exact first_three _ (by decide)
    · exact first_three _ (by decide)
    · exact t1224
    · exact t1233
    · exact t2223
  exact bad ((SimpleGraph.colorable_congr eqv).mp (ok K kfree numbering))

end W868.CriticalBlocks

#print axioms W868.CriticalBlocks.ten_of_three_templates
