import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic

namespace E19PencilDegree

/-- At a point on exactly one large line, every point outside that line
gives a different ordinary line through the point. -/
theorem single_large_line_bound {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (a : Finset V) (ha : a∈L) (big : 3≤a.card)
    (u : V) (hu : u∈a)
    (solo : ∀ b∈L,u∈b → 3≤b.card → b=a)
    (cover : ∀ i j : V,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (k : Nat) (c : L → Fin k)
    (proper : ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B) :
    Fintype.card V-a.card+1≤k := by
  classical
  let outside : Finset V := aᶜ
  have absent (x : ↥outside) : x.val∉a := Finset.mem_compl.mp x.property
  have unequal (x : ↥outside) : u≠x.val := fun h=>absent x (h ▸ hu)
  have pair_mem (x : ↥outside) : ({u,x.val} : Finset V)∈L := by
    obtain ⟨b,hb,ub,xb⟩:=cover u x.val (unequal x)
    have sub : ({u,x.val} : Finset V)⊆b :=
      Finset.insert_subset_iff.mpr ⟨ub,Finset.singleton_subset_iff.mpr xb⟩
    have tiny : b.card≤2 := by
      by_contra! h
      exact absent x (solo b hb ub h ▸ xb)
    have eq : ({u,x.val} : Finset V)=b :=
      Finset.eq_of_subset_of_card_le sub (by simpa only [Finset.card_pair (unequal x)] using tiny)
    exact eq.symm ▸ hb
  have big_ne (x : ↥outside) : a≠({u,x.val} : Finset V) := by
    intro h
    have size:=congrArg Finset.card h
    rw [Finset.card_pair (unequal x)] at size
    omega
  let line : Option (↥outside) → L
    | none => ⟨a,ha⟩
    | some x => ⟨{u,x.val},pair_mem x⟩
  have different : Function.Injective line := by
    intro i j h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some y => exact False.elim (big_ne y (congrArg Subtype.val h))
    | some x =>
      cases j with
      | none => exact False.elim (big_ne x (congrArg Subtype.val h.symm))
      | some y =>
        have e : ({u,x.val} : Finset V)={u,y.val} := congrArg Subtype.val h
        have hx : x.val∈({u,y.val} : Finset V) := e ▸ (by simp : x.val∈({u,x.val} : Finset V))
        rcases Finset.mem_insert.mp hx with eq | eq
        · exact False.elim (unequal x eq.symm)
        · exact congrArg some (Subtype.ext (Finset.mem_singleton.mp eq))
  have through (i : Option (↥outside)) : u∈(line i).val := by
    cases i with
    | none => exact hu
    | some x => exact Finset.mem_insert_self _ _
  have injects : Function.Injective (fun i=>c (line i)) := by
    intro i j h
    by_contra diff
    exact proper _ _ (fun eq=>diff (different eq))
      ⟨u,Finset.mem_inter.mpr ⟨through i,through j⟩⟩ h
  have bound:=Fintype.card_le_of_injective _ injects
  simpa only [Fintype.card_option,Fintype.card_coe,outside,Finset.card_compl,Fintype.card_fin] using bound

/-- Linearity turns the pencil hypothesis into the unique-large-line
hypothesis at any tip distinct from the hub. -/
theorem pencil_tip_bound {V : Type*} [Fintype V] [DecidableEq V]
    (L : Finset (Finset V)) (a : Finset V) (ha : a∈L) (big : 3≤a.card)
    (v u : V) (tip : u∈a) (distinct : u≠v)
    (hub : ∀ b∈L,3≤b.card → v∈b)
    (linear : ∀ b∈L,∀ d∈L,b≠d → (b∩d).card≤1)
    (cover : ∀ i j : V,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (k : Nat) (c : L → Fin k)
    (proper : ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B) :
    Fintype.card V-a.card+1≤k := by
  apply single_large_line_bound L a ha big u tip _ cover k c proper
  intro b hb ub large
  by_contra ne
  exact distinct (Finset.card_le_one.mp (linear b hb a ha ne)
    u (Finset.mem_inter.mpr ⟨ub,tip⟩)
    v (Finset.mem_inter.mpr ⟨hub b hb large,hub a ha big⟩))

/-- Every physical thirteen-point pencil of six triples needs eleven
colors, regardless of how its points and lines are named. -/
theorem six_pencil_needs_eleven (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (six : (L.filter (fun b=>3≤b.card)).card=6)
    (hub : ∀ b∈L.filter (fun b=>3≤b.card),v∈b)
    (two : ∀ b∈L.filter (fun b=>3≤b.card),(b.erase v).card=2)
    (linear : ∀ b∈L,∀ d∈L,b≠d → (b∩d).card≤1)
    (cover : ∀ i j : Fin 13,i≠j → ∃ b∈L,i∈b ∧ j∈b)
    (k : Nat) (c : L → Fin k)
    (proper : ∀ A B : L,A≠B → (A.val∩B.val).Nonempty → c A≠c B) : 11≤k := by
  classical
  have positive : 0<(L.filter (fun b=>3≤b.card)).card := by omega
  obtain ⟨a,ha⟩:=Finset.card_pos.mp positive
  have tips:=two a ha
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (show 0<(a.erase v).card by omega)
  have size : a.card=3 := by
    rw [Finset.card_erase_of_mem (hub a ha)] at tips
    omega
  have actual:=pencil_tip_bound L a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2 v u
    (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1
    (fun b hb large=>hub b (Finset.mem_filter.mpr ⟨hb,large⟩)) linear cover k c proper
  simpa only [Fintype.card_fin,size] using actual

end E19PencilDegree
#print axioms E19PencilDegree.single_large_line_bound
#print axioms E19PencilDegree.six_pencil_needs_eleven
