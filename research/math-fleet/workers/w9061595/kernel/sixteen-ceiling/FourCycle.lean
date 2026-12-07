import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Tauto

namespace E19Seventeen

abbrev Point := Fin 11
abbrev Edge := Finset Point

def degree (P : Finset Edge) (x : Point) : ℕ := (P.filter (fun e => x ∈ e)).card

private theorem filter_one (p : Edge → Prop) [DecidablePred p] (J : Edge) :
    ({J} : Finset Edge).filter p = if p J then {J} else ∅ := by
  by_cases h : p J
  · rw [if_pos h]
    ext F
    constructor
    · intro hf
      exact (Finset.mem_filter.mp hf).1
    · intro hf
      refine Finset.mem_filter.mpr ⟨hf,?_⟩
      rw [Finset.mem_singleton.mp hf]
      exact h
  · rw [if_neg h]
    ext F
    constructor
    · intro hf
      obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hf
      rw [Finset.mem_singleton.mp mem] at yes
      exact False.elim (h yes)
    · intro hf
      exact False.elim (Finset.notMem_empty F hf)

private theorem other_edge {P : Finset Edge} {x : Point} {E : Edge}
    (parity : Even (degree P x)) (hE : E ∈ P) (hx : x ∈ E) :
    ∃ F ∈ P, x ∈ F ∧ F ≠ E := by
  by_contra! neg
  have eq : P.filter (fun e => x ∈ e) = {E} := by
    ext F
    constructor
    · intro h
      obtain ⟨f,xf⟩ := Finset.mem_filter.mp h
      exact Finset.mem_singleton.mpr (neg F f xf)
    · intro h
      obtain rfl := Finset.mem_singleton.mp h
      exact Finset.mem_filter.mpr ⟨hE,hx⟩
  have d : degree P x = 1 := by simp [degree,eq]
  obtain ⟨k,hk⟩ := parity
  omega

private theorem pair_through {E : Edge} {v : Point} (size : E.card = 2) (h : v ∈ E) :
    ∃ w, w ≠ v ∧ E = {v,w} := by
  obtain ⟨a,b,ab,rfl⟩ := Finset.card_eq_two.mp size
  rcases Finset.mem_insert.mp h with rfl | hv
  · exact ⟨b,ab.symm,rfl⟩
  · obtain rfl := Finset.mem_singleton.mp hv
    exact ⟨a,ab,Finset.pair_comm _ _⟩

/-- A simple graph with four edges and even degree at every vertex is a four-cycle. -/
theorem pairCycle (P : Finset Edge) (four : P.card = 4)
    (edges : ∀ E ∈ P, E.card = 2) (parity : ∀ x, Even (degree P x)) :
    ∃ a b c d : Point, [a,b,c,d].Nodup ∧
      P = {{a,b},{b,c},{c,d},{d,a}} := by
  classical
  obtain ⟨E,hE⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
  obtain ⟨x,y,xy,e⟩ := Finset.card_eq_two.mp (edges _ hE)
  have xE : x ∈ E := by simp [e]
  have yE : y ∈ E := by simp [e]
  obtain ⟨F,hF,xF,fe⟩ := other_edge (parity x) hE xE
  obtain ⟨w,wx,f⟩ := pair_through (edges F hF) xF
  have wy : w ≠ y := by rintro rfl; exact fe (f.trans e.symm)
  have yF : y ∉ F := by simp [f,Ne.symm xy,Ne.symm wy]
  obtain ⟨G,hG,yG,ge⟩ := other_edge (parity y) hE yE
  obtain ⟨z,zy,g⟩ := pair_through (edges G hG) yG
  have zx : z ≠ x := by
    intro eq
    apply ge
    calc
      G = {y,z} := g
      _ = {y,x} := by rw [eq]
      _ = {x,y} := Finset.pair_comm y x
      _ = E := e.symm
  have xG : x ∉ G := by simp [g,xy,Ne.symm zx]
  have fg : F ≠ G := by intro eq; exact xG (eq ▸ xF)
  let Q : Finset Edge := {E,F,G}
  have qsz : Q.card = 3 := by simp [Q,Ne.symm fe,Ne.symm ge,fg]
  obtain ⟨H,hH,hq⟩ := Finset.exists_mem_notMem_of_card_lt_card (show Q.card < P.card by omega)
  have he : H ≠ E := fun a => hq (by simp [Q,a])
  have hf : H ≠ F := fun a => hq (by simp [Q,a])
  have hg : H ≠ G := fun a => hq (by simp [Q,a])
  have allP : P = insert H Q := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro J hj
      simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> assumption
    · simp [hq,qsz,four]
  have xH : x ∉ H := by
    intro hx
    have val : degree P x = 3 := by
      simp [degree,allP,Q,Finset.filter_insert,filter_one,hx,xE,xF,xG,he,hf,Ne.symm fe]
    obtain ⟨k,eq⟩ := parity x
    omega
  have yH : y ∉ H := by
    intro hy
    have val : degree P y = 3 := by
      simp [degree,allP,Q,Finset.filter_insert,filter_one,hy,yE,yF,yG,he,hg,Ne.symm ge]
    obtain ⟨k,eq⟩ := parity y
    omega
  have sub : H ⊆ ({w,z} : Edge) := by
    intro t ht
    by_contra outside
    have tw : t ≠ w := fun a => outside (by simp [a])
    have tz : t ≠ z := fun a => outside (by simp [a])
    have tx : t ≠ x := fun a => xH (a ▸ ht)
    have ty : t ≠ y := fun a => yH (a ▸ ht)
    have tE : t ∉ E := by simp [e,tx,ty]
    have tF : t ∉ F := by simp [f,tx,tw]
    have tG : t ∉ G := by simp [g,ty,tz]
    have val : degree P t = 1 := by
      simp [degree,allP,Q,Finset.filter_insert,filter_one,ht,tE,tF,tG]
    obtain ⟨k,eq⟩ := parity t
    omega
  have hHsz := edges H hH
  have wz : w ≠ z := by
    rintro rfl
    have n := Finset.card_le_card sub
    simp at n
    omega
  have hh : H = {w,z} := Finset.eq_of_subset_of_card_le sub (by simp [wz,hHsz])
  refine ⟨w,x,y,z,?_,?_⟩
  · simp [wx,wy,wz,xy,Ne.symm zx,Ne.symm zy]
  · ext J
    simp only [allP,Q,hh,e,f,g,Finset.mem_insert,Finset.mem_singleton]
    rw [Finset.pair_comm w x,Finset.pair_comm z w]
    tauto

private theorem sep {A B : Edge} {x : Point} (h : x ∈ A) (n : x ∉ B) : A ≠ B :=
  fun eq => n (eq ▸ h)

/-- Every endpoint of an edge of the four-cycle has degree exactly two. -/
theorem endpointDegree (P : Finset Edge) (four : P.card = 4)
    (edges : ∀ E ∈ P, E.card = 2) (parity : ∀ x, Even (degree P x)) :
    ∀ E ∈ P, ∀ v ∈ E, degree P v = 2 := by
  obtain ⟨a,b,c,d,distinct,rfl⟩ := pairCycle P four edges parity
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil,and_true] at distinct
  have ab : a ≠ b := by tauto
  have ac : a ≠ c := by tauto
  have ad : a ≠ d := by tauto
  have bc : b ≠ c := by tauto
  have bd : b ≠ d := by tauto
  have cd : c ≠ d := by tauto
  have firstLast : ({a,b} : Edge) ≠ {d,a} := sep (x:=b) (by simp) (by simp [bd,ab.symm])
  have firstSecond : ({a,b} : Edge) ≠ {b,c} := sep (x:=a) (by simp) (by simp [ab,ac])
  have secondThird : ({b,c} : Edge) ≠ {c,d} := sep (x:=b) (by simp) (by simp [bc,bd])
  have thirdLast : ({c,d} : Edge) ≠ {d,a} := sep (x:=c) (by simp) (by simp [cd,ac.symm])
  intro E he v hv
  have vertices : v = a ∨ v = b ∨ v = c ∨ v = d := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with h | h | h | h <;> rw [h] at hv <;>
      simp only [Finset.mem_insert,Finset.mem_singleton] at hv <;> tauto
  rcases vertices with h | h | h | h <;> subst v <;>
    simp [degree,Finset.filter_insert,filter_one,ab,ac,ad,bc,bd,cd,
      ab.symm,ac.symm,ad.symm,bc.symm,bd.symm,cd.symm,
      firstLast,firstSecond,secondThird,thirdLast]

/-- The opposite corners of the uncovered four-cycle have pair-degree two,
and their diagonal is available to a triple under pair coverage. -/
theorem uncoveredDiagonal (P : Finset Edge) (four : P.card = 4)
    (edges : ∀ E ∈ P, E.card = 2) (parity : ∀ x, Even (degree P x)) :
    ∃ a c : Point, a ≠ c ∧ degree P a = 2 ∧ degree P c = 2 ∧ ({a,c} : Edge) ∉ P := by
  obtain ⟨a,b,c,d,distinct,rfl⟩ := pairCycle P four edges parity
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil,and_true] at distinct
  have ab : a ≠ b := by tauto
  have ac : a ≠ c := by tauto
  have ad : a ≠ d := by tauto
  have bc : b ≠ c := by tauto
  have bd : b ≠ d := by tauto
  have cd : c ≠ d := by tauto
  have firstLast : ({a,b} : Edge) ≠ {d,a} := sep (x:=b) (by simp) (by simp [bd,ab.symm])
  have secondThird : ({b,c} : Edge) ≠ {c,d} := sep (x:=b) (by simp) (by simp [bc,bd])
  have diag1 : ({a,c} : Edge) ≠ {a,b} := sep (x:=c) (by simp) (by simp [ac.symm,bc.symm])
  have diag2 : ({a,c} : Edge) ≠ {b,c} := sep (x:=a) (by simp) (by simp [ab,ac])
  have diag3 : ({a,c} : Edge) ≠ {c,d} := sep (x:=a) (by simp) (by simp [ac,ad])
  have diag4 : ({a,c} : Edge) ≠ {d,a} := sep (x:=c) (by simp) (by simp [cd,ac.symm])
  refine ⟨a,c,ac,?_,?_,?_⟩
  · simp [degree,Finset.filter_insert,filter_one,ab,ac,ad,firstLast]
  · simp [degree,Finset.filter_insert,filter_one,ac.symm,bc.symm,cd,secondThird]
  · simp [diag1,diag2,diag3,diag4]

#print axioms pairCycle
#print axioms endpointDegree
#print axioms uncoveredDiagonal
end E19Seventeen
