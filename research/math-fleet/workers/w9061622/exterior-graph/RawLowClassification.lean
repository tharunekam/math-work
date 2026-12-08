module

public import RawTwoExteriorFamily
public import LowHostExclusion
public import CubicHostIsomorphism
public import CubicHostClassification

@[expose] public section

namespace Erdos552.RawSquareHost

open ExteriorGraph

private theorem counted_three {n : Nat} (G : Graph n) (u : Fin n) (h : degree G u=3) :
    HostCubic.degreeThree (fun a b => G.edge a b=true) u := by
  let ns := (List.finRange n).filter (G.edge u)
  have length (l : List (Fin n)) : onList (adjacency G u) l=(l.filter (G.edge u)).length := by
    induction l with
    | nil => rfl
    | cons x l ih => cases e : G.edge u x <;> simp [adjacency,onList,e,ih,Nat.add_comm]
  have len : ns.length=3 := (length _).symm.trans h
  have triple {A : Type} (l : List A) (sz : l.length=3) : ∃ a b c,l=[a,b,c] := by
    cases l with
    | nil => simp at sz
    | cons a l =>
      cases l with
      | nil => simp at sz
      | cons b l =>
        cases l with
        | nil => simp at sz
        | cons c l =>
          have empty : l=[] := List.length_eq_zero_iff.mp (by simpa using sz)
          exact ⟨a,b,c,by rw [empty]⟩
  obtain ⟨a,b,c,eq⟩ := triple ns len
  have nd : ns.Nodup := List.Pairwise.filter _ (List.nodup_finRange _)
  rw [eq] at nd
  have distinct : (a≠b ∧ a≠c) ∧ b≠c := by simpa using nd
  refine ⟨a,b,c,distinct.1.1,distinct.1.2,distinct.2,?_⟩
  intro v
  have mem : v∈ns ↔ G.edge u v=true := by simp [ns]
  rw [eq] at mem
  simpa using mem.symm

private theorem six_le {p s q : Nat} (F : Family p s q) (hp : 0<p) : 6≤s := by
  obtain ⟨B⟩ := six_boundary_exists F ⟨0,hp⟩
  have nd : ((List.finRange 6).map B.point).Nodup :=
    List.Pairwise.map _ (fun _ _ ne e => ne (B.injective e)) (List.nodup_finRange _)
  have bound := nd.length_le_of_subset (l₂:=List.finRange s) (fun {_} _ => List.mem_finRange _)
  simpa using bound

/-- A nonempty raw odd two-exterior family with any marked degree at most
eight consists of one square. Its entire host is isomorphic to one of the
two explicit cubic-square models. -/
theorem raw_low_family_classification {p s : Nat} (T : TwoExterior p s) (hp : 0<p)
    (small : ∃ i a, degree T.graph (Fin.castAdd s (T.label i a))≤8) :
    p=1 ∧ (s=6 ∨ s=7) ∧
      (HostCubic.IsModel (fun u v => T.graph.edge u v=true) 10 ∨
       HostCubic.IsModel (fun u v => T.graph.edge u v=true) 11) := by
  obtain ⟨q,even,avg,F,_,_⟩ := normalize_two_exterior T hp
  obtain ⟨i,a,h⟩ := small
  rw [avg] at h
  have qzero : q=0 := by
    by_cases z : q=0
    · exact z
    · exact False.elim (host_degree_five_or_seven_impossible F hp (by omega))
  subst q
  let core (b : Fin 4) := Fin.castAdd s (T.label i b)
  let E (u v : Fin (4*p+s)) := T.graph.edge u v=true
  have symm (u v : Fin (4*p+s)) (h : E u v) : E v u := (T.graph.symm v u).trans h
  have loops (u : Fin (4*p+s)) : ¬ E u u := by simp [E,T.graph.loopless]
  have inj : HostCubic.Injective core := fun {_ _} e => T.injective i (Fin.ext (congrArg (fun z : Fin (4*p+s) => z.val) e))
  have d (b : Fin 4) : HostCubic.degreeThree E (core b) := counted_three T.graph _ (avg i b)
  have order := HostCubic.cubic_leave_cycle_order E symm loops T.graph.square core inj (T.whole i) d
  have iso := HostCubic.cubic_leave_cycle_is_model E symm loops T.graph.square core inj (T.whole i) d
  have bound := six_le F hp
  exact ⟨by omega,by omega,iso⟩

#print axioms raw_low_family_classification

end Erdos552.RawSquareHost
