import RestoreComponent

namespace Ramsey552.RestoreCases
open Ramsey552.RestoreComponent

/-- The full half-edge matching gadget. Ports have fixed external partners
and every dummy is joined to all ports at the same original vertex. -/
structure Gadget (V P Q : Type) where
  atPort : P → V
  atDummy : Q → V
  opposite : P → P
  involution : ∀ p, opposite (opposite p) = p
  external : ∀ p, atPort (opposite p) ≠ atPort p

variable {V P Q : Type}
abbrev Tok (P Q : Type) := Sum P Q

def Adj (G : Gadget V P Q) : Tok P Q → Tok P Q → Prop
  | .inl p, .inl t => G.opposite p = t
  | .inl p, .inr q => G.atPort p = G.atDummy q
  | .inr q, .inl p => G.atDummy q = G.atPort p
  | .inr _, .inr _ => False

theorem adjSymm (G : Gadget V P Q) (a b : Tok P Q) (h : Adj G a b) : Adj G b a := by
  cases a with
  | inl p =>
    cases b with
    | inl t => change G.opposite p = t at h; subst t; exact G.involution p
    | inr q => exact h.symm
  | inr q => cases b with
    | inl p => exact h.symm
    | inr _ => exact h

abbrev Live (s : Tok P Q → Prop) := {x // s x}

def Residual (G : Gadget V P Q) (s : Tok P Q → Prop) (x y : Live s) := Adj G x.val y.val

def Link (G : Gadget V P Q) (s : Tok P Q → Prop) (a : Tok P Q) (x : Live s) := Adj G a x.val

/-- A finite list of actual neighboring vertices meeting every connected
component that touches the restored token. -/
structure Anchors (G : Gadget V P Q) (s : Tok P Q → Prop) (a : Tok P Q)
    (n : Nat) where
  representatives : List (Live s)
  bound : representatives.length ≤ n
  incident : ∀ r ∈ representatives, Link G s a r
  covers : ∀ x, Link G s a x → ∃ r ∈ representatives, Walk (Residual G s) r x

private theorem append {X : Type} {E : X → X → Prop} {a b c : X} (h : Walk E a b) (j : Walk E b c) :
    Walk E a c := by
  induction j with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

/-- These representatives classify all touched vertices, including those
reachable only through other vertices of the same surviving component. -/
theorem anchorComponents (G : Gadget V P Q) (s : Tok P Q → Prop) (a : Tok P Q) (n : Nat)
    (A : Anchors G s a n) (x : Live s) :
    Touched (Residual G s) (Link G s a) x ↔
      ∃ r ∈ A.representatives, Walk (Residual G s) r x := by
  constructor
  · rintro ⟨u,hu,w⟩
    obtain ⟨r,hr,p⟩ := A.covers u hu
    exact ⟨r,hr,append p w⟩
  · rintro ⟨r,hr,w⟩
    exact ⟨r,A.incident _ hr,w⟩

/-- S restores a dummy after all local ports have been removed. -/
def sDummy (G : Gadget V P Q) (s : Tok P Q → Prop) (q : Q)
    (noPorts : ∀ p, G.atPort p = G.atDummy q → ¬s (.inl p)) :
    Anchors G s (.inr q) 0 where
  representatives := []
  bound := by simp
  incident := by simp
  covers := by
    intro ⟨x,hx⟩ link
    cases x with
    | inl p => exact False.elim (noPorts p link.symm hx)
    | inr _ => exact False.elim link

/-- Add a port's external partner, when live, to representatives covering
all of the adjacent local dummies. -/
private noncomputable def portAnchors (G : Gadget V P Q) (s : Tok P Q → Prop) (p : P)
    (ps : List (Live s)) (n : Nat) (size : ps.length ≤ n)
    (actual : ∀ r ∈ ps, Link G s (.inl p) r)
    (localCover : ∀ q (hq : s (.inr q)), G.atPort p = G.atDummy q →
      ∃ r ∈ ps, Walk (Residual G s) r ⟨.inr q,hq⟩) :
    Anchors G s (.inl p) (n+1) := by
  classical
  by_cases he : s (.inl (G.opposite p))
  · let e : Live s := ⟨.inl (G.opposite p),he⟩
    refine ⟨e::ps,by simp; omega,?_,?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with eq | hr
      · subst r; exact rfl
      · exact actual r hr
    · intro ⟨x,hx⟩ link
      cases x with
      | inl t =>
        change G.opposite p=t at link
        subst t
        exact ⟨e,by simp,.refl _⟩
      | inr q =>
        obtain ⟨r,hr,path⟩ := localCover q hx link
        exact ⟨r,List.mem_cons_of_mem _ hr,path⟩
  · refine ⟨ps,by omega,actual,?_⟩
    intro ⟨x,hx⟩ link
    cases x with
    | inl t =>
      change G.opposite p=t at link
      subst t
      exact False.elim (he hx)
    | inr q => exact localCover q hx link

/-- T restores a port while all local dummies remain deleted. -/
noncomputable def tPort (G : Gadget V P Q) (s : Tok P Q → Prop) (p : P)
    (noDummies : ∀ q, G.atPort p = G.atDummy q → ¬s (.inr q)) :
    Anchors G s (.inl p) 1 :=
  portAnchors G s p [] 0 (by simp) (by simp)
    (fun q hq eq => False.elim (noDummies q eq hq))

/-- U restores a dummy with a previously surviving dummy and port. Every
neighbor is in the component containing the chosen local port. -/
def uDummy (G : Gadget V P Q) (s : Tok P Q → Prop) (q q₀ : Q) (p₀ : P)
    (hq₀ : s (.inr q₀)) (hp₀ : s (.inl p₀))
    (eqQ : G.atDummy q₀ = G.atDummy q) (eqP : G.atPort p₀ = G.atDummy q) :
    Anchors G s (.inr q) 1 where
  representatives := [⟨.inl p₀,hp₀⟩]
  bound := by simp
  incident := by
    intro r hr
    have eq : r=⟨.inl p₀,hp₀⟩ := List.mem_singleton.mp hr
    subst r; exact eqP.symm
  covers := by
    intro ⟨x,hx⟩ link
    cases x with
    | inr _ => exact False.elim link
    | inl t =>
      refine ⟨⟨.inl p₀,hp₀⟩,by simp,?_⟩
      have first : Residual G s ⟨.inl p₀,hp₀⟩ ⟨.inr q₀,hq₀⟩ := eqP.trans eqQ.symm
      have second : Residual G s ⟨.inr q₀,hq₀⟩ ⟨.inl t,hx⟩ := eqQ.trans link
      exact .tail (.tail (.refl _) first) second

/-- U restores a port. Its local dummies all reach the chosen surviving
dummy through a previously surviving port. Its only remaining potential
neighbor is its unique external counterpart. -/
noncomputable def uPort (G : Gadget V P Q) (s : Tok P Q → Prop) (p p₀ : P) (q₀ : Q)
    (hp₀ : s (.inl p₀)) (hq₀ : s (.inr q₀))
    (eqP : G.atPort p₀ = G.atPort p) (eqQ : G.atDummy q₀ = G.atPort p) :
    Anchors G s (.inl p) 2 := by
  apply portAnchors G s p [⟨.inr q₀,hq₀⟩] 1 (by simp)
  · intro r hr
    have eq : r=⟨.inr q₀,hq₀⟩ := List.mem_singleton.mp hr
    subst r; exact eqQ.symm
  · intro q hq eq
    refine ⟨⟨.inr q₀,hq₀⟩,by simp,?_⟩
    have first : Residual G s ⟨.inr q₀,hq₀⟩ ⟨.inl p₀,hp₀⟩ := eqQ.trans eqP.symm
    have second : Residual G s ⟨.inl p₀,hp₀⟩ ⟨.inr q,hq⟩ := eqP.trans eq
    exact .tail (.tail (.refl _) first) second

#print axioms sDummy
#print axioms tPort
#print axioms uDummy
#print axioms uPort
#print axioms anchorComponents
end Ramsey552.RestoreCases
