import TerminalPairs
import CloudContraction

namespace Ramsey552.CoreEmbedding
open Ramsey552.RestoreComponent Ramsey552.RestoreCases Ramsey552.NormalizeCuts
open Ramsey552.TerminalPairs Ramsey552.CloudContraction

variable {V P Q : Type} (G : Gadget V P Q) (start : Tok P Q → Prop)

abbrev U := {v : V // kind G start v = .u}
abbrev Ports (i : U G start) := {p : P // G.atPort p = i.val}
abbrev Dummies (i : U G start) := {q : Q // G.atDummy q = i.val}
abbrev Leaves (i : U G start) :=
  {p : P // kind G start (G.atPort p) = .t ∧ G.atPort (G.opposite p) = i.val}
abbrev Core := Vertex (Ports G start) (Dummies G start) (Leaves G start)

def attach (i : U G start) (r : Leaves G start i) : Ports G start i :=
  ⟨G.opposite r.val,r.property.2⟩
def crossing (i j : U G start) (p : Ports G start i) (q : Ports G start j) : Prop :=
  G.opposite p.val = q.val

abbrev Internal := CoreEdge (Q:=Dummies G start) (attach G start) (crossing G start)

def embed : Core G start → Live (target G start)
  | ⟨i,.port p⟩ => ⟨.inl p.val,by simp [target,p.property,i.property]⟩
  | ⟨i,.dummy q⟩ => ⟨.inr q.val,by simp [target,q.property,i.property]⟩
  | ⟨_,.leaf r⟩ => ⟨.inl r.val,by simp [target,r.property.1]⟩

private theorem inPort {i : U G start} (p : Ports G start i) :
    kind G start (G.atPort p.val) = .u := by rw [p.property]; exact i.property

private theorem inDummy {i : U G start} (q : Dummies G start i) :
    kind G start (G.atDummy q.val) = .u := by rw [q.property]; exact i.property

private theorem portTag {i j : U G start} (p : Ports G start i) (q : Dummies G start j)
    (e : G.atPort p.val=G.atDummy q.val) : i=j :=
  Subtype.ext (p.property.symm.trans (e.trans q.property))

private theorem leafTag {i j : U G start} (p : Ports G start i) (r : Leaves G start j)
    (e : p.val=G.opposite r.val) : i=j :=
  Subtype.ext (p.property.symm.trans ((congrArg G.atPort e).trans r.property.2))

/-- The full induced residual has exactly the explicitly prescribed local,
pendant, and crossing edges between embedded core tokens. -/
theorem embedAdj (x y : Core G start) :
    Residual G (target G start) (embed G start x) (embed G start y) ↔ Internal G start x y := by
  constructor
  · rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    intro e
    cases x with
    | port p =>
      cases y with
      | port q => exact .pp _ _ _ _ e
      | dummy q =>
        have ij := portTag G start p q e
        subst j
        exact .pd _ _ _
      | leaf r =>
        change G.opposite p.val=r.val at e
        have pr : p.val=G.opposite r.val := (G.involution p.val).symm.trans (congrArg G.opposite e)
        have ij := leafTag G start p r pr
        subst j
        have eq : p=attach G start i r := Subtype.ext pr
        rw [eq]; exact .pl _ _
    | dummy q =>
      cases y with
      | port p =>
        have ij := portTag G start p q e.symm
        subst j
        exact .dp _ _ _
      | dummy _ => exact False.elim e
      | leaf r =>
        change G.atDummy q.val=G.atPort r.val at e
        have eq := congrArg (kind G start) e
        rw [inDummy G start q,r.property.1] at eq
        contradiction
    | leaf r =>
      cases y with
      | port p =>
        change G.opposite r.val=p.val at e
        have ij := leafTag G start p r e.symm
        subst j
        have eq : p=attach G start i r := Subtype.ext e.symm
        rw [eq]; exact .lp _ _
      | dummy q =>
        change G.atPort r.val=G.atDummy q.val at e
        have eq := congrArg (kind G start) e
        rw [r.property.1,inDummy G start q] at eq
        contradiction
      | leaf s =>
        change G.opposite r.val=s.val at e
        have eq := congrArg (fun p => kind G start (G.atPort p)) e
        change kind G start (G.atPort (G.opposite r.val))=kind G start (G.atPort s.val) at eq
        rw [r.property.2,i.property,s.property.1] at eq
        contradiction
  · intro e
    cases e with
    | pd i p q => exact p.property.trans q.property.symm
    | dp i q p => exact q.property.trans p.property.symm
    | lp i r => exact rfl
    | pl i r => exact G.involution r.val
    | pp i j p q h => exact h

/-- Every neighbor in the full residual of a token in the U core is
represented by a U core token, including T-side leaves. -/
theorem closed (x : Core G start) (z : Live (target G start))
    (e : Residual G (target G start) (embed G start x) z) :
    ∃ y : Core G start, embed G start y=z := by
  rcases x with ⟨i,x⟩
  rcases z with ⟨z,hz⟩
  cases x with
  | port p =>
    cases z with
    | inr q =>
      change G.atPort p.val=G.atDummy q at e
      exact ⟨⟨i,.dummy ⟨q,e.symm.trans p.property⟩⟩,rfl⟩
    | inl q =>
      change G.opposite p.val=q at e
      cases tag : kind G start (G.atPort q) with
      | s => exact False.elim (hz tag)
      | t =>
        have back : G.opposite q=p.val := (congrArg G.opposite e).symm.trans (G.involution p.val)
        exact ⟨⟨i,.leaf ⟨q,tag,(congrArg G.atPort back).trans p.property⟩⟩,rfl⟩
      | u => exact ⟨⟨⟨G.atPort q,tag⟩,.port ⟨q,rfl⟩⟩,rfl⟩
  | dummy q =>
    cases z with
    | inr _ => exact False.elim e
    | inl p =>
      change G.atDummy q.val=G.atPort p at e
      exact ⟨⟨i,.port ⟨p,e.symm.trans q.property⟩⟩,rfl⟩
  | leaf r =>
    have hit := (tNeighbors G start r.val r.property.1 ⟨z,hz⟩).mp e
    refine ⟨⟨i,.port (attach G start i r)⟩,Subtype.ext ?_⟩
    exact hit.symm


/-- The embedding retains the original token, and its original owner or
the owner of its opposite recovers its unique U index. -/
theorem embedInjective (x y : Core G start) (he : embed G start x = embed G start y) : x=y := by
  have h := congrArg (fun z : Live (target G start) => z.val) he
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  cases x with
  | port p =>
    cases y with
    | port q =>
      have e : p.val=q.val := Sum.inl.inj h
      have ij : i=j := Subtype.ext (p.property.symm.trans ((congrArg G.atPort e).trans q.property))
      subst j
      have pq : p=q := Subtype.ext e
      cases pq; rfl
    | dummy _ => cases h
    | leaf r =>
      have e : p.val=r.val := Sum.inl.inj h
      have eq := congrArg (fun p => kind G start (G.atPort p)) e
      change kind G start (G.atPort p.val)=kind G start (G.atPort r.val) at eq
      rw [inPort G start p,r.property.1] at eq
      contradiction
  | dummy q =>
    cases y with
    | port _ => cases h
    | dummy z =>
      have e : q.val=z.val := Sum.inr.inj h
      have ij : i=j := Subtype.ext (q.property.symm.trans ((congrArg G.atDummy e).trans z.property))
      subst j
      have qz : q=z := Subtype.ext e
      cases qz; rfl
    | leaf _ => cases h
  | leaf r =>
    cases y with
    | port p =>
      have e : r.val=p.val := Sum.inl.inj h
      have eq := congrArg (fun p => kind G start (G.atPort p)) e
      change kind G start (G.atPort r.val)=kind G start (G.atPort p.val) at eq
      rw [r.property.1,inPort G start p] at eq
      contradiction
    | dummy _ => cases h
    | leaf z =>
      have e : r.val=z.val := Sum.inl.inj h
      have atEq := congrArg (fun p => G.atPort (G.opposite p)) e
      have ij : i=j := Subtype.ext (r.property.2.symm.trans (atEq.trans z.property.2))
      subst j
      have rz : r=z := Subtype.ext e
      cases rz; rfl

/-- A full residual walk starting at a core token stays inside the
represented core, with a path to the actual reached token. -/
theorem liftWalk (x : Core G start) {z : Live (target G start)}
    (h : Walk (Residual G (target G start)) (embed G start x) z) :
    ∃ y, embed G start y=z ∧ Walk (Internal G start) x y := by
  induction h with
  | refl => exact ⟨x,rfl,.refl _⟩
  | tail h e ih =>
    obtain ⟨y,hy,w⟩ := ih
    rw [← hy] at e
    obtain ⟨v,hv⟩ := closed G start y _ e
    rw [← hv] at e
    exact ⟨v,hv,.tail w ((embedAdj G start y v).mp e)⟩

/-- Full residual reachability is exactly the typed U-core reachability. -/
theorem fullReachability (x y : Core G start) :
    Walk (Residual G (target G start)) (embed G start x) (embed G start y) ↔
      Walk (Internal G start) x y := by
  constructor
  · intro h
    obtain ⟨w,eq,p⟩ := liftWalk G start x h
    rw [embedInjective G start w y eq] at p
    exact p
  · intro h
    induction h with
    | refl => exact .refl _
    | tail h e ih => exact .tail ih ((embedAdj G start _ _).mpr e)

#print axioms embedInjective
#print axioms liftWalk
#print axioms fullReachability

#print axioms embedAdj
#print axioms closed
end Ramsey552.CoreEmbedding
