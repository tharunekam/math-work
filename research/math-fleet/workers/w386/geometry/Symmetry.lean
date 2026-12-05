import W40Prefix
namespace W386Symmetry
open W40Coloring

def flip (x : Point) : Point := ⟨15 - x.val, by omega⟩
theorem lt_flip {a b : Point} (h : a < b) : flip b < flip a := by
  change 15 - b.val < 15 - a.val
  have h₀ : a.val < b.val := h
  omega

theorem flip_twice (a : Point) : flip (flip a) = a := by
  apply Fin.ext
  change 15 - (15 - a.val) = a.val
  omega

def reflect (h : Coloring) : Coloring := fun a b c => h (flip c) (flip b) (flip a)
theorem reflect_twice (h : Coloring) : reflect (reflect h) = h := by
  funext a b c
  simp [reflect, flip_twice]

theorem packet {h : Coloring} (hp : Packet h) : Packet (reflect h) := by
  intro a b c d ab bc cd
  obtain k := hp (flip d) (flip c) (flip b) (flip a) (lt_flip cd) (lt_flip bc) (lt_flip ab)
  rcases k with ⟨q,r⟩ | ⟨q,r⟩ | ⟨q,r⟩
  · exact Or.inr (Or.inr ⟨r.symm,q.symm⟩)
  · exact Or.inr (Or.inl ⟨r.symm,q.symm⟩)
  · exact Or.inl ⟨r.symm,q.symm⟩

theorem outcome {h : Coloring} (ho : Outcome (reflect h)) : Outcome h := by
  rcases ho with ⟨a,b,c,d,e,ab,bc,cd,de,x,y,z⟩ | ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,w,x,y,z⟩ |
    ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,g1,g2,g3,g4⟩ | ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,g1,g2,g3,g4⟩
  · exact Or.inl ⟨flip e,flip d,flip c,flip b,flip a,lt_flip de,lt_flip cd,lt_flip bc,lt_flip ab,z,y,x⟩
  · exact Or.inr (Or.inl ⟨flip f,flip e,flip d,flip c,flip b,flip a,lt_flip ef,lt_flip de,lt_flip cd,lt_flip bc,lt_flip ab,z,y,x,w⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨flip b,flip a,flip y,flip x,flip v,flip u,lt_flip yb,lt_flip xy,lt_flip ax,lt_flip vb,lt_flip uv,lt_flip au,g2,g1,g4,g3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨flip b,flip a,flip x,flip w,flip v,flip u,lt_flip xb,lt_flip ax,lt_flip wb,lt_flip vw,lt_flip uv,lt_flip au,g1,g4,g3,g2⟩))

def LexOK : List Bool → List Bool → Bool
  | a::as, b::bs => if a == b then LexOK as bs else !a
  | _, _ => true

theorem lex_total (xs ys : List Bool) : LexOK xs ys = true ∨ LexOK ys xs = true := by
  induction xs generalizing ys with
  | nil => simp [LexOK]
  | cons a as ih =>
    cases ys with
    | nil => simp [LexOK]
    | cons b bs => cases a <;> cases b <;> simp [LexOK, ih bs]

def readings (h : Coloring) (ps : List (Point × Point × Point)) : List Bool :=
  ps.map fun p => h p.1 p.2.1 p.2.2

theorem representative (ps : List (Point × Point × Point)) {h : Coloring}
    (hp : Packet h) (hn : ¬ Outcome h) (u : h 6 7 8 = true) (v : h 7 8 9 = true) :
    ∃ k : Coloring, Packet k ∧ ¬ Outcome k ∧ k 6 7 8 = true ∧ k 7 8 9 = true ∧
      LexOK (readings k ps) (readings (reflect k) ps) = true := by
  rcases lex_total (readings h ps) (readings (reflect h) ps) with q | q
  · exact ⟨h,hp,hn,u,v,q⟩
  · refine ⟨reflect h,packet hp,fun z => hn (outcome z),?_,?_,?_⟩
    · exact v
    · exact u
    · simpa [reflect_twice] using q
theorem representative_of (P : Coloring → Prop) (preserve : ∀ z, P z → P (reflect z))
    (ps : List (Point × Point × Point)) {h : Coloring} (given : P h) :
    ∃ k : Coloring, P k ∧ LexOK (readings k ps) (readings (reflect k) ps) = true := by
  rcases lex_total (readings h ps) (readings (reflect h) ps) with q | q
  · exact ⟨h,given,q⟩
  · exact ⟨reflect h,preserve h given,by simpa [reflect_twice] using q⟩

def ChildCounterexample (s : Bool) (h : Coloring) : Prop :=
  Packet h ∧ ¬ Outcome h ∧ h 6 7 8 = true ∧ h 7 8 9 = true ∧ h 5 6 7 = false ∧
  h 8 9 10 = false ∧ h 2 3 4 = s ∧ h 11 12 13 = s

theorem child_preserved {s : Bool} (h : Coloring) (given : ChildCounterexample s h) :
    ChildCounterexample s (reflect h) := by
  rcases given with ⟨hp,hn,a,b,c,d,e,f⟩
  exact ⟨packet hp,fun z => hn (outcome z),b,a,d,c,f,e⟩

theorem child_representative (s : Bool) (ps : List (Point × Point × Point)) {h : Coloring}
    (given : ChildCounterexample s h) :
    ∃ k : Coloring, ChildCounterexample s k ∧ LexOK (readings k ps) (readings (reflect k) ps) = true :=
  representative_of (ChildCounterexample s) child_preserved ps given
end W386Symmetry
#print axioms W386Symmetry.representative

#print axioms W386Symmetry.child_representative
