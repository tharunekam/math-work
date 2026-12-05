import W386H1TT
import W386H1FTStep18
namespace W386EndpointSymmetry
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


/-- With these four original signs, any true member of the reflected inner pair already gives the outcome. -/
theorem either_inner (g : Coloring) (hp : Packet g)
    (a : g 6 7 8 = true) (b : g 7 8 9 = true)
    (e : g 2 3 4 = false) (f : g 11 12 13 = false)
    (hit : g 4 6 8 = true ∨ g 7 9 11 = true) : Outcome g := by
  cases left : g 4 6 8 with
  | false =>
    have right : g 7 9 11 = true := by rcases hit with l|r <;> simp_all
    exact W386H1FT.endpoint g hp a b e f left right
  | true =>
    cases right : g 7 9 11 with
    | true => exact W386H1TT.endpoint g hp a b e f left right
    | false => exact outcome (W386H1FT.endpoint (reflect g) (packet hp) b a f e right left)

theorem both_false {g : Coloring} (hp : Packet g)
    (a : g 6 7 8 = true) (b : g 7 8 9 = true)
    (e : g 2 3 4 = false) (f : g 11 12 13 = false) (absent : ¬Outcome g) :
    g 4 6 8 = false ∧ g 7 9 11 = false := by
  constructor
  · cases h : g 4 6 8 with
    | false => rfl
    | true => exact (absent (either_inner g hp a b e f (Or.inl h))).elim
  · cases h : g 7 9 11 with
    | false => rfl
    | true => exact (absent (either_inner g hp a b e f (Or.inr h))).elim

#print axioms either_inner
#print axioms both_false
end W386EndpointSymmetry
