import W40SemanticBase

/-! Reversing the sixteen indices preserves the packet condition and each of the four outcomes. -/
namespace W40Reflection
open W40Coloring

def flip (i : Point) : Point := ⟨15 - i.val, by omega⟩

theorem flip_order {a b : Point} (h : a < b) : flip b < flip a := by
  change 15 - b.val < 15 - a.val
  have h' : a.val < b.val := h
  omega

theorem flip_twice (a : Point) : flip (flip a) = a := by
  apply Fin.ext
  change 15 - (15 - a.val) = a.val
  omega

def mirror (h : Coloring) : Coloring := fun a b c => h (flip c) (flip b) (flip a)

theorem mirror_twice (h : Coloring) : mirror (mirror h) = h := by
  funext a b c
  simp only [mirror, flip_twice]

theorem mirror_packet {h : Coloring} (p : Packet h) : Packet (mirror h) := by
  intro a b c d ab bc cd
  rcases p (flip d) (flip c) (flip b) (flip a) (flip_order cd) (flip_order bc) (flip_order ab)
    with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact Or.inr (Or.inr ⟨y.symm, x.symm⟩)
  · exact Or.inr (Or.inl ⟨y.symm, x.symm⟩)
  · exact Or.inl ⟨y.symm, x.symm⟩

theorem outcome_of_mirror {h : Coloring} (o : Outcome (mirror h)) : Outcome h := by
  rcases o with t | t | t | t
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,x,y,z⟩ := t
    exact Or.inl ⟨flip e, flip d, flip c, flip b, flip a,
      flip_order de, flip_order cd, flip_order bc, flip_order ab, z,y,x⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,x,y,z,w⟩ := t
    exact Or.inr (Or.inl ⟨flip f, flip e, flip d, flip c, flip b, flip a,
      flip_order ef, flip_order de, flip_order cd, flip_order bc, flip_order ab, w,z,y,x⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,p,q,r,s⟩ := t
    exact Or.inr (Or.inr (Or.inl ⟨flip b, flip a, flip y, flip x, flip v, flip u,
      flip_order yb, flip_order xy, flip_order ax, flip_order vb, flip_order uv, flip_order au,
      q,p,s,r⟩))
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,p,q,r,s⟩ := t
    exact Or.inr (Or.inr (Or.inr ⟨flip b, flip a, flip x, flip w, flip v, flip u,
      flip_order xb, flip_order ax, flip_order wb, flip_order vw, flip_order uv, flip_order au,
      p,s,r,q⟩))

end W40Reflection

#print axioms W40Reflection.mirror_packet
#print axioms W40Reflection.outcome_of_mirror
