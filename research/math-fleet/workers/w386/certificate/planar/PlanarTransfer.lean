import PlanarComplete
namespace W386Planar

/-- Two colorings agree on the increasing triples that occur in all four outcomes. -/
def Agree (g h : Coloring) : Prop :=
  ∀ a b c : Point, a < b → b < c → g a b c = h a b c

theorem transferPacket {g h : Coloring} (same : Agree g h) (good : Packet g) : Packet h := by
  intro a b c d ab bc cd
  rw [← same a b c ab bc, ← same a b d ab (Nat.lt_trans bc cd),
    ← same a c d (Nat.lt_trans ab bc) cd, ← same b c d bc cd]
  exact good a b c d ab bc cd

theorem transferNegative {g h : Coloring} {a b c d e : Point} (same : Agree g h)
    (good : NegativeFive g a b c d e) : NegativeFive h a b c d e := by
  obtain ⟨ab,bc,cd,de,rest⟩ := good
  refine ⟨ab,bc,cd,de,?_⟩
  have ac := Nat.lt_trans ab bc
  have ad := Nat.lt_trans ac cd
  have bd := Nat.lt_trans bc cd
  have be := Nat.lt_trans bd de
  have ce := Nat.lt_trans cd de
  rw [← same a b c ab bc, ← same a b d ab bd, ← same a b e ab be,
    ← same a c d ac cd, ← same a c e ac ce, ← same a d e ad de,
    ← same b c d bc cd, ← same b c e bc ce, ← same b d e bd de, ← same c d e cd de]
  exact rest

theorem transferAvoids {g h : Coloring} (same : Agree g h) (good : ¬ Outcome g) : ¬ Outcome h := by
  intro s
  apply good
  rcases s with five | six | fourFour | threeFive
  · obtain ⟨a,b,c,d,e,ab,bc,cd,de,u,v,w⟩ := five
    exact Or.inl ⟨a,b,c,d,e,ab,bc,cd,de,(same a b c ab bc).trans u,
      (same b c d bc cd).trans v,(same c d e cd de).trans w⟩
  · obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,u,v,w,z⟩ := six
    exact Or.inr (Or.inl ⟨a,b,c,d,e,f,ab,bc,cd,de,ef,(same a b c ab bc).trans u,
      (same b c d bc cd).trans v,(same c d e cd de).trans w,(same d e f de ef).trans z⟩)
  · obtain ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,l,m,n,o⟩ := fourFour
    exact Or.inr (Or.inr (Or.inl ⟨a,b,x,y,u,v,ax,xy,yb,au,uv,vb,
      (same a x y ax xy).trans l,(same x y b xy yb).trans m,
      (same a u v au uv).trans n,(same u v b uv vb).trans o⟩))
  · obtain ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,l,m,n,o⟩ := threeFive
    exact Or.inr (Or.inr (Or.inr ⟨a,b,x,u,v,w,ax,xb,au,uv,vw,wb,
      (same a x b ax xb).trans l,(same a u v au uv).trans m,
      (same u v w uv vw).trans n,(same v w b vw wb).trans o⟩))

theorem modelProperties (i : Model) : Packet (model i) ∧
    (∃ a b c d e, NegativeFive (model i) a b c d e) ∧ ¬ Outcome (model i) := by
  let checks : Checks := ⟨pairOK,threeOK,fourOK,fiveOK,noNegativeSix⟩
  exact ⟨packet checks i,hasNegativeFive i,avoids checks i⟩

end W386Planar
