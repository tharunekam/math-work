import W868Draft.EndpointQuotient

namespace W868.DirectedPattern

open SimpleGraph

private def triangle {V : Type*} {G : SimpleGraph V} (e f g : G.edgeSet) : Prop :=
  ∃ x y z : V, (e : Sym2 V) = s(x,y) ∧ (f : Sym2 V) = s(y,z) ∧ (g : Sym2 V) = s(z,x)

private theorem unique_first {V : Type*} {G : SimpleGraph V} {e e' f g : G.edgeSet}
    (one : triangle e f g) (two : triangle e' f g) : e = e' := by
  obtain ⟨x,y,z,ex,fy,gz⟩ := one
  obtain ⟨u,v,w,eu,fv,gw⟩ := two
  have xy : G.Adj x y := show s(x,y) ∈ G.edgeSet from ex ▸ e.property
  have yz : G.Adj y z := show s(y,z) ∈ G.edgeSet from fy ▸ f.property
  have zx : G.Adj z x := show s(z,x) ∈ G.edgeSet from gz ▸ g.property
  have a := Sym2.eq_iff.mp (fy.symm.trans fv)
  have b := Sym2.eq_iff.mp (gz.symm.trans gw)
  apply Subtype.ext
  rw [ex,eu,Sym2.eq_iff]
  have hxy := xy.ne
  have hyz := yz.ne
  have hzx := zx.ne
  grind

private theorem first_ne_second {V : Type*} {G : SimpleGraph V} {e f g : G.edgeSet}
    (one : triangle e f g) : e ≠ f := by
  obtain ⟨x,y,z,ex,fy,gz⟩ := one
  have xy : G.Adj x y := show s(x,y) ∈ G.edgeSet from ex ▸ e.property
  have zx : G.Adj z x := show s(z,x) ∈ G.edgeSet from gz ▸ g.property
  intro eq
  have sides := Sym2.eq_iff.mp ((ex.symm.trans (congrArg Subtype.val eq)).trans fy)
  rcases sides with h | h
  · exact xy.ne h.1
  · exact zx.ne h.1.symm

/-- Eight directed-triangle constraints extracted from the 23-tuple
construction of Komjáth, Constructions of infinite graphs with Ramsey
property, Theorem 8. Vertices are the eleven translates indexed 0 through 10. -/
def pattern (a b c : Fin 11) : Prop :=
  ∃ i : Fin 4, b.val = i.val + 4 ∧ c.val = i.val + 7 ∧
    (a.val = i.val ∨ a.val = i.val + 1)

/-- No simple graph realizes all eight triples, even if labels can coincide. -/
theorem impossible {V : Type*} (G : SimpleGraph V) (e : Fin 11 → G.edgeSet)
    (realizes : ∀ a b c, pattern a b c → triangle (e a) (e b) (e c)) : False := by
  have pairs (i : Fin 4) : e ⟨i.val,by omega⟩ = e ⟨i.val+1,by omega⟩ := by
    let b : Fin 11 := ⟨i.val+4,by omega⟩
    let c : Fin 11 := ⟨i.val+7,by omega⟩
    exact unique_first
      (realizes _ b c ⟨i,rfl,rfl,Or.inl rfl⟩)
      (realizes _ b c ⟨i,rfl,rfl,Or.inr rfl⟩)
  have t := realizes 0 4 7 ⟨0,rfl,rfl,Or.inl rfl⟩
  exact first_ne_second t (((pairs 0).trans (pairs 1)).trans ((pairs 2).trans (pairs 3)))

theorem fails_finite_realization : ¬ Erdos595Research.EndpointQuotient.Realizable pattern := by
  rintro ⟨n,G,_,e,realizes⟩
  exact impossible G e realizes

end W868.DirectedPattern

#print axioms W868.DirectedPattern.fails_finite_realization
