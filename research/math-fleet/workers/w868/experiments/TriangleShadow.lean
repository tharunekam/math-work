import OMAReductions.R_Erdos595_erdos_595_R2

namespace Erdos595Research.TriangleShadow

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- The two edges occur together in a triangle. -/
def Together (G : SimpleGraph V) (e f : Sym2 V) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj z x ∧ e = s(x,y) ∧ f = s(y,z)

private theorem noFourVertices (hG : G.CliqueFree 4) {a b c d : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : G.Adj b c) (bd : G.Adj b d) (cd : G.Adj c d) : False := by
  let v : Fin 4 → V := ![a,b,c,d]
  have adj (i j : Fin 4) (ne : i ≠ j) : G.Adj (v i) (v j) := by
    have ba := ab.symm
    have ca := ac.symm
    have da := ad.symm
    have cb := bc.symm
    have db := bd.symm
    have dc := cd.symm
    fin_cases i <;> fin_cases j <;> simp_all [v]
  let h : completeGraph (Fin 4) →g G := ⟨v, fun {i j} ne => adj i j ne⟩
  have inj : Function.Injective v := fun i j e => by
    by_contra ne
    exact (adj i j ne).ne e
  exact (cliqueFree_iff.mp hG).false (h.toCopy inj)

private theorem togetherEndpoints {a b p q : V} (h : Together G s(a,b) s(p,q)) :
    G.Adj p q ∧
    ((a = p ∧ G.Adj b q) ∨ (a = q ∧ G.Adj b p) ∨
     (b = p ∧ G.Adj a q) ∨ (b = q ∧ G.Adj a p)) := by
  obtain ⟨x,y,z,xy,yz,zx,e,f⟩ := h
  have zy := yz.symm
  have xz := zx.symm
  rcases Sym2.eq_iff.mp e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases Sym2.eq_iff.mp f with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

private theorem different {e f : Sym2 V} (h : Together G e f) : e ≠ f := by
  obtain ⟨x,y,z,xy,yz,zx,rfl,rfl⟩ := h
  intro eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact xy.ne h.1
  · exact zx.ne h.1.symm

/-- Two co-triangular edges have only one common co-triangular neighbour.
It is the third edge of their triangle. The other possible arrangement is
a three-spoke star, whose three completions would give a four-clique. -/
theorem uniqueThird (hG : G.CliqueFree 4) {x y z : V}
    (xy : G.Adj x y) (yz : G.Adj y z) (zx : G.Adj z x) (e : Sym2 V) :
    Together G s(x,y) e → Together G s(y,z) e → e = s(z,x) := by
  refine Sym2.inductionOn e (fun p q => ?_)
  intro h₁ h₂
  obtain ⟨pq,h₁⟩ := togetherEndpoints h₁
  obtain ⟨_,h₂⟩ := togetherEndpoints h₂
  have noStar (t : V) (xt : G.Adj x t) (yt : G.Adj y t) (zt : G.Adj z t) : False :=
    noFourVertices hG xy zx.symm xt yz yt zt
  have e₁ := xy.ne
  have e₂ := yz.ne
  have e₃ := zx.ne
  have qp := pq.symm
  rw [Sym2.eq_iff]
  rcases h₁ with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;>
    rcases h₂ with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> grind

/-- In particular, the 2-shadow of any triple system admitting all the
finite tests of reduction R2 cannot contain a copy of K₄. -/
theorem noFourEdges (hG : G.CliqueFree 4) {a b c d : Sym2 V}
    (ab : Together G a b) (ac : Together G a c) (ad : Together G a d)
    (bc : Together G b c) (bd : Together G b d) (cd : Together G c d) : False := by
  obtain ⟨x,y,z,xy,yz,zx,rfl,rfl⟩ := ab
  exact different cd ((uniqueThird hG xy yz zx c ac bc).trans
    (uniqueThird hG xy yz zx d ad bd).symm)

/-- Two labels occur together in some ordered triple, in any of its positions. -/
def PairOccurs {X : Type*} (T : X → X → X → Prop) (a b : X) : Prop :=
  ∃ c, T a b c ∨ T a c b ∨ T b a c ∨ T b c a ∨ T c a b ∨ T c b a

private theorem togetherSymm {e f : Sym2 V} (h : Together G e f) : Together G f e := by
  obtain ⟨x,y,z,xy,yz,zx,rfl,rfl⟩ := h
  exact ⟨z,y,x,yz.symm,xy.symm,zx.symm,Sym2.eq_swap,Sym2.eq_swap⟩

/-- Apply the obstruction directly to a finite test from the registered R2.H1.
The six pairs may have six different witnessing triples, and the label map
is allowed to identify edges. -/
theorem finiteTest {X : Type*} (T : X → X → X → Prop) (S : Finset X)
    (test : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.CliqueFree 4 ∧
      ∃ e : S → G.edgeSet, ∀ a b c : S, T a b c →
        ∃ x y z : Fin n, (e a : Sym2 _) = s(x,y) ∧
          (e b : Sym2 _) = s(y,z) ∧ (e c : Sym2 _) = s(z,x))
    (a b c d : S)
    (pairs : let R := PairOccurs (fun i j k : S => T i j k)
             R a b ∧ R a c ∧ R a d ∧ R b c ∧ R b d ∧ R c d) : False := by
  obtain ⟨n,G,free,e,realize⟩ := test
  have adj {f : G.edgeSet} {x y : Fin n} (h : (f : Sym2 _) = s(x,y)) : G.Adj x y :=
    show s(x,y) ∈ G.edgeSet from h ▸ f.property
  have tri (i j k : S) (h : T i j k) :
      Together G (e i) (e j) ∧ Together G (e j) (e k) ∧ Together G (e k) (e i) := by
    obtain ⟨x,y,z,A,B,C⟩ := realize i j k h
    exact ⟨⟨x,y,z,adj A,adj B,adj C,A,B⟩, ⟨y,z,x,adj B,adj C,adj A,B,C⟩,
      ⟨z,x,y,adj C,adj A,adj B,C,A⟩⟩
  have liftPair (i j : S) (h : PairOccurs (fun i j k : S => T i j k) i j) :
      Together G (e i) (e j) := by
    obtain ⟨k,h | h | h | h | h | h⟩ := h
    · exact (tri i j k h).1
    · exact togetherSymm (tri i k j h).2.2
    · exact togetherSymm (tri j i k h).1
    · exact (tri j k i h).2.2
    · exact (tri k i j h).2.1
    · exact togetherSymm (tri k j i h).2.1
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := pairs
  exact noFourEdges free (liftPair _ _ ab) (liftPair _ _ ac) (liftPair _ _ ad)
    (liftPair _ _ bc) (liftPair _ _ bd) (liftPair _ _ cd)

end Erdos595Research.TriangleShadow

#print axioms Erdos595Research.TriangleShadow.uniqueThird
#print axioms Erdos595Research.TriangleShadow.noFourEdges
#print axioms Erdos595Research.TriangleShadow.finiteTest
