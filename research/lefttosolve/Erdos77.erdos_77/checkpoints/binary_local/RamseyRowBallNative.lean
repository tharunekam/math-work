import RamseyRowBallCounting

namespace Erdos77RowBalls

def redEmbedding (U V : Type*) : U ↪ Option (U⊕V) :=
  ⟨fun x=>some (.inl x),fun _ _ h=>Sum.inl.inj (Option.some.inj h)⟩

def blueEmbedding (U V : Type*) : V ↪ Option (U⊕V) :=
  ⟨fun x=>some (.inr x),fun _ _ h=>Sum.inr.inj (Option.some.inj h)⟩

noncomputable def rowCost {U V : Type*} (A : SimpleGraph (Option (U⊕V))) (i j : U⊕V) : ℕ:=
  bit (i≠j ∧ ¬(A.Adj (some i) (some j)↔A.Adj none (some j)))

private theorem neighborhood_cap {X W : Type*} (A : SimpleGraph X) (v : X) (j : W↪X) {m : ℕ}
    (all : ∀x,A.Adj v (j x)) (free : A.CliqueFree (m+2)) : (A.comap j).CliqueFree (m+1):=by
  classical
  intro P hit
  let Q:=P.map j
  have clique : A.IsClique Q:=by
    intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩:=Finset.mem_map.mp hy
    exact hit.isClique ha hb (fun eqn=>ne (congrArg j eqn))
  have cq : A.IsNClique (m+1) Q:=⟨clique,by simpa only [Q,Finset.card_map] using hit.card_eq⟩
  apply free (insert v Q)
  apply cq.insert
  intro x hx
  obtain ⟨a,_,rfl⟩:=Finset.mem_map.mp hx
  exact all a

/-- Extract both native colored edge counts and the oriented budget. -/
theorem native_two_class_data {U V : Type*} [Fintype U] [Fintype V]
    (A : SimpleGraph (Option (U⊕V))) {m D : ℕ} (mpos : 0<m)
    (red : A.CliqueFree (m+2)) (blue : Aᶜ.CliqueFree (m+2))
    (R : ∀x : U,A.Adj none (some (.inl x))) (B : ∀y : V,¬A.Adj none (some (.inr y)))
    (near : ∀i : U⊕V,(∑j,rowCost A i j)≤D) :
    ProfileCertificate (Fintype.card U) (Fintype.card V) m D:=by
  classical
  let G:=A.comap (redEmbedding U V)
  let H:=Aᶜ.comap (blueEmbedding U V)
  have g : G.CliqueFree (m+1):=neighborhood_cap A none (redEmbedding U V) R red
  have h : H.CliqueFree (m+1):=neighborhood_cap Aᶜ none (blueEmbedding U V)
    (fun y=>⟨by simp [blueEmbedding],B y⟩) blue
  have p : ∀x y : U,rowCost A (.inl x) (.inl y)+bit (G.Adj x y)+bit (x=y)=1:=by
    intro x y
    change rowCost A (.inl x) (.inl y)+bit (A.Adj (some (.inl x)) (some (.inl y)))+bit (x=y)=1
    by_cases e:x=y
    · subst y
      simp [rowCost,bit]
    · by_cases edge:A.Adj (some (.inl x)) (some (.inl y)) <;> simp [rowCost,bit,e,edge,R]
  have q : ∀x y : V,rowCost A (.inr x) (.inr y)+bit (H.Adj x y)+bit (x=y)=1:=by
    intro x y
    change rowCost A (.inr x) (.inr y)+bit (Aᶜ.Adj (some (.inr x)) (some (.inr y)))+bit (x=y)=1
    by_cases e:x=y
    · subst y
      simp [rowCost,bit]
    · by_cases edge:A.Adj (some (.inr x)) (some (.inr y)) <;>
        simp [rowCost,bit,SimpleGraph.compl_adj,e,edge,B]
  have cross : ∀x : U,∀y : V,rowCost A (.inl x) (.inr y)+rowCost A (.inr y) (.inl x)=1:=by
    intro x y
    by_cases edge:A.Adj (some (.inl x)) (some (.inr y))
    · have back:=edge.symm
      simp [rowCost,bit,edge,back,R,B]
    · have back : ¬A.Adj (some (.inr y)) (some (.inl x)):=fun h=>edge h.symm
      simp [rowCost,bit,edge,back,R,B]
  have c:=disagreement_budget G H (rowCost A) near p q cross
  exact ⟨G.edgeFinset.card,H.edgeFinset.card,turan_deficit G mpos g,turan_deficit H mpos h,c⟩

/-- A real native graph with a center and two classes of nearby adjacency
rows. Only coordinates distinct from both rows are charged in the radius.
The order of the two classes is at most m(D+1) for clique cap m+1≥3. -/
theorem native_two_class_ball {U V : Type*} [Fintype U] [Fintype V]
    (A : SimpleGraph (Option (U⊕V))) {m D : ℕ} (m2 : 2≤m)
    (red : A.CliqueFree (m+2)) (blue : Aᶜ.CliqueFree (m+2))
    (R : ∀x : U,A.Adj none (some (.inl x))) (B : ∀y : V,¬A.Adj none (some (.inr y)))
    (near : ∀i : U⊕V,(∑j,rowCost A i j)≤D) :
    Fintype.card U+Fintype.card V≤m*(D+1) :=by
  exact (native_two_class_data A (by omega) red blue R B near).bound m2

end Erdos77RowBalls

#print axioms Erdos77RowBalls.native_two_class_ball

#print axioms Erdos77RowBalls.native_two_class_data
