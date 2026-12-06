import RamseyRowBallMarked
import Support

namespace Erdos77RowBalls

/-- Color the independent exceptional set in the complement first. Each
remaining vertex has fewer than D neighbors there, so its color can be
chosen greedily without changing any previous color. -/
theorem marked_complement_coloring {X : Type*} [Fintype X] [DecidableEq X]
    (A : SimpleGraph X) [DecidableRel A.Adj] (E : Finset X) {D : ℕ} (dp : 0<D)
    (independent : A.IsClique E) (budget : ∀x,Aᶜ.degree x+bit (x∉E)≤D) :
    ∃ color : X → Fin D,∀x y,Aᶜ.Adj x y → color x≠color y := by
  classical
  have colorSubset (S : Finset X) (disj : ∀x∈S,x∉E) :
      ∃ c : X → Fin D,∀x∈E∪S,∀y∈E∪S,Aᶜ.Adj x y → c x≠c y := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ⟨0,dp⟩,?_⟩
      intro x hx y hy edge
      exact False.elim (edge.2 (independent (by simpa using hx) (by simpa using hy) edge.1))
    | @insert a S fresh ih =>
      obtain ⟨old,proper⟩ := ih (fun x hx => disj x (Finset.mem_insert_of_mem hx))
      have outside := disj a (Finset.mem_insert_self _ _)
      let F := (Aᶜ.neighborFinset a).image old
      have d := budget a
      have less : F.card<D := by
        have card := Finset.card_image_le (f:=old) (s:=Aᶜ.neighborFinset a)
        rw [Aᶜ.card_neighborFinset_eq_degree] at card
        simp only [bit,outside,not_false_eq_true,if_true] at d
        exact card.trans_lt (by omega)
      obtain ⟨k,unused⟩ : ∃k : Fin D,k∉F := by
        by_contra! full
        have whole : Finset.univ⊆F := fun x _ => full x
        have bad := Finset.card_le_card whole
        simp only [Finset.card_univ,Fintype.card_fin] at bad
        omega
      let c := fun x : X => if x=a then k else old x
      have onOld {x : X} (hx : x∈E∪insert a S) (xa : x≠a) : x∈E∪S := by
        rcases Finset.mem_union.mp hx with h|h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ ((Finset.mem_insert.mp h).resolve_left xa)
      have safe {x : X} (edge : Aᶜ.Adj a x) : k≠old x := by
        intro eqn
        apply unused
        exact Finset.mem_image.mpr ⟨x,(Aᶜ.mem_neighborFinset _ _).mpr edge,eqn.symm⟩
      refine ⟨c,?_⟩
      intro x hx y hy edge
      by_cases xa : x=a
      · subst x
        have ya := edge.ne.symm
        simpa only [c,if_pos rfl,if_neg ya] using safe edge
      by_cases ya : y=a
      · subst y
        simpa only [c,if_pos rfl,if_neg xa] using Ne.symm (safe edge.symm)
      · simpa only [c,if_neg xa,if_neg ya] using proper x (onOld hx xa) y (onOld hy ya) edge
  obtain ⟨c,proper⟩ := colorSubset (Finset.univ\E) (fun _ h => (Finset.mem_sdiff.mp h).2)
  have all (x : X) : x∈E∪(Finset.univ\E) := by
    by_cases h : x∈E
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩)
  exact ⟨c,fun x y => proper x (all x) y (all y)⟩

/-- The D color classes in the complement each form a clique in A.
This gives the exact linear one-sided bound for every positive radius. -/
theorem marked_clique_order {X : Type*} [Fintype X] [DecidableEq X] (A : SimpleGraph X)
    [DecidableRel A.Adj] (E : Finset X) {m D : ℕ} (dp : 0<D)
    (free : A.CliqueFree (m+1)) (cl : A.IsClique E) (bud : ∀x,Aᶜ.degree x+bit (x∉E)≤D) :
    Fintype.card X≤m*D := by
  classical
  obtain ⟨c,proper⟩ := marked_complement_coloring A E dp cl bud
  let F := fun i : Fin D => (Finset.univ : Finset X).filter (fun x => c x=i)
  have size (i : Fin D) : (F i).card≤m := by
    have clique : A.IsClique (F i) := by
      intro x hx y hy ne
      by_contra miss
      exact proper x y ⟨ne,miss⟩ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
    by_contra! big
    exact (free.mono big) (F i) ⟨clique,rfl⟩
  have partition : (∑i : Fin D,(F i).card)=Fintype.card X := by
    have sw : (Finset.univ:Finset X).card=
        ∑i∈(Finset.univ:Finset (Fin D)),((Finset.univ:Finset X).filter (fun x=>c x=i)).card :=
      Finset.card_eq_sum_card_fiberwise (f:=c) (fun _ _=>Finset.mem_univ _)
    simpa only [Finset.card_univ,F] using sw.symm
  have sumBound : (∑i : Fin D,(F i).card)≤∑_i : Fin D,m :=
    Finset.sum_le_sum (fun i _ => size i)
  rw [partition] at sumBound
  simpa [Nat.mul_comm] using sumBound

/-- A mixed ball at mD+2 would have its two color counts summing to their
product or more. Positivity and the separate upper bounds force one side
to violate the mD bound, or both sides to have size two. -/
theorem ProfileCertificate.sharp_marked_cap {u v m D : ℕ} (cert : ProfileCertificate u v m D)
    (large : 3≤m) (dp : 0<D) (uCap : u≤m*D) (vCap : v≤m*D) :
    u+v≤m*D+1 := by
  by_cases ru : u=0
  · omega
  by_cases bv : v=0
  · omega
  have coarse := cert.mixed_cap large dp (Nat.pos_of_ne_zero ru) (Nat.pos_of_ne_zero bv)
  by_contra! high
  have eqn : u+v=m*D+2 := by omega
  have us : 2≤u := by omega
  have vs : 2≤v := by omega
  have big : 5≤u+v := by
    have z:=Nat.mul_le_mul_left m dp
    omega
  have product : u+v<u*v := by
    obtain ⟨a,rfl⟩ : ∃a,u=a+2 := ⟨u-2,by omega⟩
    obtain ⟨b,rfl⟩ : ∃b,v=b+2 := ⟨v-2,by omega⟩
    nlinarith only [big,Nat.zero_le (a*b)]
  obtain ⟨s,rfl⟩ : ∃s,m=s+3 := ⟨m-3,by omega⟩
  have window : (s+3)*(D+1)=(u+v)+(s+1) := by nlinarith only [eqn]
  have cert' := cert.balance
  rw [window] at cert'
  have contradiction := Nat.mul_lt_mul_of_pos_left product (by omega : 0<s+1)
  nlinarith only [cert',contradiction]

end Erdos77RowBalls

#print axioms Erdos77RowBalls.marked_complement_coloring
#print axioms Erdos77RowBalls.marked_clique_order
#print axioms Erdos77RowBalls.ProfileCertificate.sharp_marked_cap
