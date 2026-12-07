import Init

universe u

namespace Erdos132.MarkedSeedTemplates


def PathSeed {V : Type u} (E : V→V→Prop) : Prop :=
  ∃a b c d e, [a,b,c,d,e].Nodup ∧ E a b ∧ E b c ∧ E d e

def MatchingSeed {V : Type u} (E : V→V→Prop) : Prop :=
  ∃a b c d e f, [a,b,c,d,e,f].Nodup ∧ E a b ∧ E c d ∧ E e f

/-- An undirected simple graph is a star or supported on four vertices unless
it contains one of two labelled templates, a path of two edges disjoint from
one edge or three independent edges. There are no degree assumptions. -/
theorem list_alternatives {V : Type u} (E : V→V→Prop)
    (sym : ∀a b,E a b→E b a) (ir : ∀a,¬E a a) :
    PathSeed E ∨ MatchingSeed E ∨ (∃c,∀a b,E a b→a=c ∨ b=c) ∨
      ∃S : List V,S.length≤4 ∧ ∀a b,E a b→a∈S ∧ b∈S := by
  classical
  have ne {a b : V} (edge : E a b) : a≠b := by rintro rfl; exact ir a edge
  by_cases path : PathSeed E
  · exact Or.inl path
  right
  by_cases matching : MatchingSeed E
  · exact Or.inl matching
  right
  by_cases star : ∃c,∀a b,E a b→a=c ∨ b=c
  · exact Or.inl star
  right
  by_cases disj : ∃a b c d,[a,b,c,d].Nodup ∧ E a b ∧ E c d
  · obtain ⟨a,b,c,d,distinct,ab,cd⟩ := disj
    have ds := distinct
    simp at ds
    let S : List V := [a,b,c,d]
    have cap : S.length ≤ 4 := by change 4 ≤ 4; exact Nat.le_refl 4
    have endpoint (x y : V) (edge : E x y) : x∈S := by
      apply Classical.byContradiction
      intro outside
      have out : x≠a ∧ x≠b ∧ x≠c ∧ x≠d := by simpa [S] using outside
      by_cases ya : y=a
      · subst y
        apply path
        exact ⟨x,a,b,c,d,by simp_all,edge,ab,cd⟩
      by_cases yb : y=b
      · subst y
        apply path
        exact ⟨x,b,a,c,d,by simp_all [ne_comm],edge,sym a b ab,cd⟩
      by_cases yc : y=c
      · subst y
        apply path
        exact ⟨x,c,d,a,b,by simp_all [ne_comm],edge,cd,ab⟩
      by_cases yd : y=d
      · subst y
        apply path
        exact ⟨x,d,c,a,b,by simp_all [ne_comm],edge,sym c d cd,ab⟩
      apply matching
      have xy := ne edge
      exact ⟨x,y,a,b,c,d,by simp_all [ne_comm],edge,ab,cd⟩
    exact ⟨S,cap,fun a b edge => ⟨endpoint a b edge,endpoint b a (sym a b edge)⟩⟩
  · have meet {a b c d : V} (ab : E a b) (cd : E c d) :
        a=c ∨ a=d ∨ b=c ∨ b=d := by
      apply Classical.byContradiction
      intro none
      have ac : a≠c := fun h => none (Or.inl h)
      have ad : a≠d := fun h => none (Or.inr (Or.inl h))
      have bc : b≠c := fun h => none (Or.inr (Or.inr (Or.inl h)))
      have bd : b≠d := fun h => none (Or.inr (Or.inr (Or.inr h)))
      have n₁ := ne ab
      have n₂ := ne cd
      exact disj ⟨a,b,c,d,by simp_all,ab,cd⟩
    by_cases any : ∃a b,E a b
    · obtain ⟨a,b,ab⟩ := any
      have an := ne ab
      have third {x y : V} (edge : E x y) : ∃t,E y t ∧ t≠x ∧ t≠y := by
        have away : ∃i j,E i j ∧ i≠x ∧ j≠x := by
          apply Classical.byContradiction
          intro blocked
          apply star
          refine ⟨x,fun i j e => ?_⟩
          by_cases ix : i=x
          · exact Or.inl ix
          · exact Or.inr (Classical.byContradiction (fun jx => blocked ⟨i,j,e,ix,jx⟩))
        obtain ⟨i,j,ij,ix,jx⟩ := away
        have intersects := meet ij edge
        rcases intersects with h|h|h|h
        · exact (ix h).elim
        · subst i
          exact ⟨j,ij,jx,(ne ij).symm⟩
        · exact (jx h).elim
        · subst j
          exact ⟨i,sym i y ij,ix,ne ij⟩
      obtain ⟨z,bz,za,zb⟩ := third ab
      obtain ⟨t,at',tb,ta⟩ := third (sym a b ab)
      have zt : z=t := by
        rcases meet bz at' with ba|bt|zz|zt
        · exact (an ba.symm).elim
        · exact (tb bt.symm).elim
        · exact (za zz).elim
        · exact zt
      subst t
      let S : List V := [a,b,z]
      have one (u v : V) (edge : E u v) : u∈S := by
        have m₁ := meet edge ab
        have m₂ := meet edge bz
        have m₃ := meet edge at'
        simp only [S,List.mem_cons,List.not_mem_nil,or_false]
        grind
      have hs : S.length ≤ 4 := by change 3 ≤ 4; decide
      exact ⟨S,hs,fun i j edge => ⟨one i j edge,one j i (sym i j edge)⟩⟩
    · exact ⟨[],by simp,fun i j edge => (any ⟨i,j,edge⟩).elim⟩

end Erdos132.MarkedSeedTemplates
#print axioms Erdos132.MarkedSeedTemplates.list_alternatives
