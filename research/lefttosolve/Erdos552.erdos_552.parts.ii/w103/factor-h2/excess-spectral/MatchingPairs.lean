import MatchingSigns

/-! Two distinct matching orbits have precisely two common quotient neighbors,
proved from the actual graph without indexing all of its orbits. -/
namespace Ramsey552.MatchingPairs
open EdgePentagons RegularOrders HostDeletion LeaveMatrix PerfectLeave MatchingSigns

def orbit {V : Type} (mate : V→V) (x y : V) : Prop := y=x ∨ y=mate x

def adjacent {n : Nat} (G : Graph (Fin n)) (mate : Fin n→Fin n) (x y : Fin n) : Prop :=
  G.adj x y ∨ G.adj x (mate y)

private theorem auto {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) {x y : Fin n} (ed : G.adj x y) :
    G.adj (mate x) (mate y) := by
  have e := commutes reg h x (mate y)
  rw [involution h] at e
  apply Classical.byContradiction
  intro no
  simp [inc,ed,no] at e

private theorem common {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (h : IsMatching G mate) {x y : Fin n} (d : apart mate x y) :
    ∃z,G.adj x z ∧ G.adj y z := by
  apply Classical.byContradiction
  intro no
  have e := (h x y).mp ⟨d.1,no⟩
  exact d.2 ((congrArg mate e).trans (involution h x)).symm

theorem no_twins {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (h : IsMatching G mate) {p z : Fin n} (ed : G.adj p z) : ¬G.adj p (mate z) := by
  intro second
  exact ((h z (mate z)).mpr rfl).2 ⟨p,G.symm ed,G.symm second⟩

theorem symmetric {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) {x y : Fin n} :
    adjacent G mate x y ↔ adjacent G mate y x := by
  have imp (a b : Fin n) : adjacent G mate a b → adjacent G mate b a := by
    rintro (e|e)
    · exact Or.inl (G.symm e)
    · have r:=auto reg h e
      rw [involution h] at r
      exact Or.inr (G.symm r)
  exact ⟨imp x y,imp y x⟩

private theorem mate_neighbor {n : Nat} {G : Graph (Fin n)} {mate : Fin n→Fin n}
    (h : IsMatching G mate) (x y : Fin n) : adjacent G mate x (mate y) ↔ adjacent G mate x y := by
  unfold adjacent
  rw [involution h,or_comm]

theorem common_pairs {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {mate : Fin n→Fin n} (h : IsMatching G mate) {x y : Fin n} (d : apart mate x y) :
    ∃a b, apart mate a b ∧ ∀z, (adjacent G mate x z ∧ adjacent G mate y z) ↔
      orbit mate a z ∨ orbit mate b z := by
  obtain ⟨a,xa,ya⟩ := common h d
  have second : apart mate x (mate y) := ⟨d.2,by simpa only [involution h] using d.1⟩
  obtain ⟨b,xb,yb⟩ := common h second
  have ab : a≠b := by
    intro eq;subst b;exact no_twins h (G.symm ya) (G.symm yb)
  have diff : a≠mate b := fun eq=>no_twins h xb (eq ▸ xa)
  have against : G.adj y (mate b) := by simpa only [involution h] using auto reg h yb
  have hits : (adjacent G mate x a ∧ adjacent G mate y a) ∧
      (adjacent G mate x b ∧ adjacent G mate y b) := ⟨⟨Or.inl xa,Or.inl ya⟩,⟨Or.inl xb,Or.inr against⟩⟩
  refine ⟨a,b,⟨ab,diff⟩,fun z=>⟨?_,?_⟩⟩
  · rintro ⟨(xz|xm),(yz|ym)⟩
    · exact Or.inl (Or.inl (G.unique d.1 xz yz xa ya))
    · have yz' : G.adj (mate y) z := by simpa only [involution h] using auto reg h ym
      exact Or.inr (Or.inl (G.unique second.1 xz yz' xb yb))
    · have eq := G.unique second.1 xm (auto reg h yz) xb yb
      exact Or.inr (Or.inr ((involution h z).symm.trans (congrArg mate eq)))
    · have eq := G.unique d.1 xm ym xa ya
      exact Or.inl (Or.inr ((involution h z).symm.trans (congrArg mate eq)))
  · rintro ((rfl|rfl)|(rfl|rfl))
    · exact hits.1
    · exact ⟨(mate_neighbor h _ _).mpr hits.1.1,(mate_neighbor h _ _).mpr hits.1.2⟩
    · exact hits.2
    · exact ⟨(mate_neighbor h _ _).mpr hits.2.1,(mate_neighbor h _ _).mpr hits.2.2⟩


/-- One vertex from every unordered pair, chosen by the numbering of Fin n. -/
abbrev Rep {n : Nat} (m : Fin n→Fin n) := {x : Fin n // x<m x}

def leader {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) (x : Fin n) : Rep m :=
  if e : x<m x then ⟨x,e⟩ else ⟨m x,by
    rw [involution h]
    have ne := different h x
    omega⟩

private theorem self {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) (x : Rep m) : leader h x.val=x := by
  apply Subtype.ext
  simp [leader,x.property]

private theorem paired {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) (x : Fin n) : leader h (m x)=leader h x := by
  apply Subtype.ext
  by_cases lt : x<m x
  · have no : ¬m x<x := by omega
    simp [leader,lt,no,involution h]
  · have yes : m x<m (m x) := by rw [involution h];have ne:=different h x;omega
    simp [leader,lt,yes]

private theorem covers {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) (x : Fin n) : orbit m (leader h x).val x := by
  by_cases e : x<m x
  · exact Or.inl (by simp [leader,e])
  · exact Or.inr (by simp [leader,e,involution h])

private theorem equal_leaders {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) (x y : Fin n) : leader h x=leader h y ↔ orbit m x y := by
  constructor
  · intro e
    have cy:=covers h y
    rw [←e] at cy
    rcases covers h x with xx|xx <;> rcases cy with yy|yy
    · exact Or.inl (yy.trans xx.symm)
    · exact Or.inr (yy.trans (congrArg m xx).symm)
    · exact Or.inr (yy.trans ((involution h _).symm.trans (congrArg m xx).symm))
    · exact Or.inl (yy.trans xx.symm)
  · rintro (rfl|rfl)
    · rfl
    · exact (paired h x).symm

theorem separate {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) {x y : Rep m} (ne : x≠y) : apart m x.val y.val := by
  refine ⟨fun eq=>ne (Subtype.ext eq),?_⟩
  intro e
  have a:=x.property
  have b:=y.property
  rw [e,involution h] at a
  omega

def quotient {n : Nat} (G : Graph (Fin n)) (m : Fin n→Fin n) (x y : Rep m) : Prop :=
  adjacent G m x.val y.val

private theorem lift_quot {n : Nat} {G : Graph (Fin n)} {m : Fin n→Fin n}
    (h : IsMatching G m) (x : Rep m) (z : Fin n) :
    quotient G m x (leader h z) ↔ adjacent G m x.val z := by
  unfold quotient
  rcases covers h z with e|e
  · exact e ▸ Iff.rfl
  · exact (mate_neighbor h x.val (leader h z).val).symm.trans
      (congrArg (adjacent G m x.val) e.symm ▸ Iff.rfl)

theorem regular {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {m : Fin n→Fin n} (h : IsMatching G m) (x : Rep m) :
    ∃f:Fin k→Rep m,(∀i j,f i=f j→i=j) ∧ ∀y, quotient G m x y ↔ ∃i,f i=y := by
  obtain ⟨e,inj,cov⟩ := reg x.val
  have nb (i : Fin k) := (cov (e i)).mpr ⟨i,rfl⟩
  refine ⟨fun i=>leader h (e i),?_,?_⟩
  · intro i j eq
    rcases (equal_leaders h _ _).mp eq with same|same
    · exact inj _ _ same.symm
    · exact (no_twins h (nb i) (same ▸ nb j)).elim
  · intro y
    constructor
    · rintro (edge|edge)
      · obtain ⟨i,ei⟩ := (cov y.val).mp edge
        exact ⟨i,(congrArg (leader h) ei).trans (self h y)⟩
      · obtain ⟨i,ei⟩ := (cov (m y.val)).mp edge
        exact ⟨i,(congrArg (leader h) ei).trans ((paired h y.val).trans (self h y))⟩
    · rintro ⟨i,rfl⟩
      exact (lift_quot h x (e i)).mpr (Or.inl (nb i))

theorem two {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {m : Fin n→Fin n} (h : IsMatching G m) {x y : Rep m} (ne : x≠y) :
    ∃a b : Rep m, a≠b ∧ ∀z,(quotient G m x z ∧ quotient G m y z) ↔ z=a ∨ z=b := by
  obtain ⟨a,b,ab,all⟩ := common_pairs reg h (separate h ne)
  have distinct : leader h a≠leader h b := by
    intro eq
    rcases (equal_leaders h _ _).mp eq with e|e
    · exact ab.1 e.symm
    · exact ab.2 ((involution h a).symm.trans (congrArg m e).symm)
  refine ⟨leader h a,leader h b,distinct,?_⟩
  intro z
  have equiv (w : Fin n) : orbit m w z.val ↔ z=leader h w := by
    rw [←equal_leaders h,self h]
    exact eq_comm
  change (adjacent G m x.val z.val ∧ adjacent G m y.val z.val) ↔ _
  rw [all,equiv,equiv]


theorem loopless {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {m : Fin n→Fin n} (h : IsMatching G m) (even : k%2=0) (x : Rep m) : ¬quotient G m x x := by
  rintro (ed|ed)
  · exact G.loopless _ ed
  · exact disjoint reg h even x.val ed

theorem no_four {n k : Nat} {G : Graph (Fin n)} (reg : Degree G k)
    {m : Fin n→Fin n} (h : IsMatching G m) (a b c d : Rep m)
    (ab : a≠b) (ac : a≠c) (ad : a≠d) (bc : b≠c) (bd : b≠d) (cd : c≠d)
    (eab : quotient G m a b) (eac : quotient G m a c) (ead : quotient G m a d)
    (ebc : quotient G m b c) (ebd : quotient G m b d) (ecd : quotient G m c d) : False := by
  classical
  let s := fun x y : Rep m=>decide (¬G.adj x.val y.val)
  have sy (x y : Rep m) : s x y=s y x := by
    have eq : G.adj x.val y.val ↔ G.adj y.val x.val := ⟨G.symm,G.symm⟩
    simp only [s,eq]
  have dir (x y : Rep m) (ed : quotient G m x y) : G.adj x.val (shift m y.val (s x y)) := by
    by_cases on : G.adj x.val y.val
    · simp [s,shift,on]
    · simpa [s,shift,on] using ed.resolve_left on
  have cycle (x y z v : Rep m) (xz:x≠z) (yv:y≠v)
      (p : quotient G m x y) (q : quotient G m y z) (r : quotient G m z v) (u : quotient G m v x) :
      ∃t:Int,bit (s x y)+bit (s y z)+bit (s z v)+bit (s v x)=2*t+1 := by
    exact negative reg h _ _ _ _ (separate h xz) (separate h yv)
      (dir x y p) (dir y z q) (dir z v r) (dir v x u)
  have rev (x y : Rep m) (edge : quotient G m x y) : quotient G m y x :=
    (symmetric reg h).mp edge
  obtain ⟨t,p⟩ := cycle a b c d ac bd eab ebc ecd (rev a d ead)
  obtain ⟨u,q⟩ := cycle a b d c ad bc eab ebd (rev c d ecd) (rev a c eac)
  obtain ⟨v,r⟩ := cycle a c b d ab cd eac (rev b c ebc) ebd (rev a d ead)
  rw [sy d a] at p r
  rw [sy d c,sy c a] at q
  rw [sy c b] at r
  omega

#print axioms no_four

#print axioms regular
#print axioms two

#print axioms common_pairs
end Ramsey552.MatchingPairs
