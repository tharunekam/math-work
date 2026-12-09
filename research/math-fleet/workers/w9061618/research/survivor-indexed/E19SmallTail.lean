import E19MatchingPatterns

namespace E19SmallTail
open E19MatchingPatterns E19TripleParents E19ProceduralCensus E19CensusInduction
open E19CensusOrder E19CensusBound E19AutomaticExtension E19LayerWitness

def Matching (rows : Family) : Prop := ∀ m∈rows, ∀ n∈rows, m≠n → m &&& n=0

def Target (old : Family) : Prop :=
  (old.length=8 ∧ Triples old) ∨
  (old.length=9 ∧ Triples old ∧ hasThree old=false) ∨
  ∃ q rest, old=q::rest ∧ rest.length=6 ∧ card q=4 ∧ Triples rest ∧ crossedQuads old

def Split (rows : Family) : Prop :=
  ∃ future old, rows.Perm (future++old) ∧ Matching future ∧ Target old

theorem geoSuffix {future old : Family} (geo : Geometry (future++old)) : Geometry old := by
  induction future with
  | nil => exact geo
  | cons m tail ih =>
    apply ih
    refine ⟨(List.nodup_cons.mp geo.distinct).2,fun n h => geo.bounded n (.tail _ h),
      fun n h => geo.size n (.tail _ h),fun n h r j => geo.linear n (.tail _ h) r (.tail _ j),?_⟩
    have bd := geo.budget
    change card m*(card m-1)/2-1+loss (tail++old)≤23 at bd
    omega

private theorem prepend (prefix : Family) {a b : Family} (p : a.Perm b) :
    (prefix++a).Perm (prefix++b) := by
  induction prefix with
  | nil => exact p
  | cons m rest ih => exact ih.cons m

private theorem raiseOne (prefix : Family) (a : Nat) (tail : Family) :
    (prefix++a::tail).Perm (a::(prefix++tail)) := by
  induction prefix with
  | nil => exact List.Perm.refl _
  | cons h rest ih => exact (ih.cons h).trans (List.Perm.swap _ _ _)

private theorem raiseTwo (prefix : Family) {a b : Nat} {old rest : Family}
    (p : old.Perm (a::b::rest)) : (prefix++old).Perm (a::b::(prefix++rest)) :=
  (prepend prefix p).trans ((raiseOne prefix a _).trans ((raiseOne prefix b _).cons a))

private theorem raiseThree (prefix : Family) {a b c : Nat} {old rest : Family}
    (p : old.Perm (a::b::c::rest)) : (prefix++old).Perm (a::b::c::(prefix++rest)) :=
  (raiseTwo prefix p).trans (((raiseOne prefix c _).cons b).cons a)

private theorem two {a b : Nat} (ab : a &&& b=0) : Matching [a,b] := by
  intro x hx y hy diff
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    first | contradiction | exact ab | simpa only [Nat.and_comm] using ab

private theorem three {a b c : Nat} (ab : a &&& b=0) (ac : a &&& c=0) (bc : b &&& c=0) :
    Matching [a,b,c] := by
  intro x hx y hy diff
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
    first | contradiction | assumption | simpa only [Nat.and_comm] using ab
          | simpa only [Nat.and_comm] using ac | simpa only [Nat.and_comm] using bc

private theorem nonzero {a : Nat} (positive : 0 < card a) : a≠0 := by
  rintro rfl
  have z : card 0=0 := by decide
  omega

private theorem different {a b : Nat} (positive : 0<card a) (clear : a &&& b=0) : a≠b := by
  rintro rfl
  exact nonzero positive (by simpa using clear)

private theorem selectThree {old : Family} (geo : Geometry old) (has : hasThree old=true) :
    ∃ a b c rest, old.Perm (a::b::c::rest) ∧ a &&& b=0 ∧ a &&& c=0 ∧ b &&& c=0 := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := matching_iff.mp has
  have pa : 0<card a := Nat.lt_of_lt_of_le (by decide : 0<3) (geo.size a ha).1
  have pb : 0<card b := Nat.lt_of_lt_of_le (by decide : 0<3) (geo.size b hb).1
  have b1 := (List.mem_erase_of_ne (different pa ab).symm).mpr hb
  have c1 := (List.mem_erase_of_ne (different pa ac).symm).mpr hc
  have c2 := (List.mem_erase_of_ne (different pb bc).symm).mpr c1
  exact ⟨a,b,c,_,(List.perm_cons_erase ha).trans
    (((List.perm_cons_erase b1).trans ((List.perm_cons_erase c2).cons b)).cons a),ab,ac,bc⟩

private theorem counted (s : Nat) {rows : Family} {m : Nat} (hm : m∈rows)
    (eq : card m=s) : 0<ofSize s rows := by
  induction rows with
  | nil => simp at hm
  | cons h t ih =>
    rcases List.mem_cons.mp hm with same | more
    · subst h
      have key : (points m).length=s := eq
      simp [ofSize,List.countP_cons,key]
    · have positive := ih more
      cases hit : ((points h).length == s) <;>
        simp [ofSize,List.countP_cons,hit] at positive ⊢ <;> omega

private theorem small_size {rows : Family} (leg : Legal rows) (geo : Geometry rows)
    {m : Nat} (hm : m∈rows) (many : 9≤rows.length) : card m≤4 := by
  have limits:=geo.size m hm
  have prof:=profile leg
  by_contra h
  have pos:=counted 5 hm (by omega)
  omega

private theorem all_eleven {rows : Family} (leg : Legal rows) (geo : Geometry rows)
    (eleven : rows.length=11) : Triples rows := by
  intro m hm
  have limits:=geo.size m hm
  have small:=small_size leg geo hm (by omega)
  have prof:=profile leg
  by_contra h
  have pos:=counted 4 hm (by change card m≠3 at h;omega)
  omega

private theorem subsetTriples {rows old future : Family} (all : Triples rows)
    (p : rows.Perm (future++old)) : Triples old :=
  fun m hm => all m (p.mem_iff.mpr (List.mem_append_right _ hm))

private theorem crossed_tail {q : Nat} {old : Family} (quad : card q=4) (t : Triples old)
    (cross : ∀ r∈old,q &&& r≠0) : crossedQuads (q::old) := by
  intro z hz four y hy
  rcases List.mem_cons.mp hz with eq | prior
  · subst z
    rcases List.mem_cons.mp hy with same | other
    · subst y
      simpa using nonzero (a:=q) (by omega)
    · exact cross y other
  · have triple := t z prior
    omega

private theorem ten {rows old : Family} {q a b c : Nat} {six : Family}
    (geo : Geometry rows) (base : rows.Perm (q::old)) (leg : Legal (q::old))
    (size : rows.length=10) (nine : old.length=9) (t : Triples old)
    (chosen : old.Perm (a::b::c::six)) (ab : a &&& b=0) (ac : a &&& c=0)
    (bc : b &&& c=0) : Split rows := by
  have sixLen:=chosen.length_eq
  simp only [List.length_cons] at sixLen
  have t' : Triples (a::b::c::six) := fun x h => t x (chosen.mem_iff.mpr h)
  by_cases tq : card q=3
  · have p := base.trans (raiseTwo [q] chosen)
    refine ⟨[a,b],q::c::six,p,two ab,Or.inl ⟨?_,?_⟩⟩
    · simp only [List.length_cons];omega
    · intro z hz
      rcases List.mem_cons.mp hz with same | tail
      · exact same ▸ tq
      · exact t' z (.tail _ (.tail _ tail))
  have bound:=small_size leg (geo.perm base) (m:=q) List.mem_cons_self (by simp [nine])
  have lo:=((geo.perm base).size q List.mem_cons_self).1
  have quad : card q=4 := by omega
  by_cases sep : ∃ z∈old, q &&& z=0
  · obtain ⟨z,hz,clear⟩ := sep
    have remove:=List.perm_cons_erase hz
    have p:=base.trans (remove.cons q)
    have length:=remove.length_eq
    refine ⟨[q,z],old.erase z,p,two clear,Or.inl ⟨?_,?_⟩⟩
    · simp only [List.length_cons] at length;omega
    · exact fun m hm => t m (remove.mem_iff.mpr (.tail _ hm))
  · have p:=base.trans (raiseThree [q] chosen)
    have t6 : Triples six := fun m hm => t' m (.tail _ (.tail _ (.tail _ hm)))
    have crosses : ∀ m∈six,q &&& m≠0 := fun m hm apart =>
      sep ⟨m,chosen.mem_iff.mpr (.tail _ (.tail _ (.tail _ hm))),apart⟩
    exact ⟨[a,b,c],q::six,p,three ab ac bc,Or.inr (Or.inr
      ⟨q,six,rfl,by omega,quad,t6,crossed_tail quad t6 crosses⟩)⟩

theorem split {rows : Family} (geo : Geometry rows) (rank : rows.length=10 ∨ rows.length=11) :
    Split rows := by
  obtain ⟨future,old,perm,nine,_,full,_,matchRows⟩ := E19NineParent.decompose geo rank
  cases future with
  | nil => have e:=perm.length_eq;simp at e;omega
  | cons h rest =>
    have many : 9≤((h::rest)++old).length := by rw [←perm.length_eq];omega
    have shape:=E19TripleParents.tail full many
    have t : Triples old := fun m hm => shape m (List.mem_append_right _ hm)
    cases option : hasThree old with
    | false =>
      exact ⟨h::rest,old,perm,matchRows,Or.inr (Or.inl ⟨nine,t,option⟩)⟩
    | true =>
      obtain ⟨a,b,c,six,chosen,ab,ac,bc⟩ :=
        selectThree (geoSuffix (future:=h::rest) (geo.perm perm)) option
      rcases rank with tenLen | elevenLen
      · cases rest with
        | nil => exact ten geo perm full tenLen nine t chosen ab ac bc
        | cons j js =>
          have e:=perm.length_eq
          simp only [List.length_append,List.length_cons] at e
          omega
      · have n:=perm.length_eq
        have all:=all_eleven full (geo.perm perm) (n.symm.trans elevenLen)
        have sourceTriple : Triples rows := fun m hm => all m (perm.mem_iff.mp hm)
        have p := perm.trans (raiseThree (h::rest) chosen)
        have len:=p.length_eq
        refine ⟨[a,b,c],(h::rest)++six,p,three ab ac bc,Or.inl ⟨?_,?_⟩⟩
        · simp only [List.length_cons] at len;omega
        · exact subsetTriples sourceTriple (future:=[a,b,c]) p

end E19SmallTail
#print axioms E19SmallTail.split
