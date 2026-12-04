/- SPDX-License-Identifier: Apache-2.0
Executable recognition of the S/U and two adjacent-maximum physical
schedules, with checked cover entries for the exact input records.
-/
import W19CrossHostTriangle
import W19ReverseCrossHostTriangle
import W19LeftHostTriangle
import W19LastHostTriangle
import W19CertifiedCover
namespace W19AnalyticCover
open W19AlignedPhysicalTrees W19MaskedOwnerTree W19TreeScheduleCertificate W19GapSchedule W19CertifiedCover

private structure Pivot where
  p : List Height
  q : List Height
  h : Height
  s : List Height
  r : List Height

private def pivots (p q : List Height) : List Height → List Height → List Pivot
  | [],_ => []
  | h::s,[] => [⟨p,q,h,s,[]⟩]
  | h::s,j::r => ⟨p,q,h,s,j::r⟩::pivots (p++[h]) (q++[j]) s r

private def fits (ls : List Height) (h : Height) : Bool := ls.all (fun a => decide (val a≤val h))
private def above (h : Height) : Option Height → Bool
  | none => false
  | some j => decide (val h≤val j)

private def test (u w : Height) (xs beforeLast : List Height) (v : Pivot) : Bool :=
  (fits v.p u && fits xs v.h && fits v.q w) ||
  (fits v.s w && fits beforeLast v.h && fits v.r u) ||
  (fits (u::xs) v.h && (above v.h v.r.head? || above v.h v.q.getLast?))

/-- Test all common prefix positions for the two nested and two adjacent hosts. -/
def recognizes : List Height → List Height → Bool
  | [],_ => false
  | u::xs,Y => (pivots [] [] (u::xs) Y).any
      (test u ((u::xs).getLastD .one) xs (u::xs).dropLast)

private theorem located (p q X Y : List Height) (align : p.length=q.length) (v : Pivot)
    (mem : v∈pivots p q X Y) :
    p++X=v.p++v.h::v.s ∧ q++Y=v.q++v.r ∧ v.p.length=v.q.length := by
  induction X generalizing Y p q with
  | nil => simp [pivots] at mem
  | cons h s ih =>
    cases Y with
    | nil =>
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨rfl,rfl,align⟩
    | cons j r =>
      rcases List.mem_cons.mp mem with rfl|mem
      · exact ⟨rfl,rfl,align⟩
      · simpa [List.append_assoc] using ih (p++[h]) (q++[j]) r (by simp [align]) mem

private theorem bound {ls h} (yes : fits ls h=true) : ∀ a∈ls,val a≤val h :=
  fun a ha => of_decide_eq_true (List.all_eq_true.mp yes a ha)

private def HasEntry (X Y : List Height) : Prop := ∃ e : Entry,Checks e=true ∧
  e.leftRecord=architectRecord (true,X.map val) ∧ e.rightRecord=architectRecord (true,Y.map val)

private theorem pack {X Y : List Height} {x y z : Tree} {ks : List Key}
    (a : actual false x=(true,X.map val)) (b : actual true x=(true,X.map val))
    (c : actual false y=(true,Y.map val)) (d : actual true y=(true,X.map val))
    (e : actual false z=(true,Y.map val)) (f : actual true z=(true,Y.map val))
    (o : Ordered (initialWorld x y z) ks) : HasEntry X Y := by
  obtain ⟨es,_,ok⟩ := acceptsGaps x y z _ _ ks a b c d e f o
  exact ⟨⟨_,_,es⟩,ok,rfl,rfl⟩

private theorem sEntry (u h w : Height) (xs beforeLast P Q S R : List Height)
    (head : u::xs=P++h::S) (last : beforeLast++[w]=u::xs)
    (align : P.length=Q.length) (rest : S.length=R.length)
    (pre : fits P u=true) (mid : fits xs h=true) (right : fits Q w=true) :
    HasEntry (u::xs) (Q++R) := by
  cases P with
  | nil =>
    have same := List.cons.inj head
    obtain ⟨rfl,rfl⟩ := same
    have qnil : Q=[] := List.eq_nil_of_length_eq_zero align.symm
    subst Q
    obtain ⟨x,y,z,a,b,c,d,e,f,o⟩ := W19FirstHostTriangle.realize _ _ _ rest.symm (bound mid)
    exact pack a b c d e f o
  | cons i U =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj head
    cases Q with
    | nil => simp at align
    | cons v V =>
      have eq : U.length=V.length := by simpa using align
      obtain ⟨x,y,z,ks,a,b,c,d,e,f,o⟩ := W19CrossHostTriangle.realize u h v w U V S R beforeLast
        eq rest last (fun t ht => bound pre t (List.mem_cons_of_mem _ ht)) (bound mid) (bound right)
      exact pack a b c d e f o

private theorem uEntry (u h w : Height) (xs beforeLast P Q S R : List Height)
    (head : u::xs=P++h::S) (last : beforeLast++[w]=u::xs)
    (align : P.length=Q.length) (rest : S.length=R.length)
    (post : fits S w=true) (preFit : fits beforeLast h=true) (right : fits R u=true) :
    HasEntry (u::xs) (Q++R) := by
  cases S with
  | nil =>
    have ending := List.append_singleton_inj.mp (last.trans head)
    have safe : ∀ t∈P,val t≤val h := by rw [←ending.1];exact bound preFit
    have rnil : R=[] := List.eq_nil_of_length_eq_zero rest.symm
    subst R
    rw [head,List.append_nil]
    obtain ⟨x,y,z,a,b,c,d,e,f,o⟩ := W19LastHostTriangle.realize P h Q align.symm safe
    apply pack _ _ c _ e f o <;> simpa only [List.map_append,List.map_cons,List.map_nil] using ‹_›
  | cons s ss =>
    cases R with
    | nil => simp at rest
    | cons j rs =>
      obtain ⟨S',w',hs⟩ := W19HeardPivot.splitLast s ss
      obtain ⟨T,v,ht⟩ := W19HeardPivot.splitLast j rs
      have eqx : P++h::(S'++[w'])=u::xs := by rw [hs,←head]
      have ends : (P++h::S')++[w']=beforeLast++[w] := by simpa [List.append_assoc] using eqx.trans last.symm
      obtain ⟨peq,weq⟩ := List.append_singleton_inj.mp ends
      subst w'
      have lens : S'.length=T.length := by
        have a := congrArg List.length hs;have b := congrArg List.length ht;simp at rest a b;omega
      have ssafe : ∀ t∈S',val t≤val w := by
        intro t hmem;apply bound post;rw [←hs];exact List.mem_append_left _ hmem
      have psafe : ∀ t∈P++h::S',val t≤val h := by rw [peq];exact bound preFit
      have rsafe : ∀ t∈T++[v],val t≤val u := by rw [ht];exact bound right
      obtain ⟨x,y,z,ks,a,b,c,d,e,f,o⟩ := W19ReverseCrossHostTriangle.realize u h w v P Q S' T xs
        align lens eqx ssafe psafe rsafe
      have res := pack a b c d e f o
      simpa only [eqx,List.append_assoc,ht] using res

private theorem adjEntry (h : Height) (P Q S R : List Height) (align : P.length=Q.length)
    (rest : S.length=R.length) (big : ∀ t∈P++h::S,val t≤val h)
    (adj : above h R.head?=true ∨ above h Q.getLast?=true) : HasEntry (P++h::S) (Q++R) := by
  rcases adj with ahead|behind
  · cases R with
    | nil => contradiction
    | cons j r =>
      have good : val h≤val j := of_decide_eq_true ahead
      obtain ⟨x,y,z,a,b,c,d,e,f,o⟩ := W19MiddleHostTriangle.realize P Q S r h j align.symm rest big good
      exact pack a b c d e f o
  · cases eq : Q.getLast? with
    | none => rw [eq] at behind;contradiction
    | some j =>
      obtain ⟨q,hq⟩ := List.getLast?_eq_some_iff.mp eq
      have good : val h≤val j := of_decide_eq_true (by simpa only [eq,above] using behind)
      have al : P.length=q.length+1 := by simpa [hq] using align
      obtain ⟨x,y,z,a,b,c,d,e,f,o⟩ := W19LeftHostTriangle.realize P q S R h j al rest big good
      rw [hq,List.append_assoc]
      exact pack a b c d e f o

theorem entry (X Y : List Height) (yes : recognizes X Y=true) (size : X.length=Y.length+1)
    (nonempty : X≠[]) : ∃ e : Entry,Checks e=true ∧ e.leftRecord=architectRecord (true,X.map val) ∧
      e.rightRecord=architectRecord (true,Y.map val) := by
  cases X with
  | nil => exact (nonempty rfl).elim
  | cons u xs =>
    obtain ⟨t,mem,ok⟩ := List.any_eq_true.mp yes
    obtain ⟨head,right,align⟩ := located [] [] (u::xs) Y rfl t mem
    change u::xs=t.p++t.h::t.s at head
    change Y=t.q++t.r at right
    have rest : t.s.length=t.r.length := by
      have e := congrArg List.length head
      have f := congrArg List.length right
      simp at e f size;omega
    obtain ⟨beforeLast,w,last⟩ := W19HeardPivot.splitLast u xs
    have hd : (u::xs).getLastD .one=w := by rw [←last,List.getLastD_concat]
    have dr : (u::xs).dropLast=beforeLast := by rw [←last,List.dropLast_concat]
    change test u ((u::xs).getLastD .one) xs (u::xs).dropLast t=true at ok
    simp only [test,hd,dr,Bool.or_eq_true,Bool.and_eq_true] at ok
    change HasEntry (u::xs) Y
    rw [right]
    have cases : (fits t.p u=true ∧ fits xs t.h=true ∧ fits t.q w=true) ∨
        (fits t.s w=true ∧ fits beforeLast t.h=true ∧ fits t.r u=true) ∨
        (fits (u::xs) t.h=true ∧ (above t.h t.r.head?=true ∨ above t.h t.q.getLast?=true)) := by tauto
    rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b⟩
    · exact sEntry u t.h w xs beforeLast t.p t.q t.s t.r head last align rest a b c
    · exact uEntry u t.h w xs beforeLast t.p t.q t.s t.r head last align rest a b c
    · rw [head]
      exact adjEntry t.h _ _ _ _ align rest (fun v hv => bound a v (by rwa [head])) b
end W19AnalyticCover
