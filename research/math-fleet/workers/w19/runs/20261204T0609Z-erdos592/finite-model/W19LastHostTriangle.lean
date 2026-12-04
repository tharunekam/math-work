/- SPDX-License-Identifier: Apache-2.0
Every final-gap-maximal left profile supports a genuine fixed-record triangle
with every right profile of the required length. The physical construction
formalizes the U(m-1) nesting schedule in NESTING.md.
-/
import W19LeafTape
import W19LastHostTurns
import W19FirstHostTriangle
namespace W19LastHostTriangle
open W19PredictedHeader W19MaskedOwnerTree W19GapTableDecoder W19GapSchedule W19OwnerTraversal
  W19AlignedPhysicalTrees W19LeafTape W19TreeScheduleCertificate W19ExactChoices W19ExactWord

private theorem splitLast (h : Height) (xs : List Height) : ∃ p j,p++[j]=h::xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[],h,rfl⟩
  | append_singleton xs j _ => exact ⟨h::xs,j,rfl⟩

private theorem carry (k m : ℕ) (ts : List Height) (lo : k≤m) (bounds : ∀ h∈ts,val h≤m) :
    peak k ts≤m := by
  induction ts generalizing k with
  | nil => exact lo
  | cons a u ih => exact ih _ (max_le lo (bounds a (by simp))) (fun x hx => bounds x (by simp [hx]))

private def pivot (p : List Height) (j : Height) (post : Tape) :=
  paint p .first ++ (j,.both)::post

private theorem views (p : List Height) (j : Height) (Z : List Height) (eq : p++[j]=.three::Z)
    (post : Tape) : heard false 0 (pivot p j post)=3::(Z.map val++heard false 0 post) ∧
    heard true 0 (pivot p j post)=3::heard true 0 post := by
  have heads : p.map val++[val j]=3::Z.map val := by
    simpa only [List.map_append,List.map_cons,List.map_nil,show val .three=3 from rfl] using congrArg (List.map val) eq
  have top : max (peak 0 p) (val j)=3 := by
    calc max (peak 0 p) (val j)=peak 0 (p++[j]) := by simp [peak,List.foldl_append]
         _=peak 3 Z := by rw [eq]; rfl
         _=3 := threeBound Z
  constructor
  · rw [pivot,hearing false p .first rfl]
    simpa [heard,HeaderReader.reads,List.append_assoc] using congrArg (fun l => l++heard false 0 post) heads
  · rw [pivot,silent true 0 p .first rfl]; simp [heard,HeaderReader.reads,top]

private theorem starts (p : List Height) (j : Height) (Z : List Height) (eq : p++[j]=.three::Z) (post : Tape) :
    (pivot p j post).map Prod.fst=.three::(Z++post.map Prod.fst) := by
  simpa [pivot,(stamp p .first).1,List.append_assoc] using congrArg (fun l => l++post.map Prod.fst) eq

private theorem masks (p : List Height) (j : Height) (post : Tape) :
    (pivot p j post).map Prod.snd=List.replicate p.length .first++ .both::post.map Prod.snd := by
  simp [pivot,(stamp p .first).2]

theorem realize (T : List Height) (h : Height) (Y : List Height) (size : Y.length=T.length)
    (big : ∀ a∈T,val a≤val h) :
    ∃ x y z : Tree, actual false x=(true,T.map val++[val h]) ∧ actual true x=(true,T.map val++[val h]) ∧
      actual false y=(true,Y.map val) ∧ actual true y=(true,T.map val++[val h]) ∧
      actual false z=(true,Y.map val) ∧ actual true z=(true,Y.map val) ∧
      Ordered (initialWorld x y z) (W19LastHostTurns.startKeys T.length T.length) := by
  obtain ⟨p,j,hp⟩ := splitLast .three T
  obtain ⟨q,k,hq⟩ := splitLast .three Y
  have plen : p.length=T.length := by simpa using congrArg List.length hp
  have qlen : q.length=Y.length := by simpa using congrArg List.length hq
  let ax : Tape := paint T .second++[(h,.both)]
  let bys : Tape := paint T .second++[(h,.second)]
  let cz : Tape := paint Y .second
  obtain ⟨x,lx,px⟩ := W19LeafTape.realize (starts p j T hp ax)
  obtain ⟨y,ly,py⟩ := W19LeafTape.realize (starts q k Y hq bys)
  obtain ⟨z,lz,pz⟩ := W19LeafTape.realize (starts q k Y hq cz)
  have le := carry 0 (val h) T (Nat.zero_le _) big
  have a1 : heard false 0 ax=[val h] := by rw [show ax=_ from rfl,silent false 0 T .second rfl];simp [heard,HeaderReader.reads,Nat.max_eq_right le]
  have a2 : heard true 0 ax=T.map val++[val h] := by rw [show ax=_ from rfl,hearing true T .second rfl];simp [heard,HeaderReader.reads]
  have b1 : heard false 0 bys=[] := by rw [show bys=_ from rfl,silent false 0 T .second rfl];rfl
  have b2 : heard true 0 bys=T.map val++[val h] := by rw [show bys=_ from rfl,hearing true T .second rfl];simp [heard,HeaderReader.reads]
  have c1 : heard false 0 cz=[] := by simpa [cz,heard] using silent false 0 Y .second rfl []
  have c2 : heard true 0 cz=Y.map val := by simpa [cz,heard] using hearing true Y .second rfl []
  refine ⟨x,y,z,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [px,(views p j T hp ax).1,a1];rfl
  · rw [px,(views p j T hp ax).2,a2];rfl
  · rw [py,(views q k Y hq bys).1,b1,List.append_nil];rfl
  · rw [py,(views q k Y hq bys).2,b2];rfl
  · rw [pz,(views q k Y hq cz).1,c1,List.append_nil];rfl
  · rw [pz,(views q k Y hq cz).2,c2];rfl
  · apply W19LastHostTurns.ordered
    · simpa [masks,ax,(stamp T .second).2,plen] using lx
    · simpa [masks,bys,(stamp T .second).2,qlen,size] using ly
    · simpa [masks,cz,(stamp Y .second).2,qlen,size] using lz

theorem triangle (g : Family) (T : List Height) (h : Height) (Y : List Height) (size : Y.length=T.length)
    (big : ∀ a∈T,val a≤val h) (hl : g.leftRecord=architectRecord (true,(T++[h]).map val))
    (hr : g.rightRecord=architectRecord (true,Y.map val)) (floor : ℕ)
    (win : W19FamilyReduction.RootWin g.f g.pay floor) : ExactTriangle g := by
  obtain ⟨x,y,z,aa,ab,ba,bb,ca,cb,o⟩ := realize T h Y size big
  exact W19GapSchedule.triangle g x y z _ _ _ (by simpa using hl) hr aa ab ba bb ca cb o floor win
end W19LastHostTriangle
