/- SPDX-License-Identifier: Apache-2.0
A parity-checked owner word lifts to physical trees with precisely its masks,
allowing unread suffixes at the two owners whose cursors can remain live.
-/
import W19PhysicalRounds
namespace W19MaskWord
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19TreeScheduleCertificate W19PhysicalRounds
open W19ClockTraps (Owner Clocks advance bit)
open W19ExactBoard (leftNow)

def masks (o : Owner) : List Key → List HeaderReader
  | [] => []
  | (p,r)::ks => if p=o then r::masks o ks else masks o ks

def counted (n : Clocks) (o : Owner) (r : HeaderReader) : Clocks :=
  advance n ⟨o,r.reads false,r.reads true⟩

def Turns : Clocks → List Key → Prop
  | n,[] => leftNow n.ac=false ∧ leftNow n.bc=false
  | n,(o,r)::ks => turn n o ∧ Turns (counted n o r) ks

private structure Fits (s : World) (ks : List Key) (tail : Owner → List HeaderReader) : Prop where
  pendingMasks : ∀ o,pending (seat s o)=masks o ks++tail o
  active : ∀ o,(∃ c,seat s o=.opened c) ∨ masks o ks≠[]

private theorem playback (ks : List Key) (s : World) (tail : Owner → List HeaderReader)
    (closed : tail .c=[]) (fit : Fits s ks tail) (legal : Turns s.counts ks) : Ordered s ks := by
  induction ks generalizing s with
  | nil =>
    obtain ⟨a,b,c,cl⟩ := s
    obtain ⟨a',ha⟩ := (fit.active .a).resolve_right (by simp [masks])
    obtain ⟨b',hb⟩ := (fit.active .b).resolve_right (by simp [masks])
    obtain ⟨c',hc⟩ := (fit.active .c).resolve_right (by simp [masks])
    change a=.opened a' at ha
    change b=.opened b' at hb
    change c=.opened c' at hc
    subst a b c
    have last : remaining c'=[] := by simpa [masks,closed,seat,pending] using fit.pendingMasks .c
    obtain rfl := exhausted last
    exact Ordered.finish legal
  | cons k ks ih =>
    obtain ⟨o,r⟩ := k
    have need := fit.pendingMasks o
    simp only [masks] at need
    obtain ⟨⟨m,cmd,v⟩,ok,hm,rem⟩ := takeLeaf need
    change m=r at hm
    subst m
    refine Ordered.emit (o:=o) (m:=⟨r,cmd,v⟩) legal.1 ok (ih _ ⟨?_,?_⟩ ?_)
    · intro p
      by_cases eq : o=p
      · subst p; cases o <;> exact rem
      · have was := fit.pendingMasks p
        simp only [masks,if_neg eq] at was
        cases o <;> cases p <;> first | contradiction | exact was
    · intro p
      by_cases eq : o=p
      · subst p; left; cases o <;> exact ⟨_,rfl⟩
      · have was := fit.active p
        simp only [masks,if_neg eq] at was
        cases o <;> cases p <;> first | contradiction | exact was
    · cases o <;> exact legal.2

theorem ordered (x y z : Tree) (ks : List Key) (sa sb : List HeaderReader)
    (ha : leavesOf x=masks .a ks++sa) (hb : leavesOf y=masks .b ks++sb)
    (hc : leavesOf z=masks .c ks) (seen : ∀ o,masks o ks≠[])
    (legal : Turns ⟨0,0,0⟩ ks) : Ordered (initialWorld x y z) ks := by
  apply playback ks _ (fun | .a => sa | .b => sb | .c => []) rfl _ legal
  exact ⟨(fun | .a => ha | .b => hb | .c => by simpa [pending,seat,initialWorld] using hc),fun o => Or.inr (seen o)⟩
end W19MaskWord
