/- SPDX-License-Identifier: Apache-2.0
A single winning pair payoff supported on the full nonflat late-quota
family forces a physical triangle. Its parameter ranges over all naturals.
-/
import W19SingletonZero
import W19SingletonOne
import W19SingletonTwo
import W19SingletonThree

namespace W19CommonLateTriangle
open W19PlainFinish W19GlobalTurns W19LateBranchRules W19FamilyReduction W19FixedPairTurns

theorem triangle_mono {P Q : Pay V V} (hp : ∀ z, Q z → P z) (t : Triangle Q) : Triangle P := by
  obtain ⟨a,b,c,i,j,k,l,m,n,s,x,y,z⟩ := t
  exact ⟨a,b,c,i,j,k,l,m,n,s,hp _ x,hp _ y,hp _ z⟩

theorem common (P : Pay V V) (supported : Promised P 0) (bad : ¬P none) (f : ℕ→ℕ)
    (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) : Triangle P := by
  rcases reduceFamily P supported bad f hf floor win with done | ⟨⟨k,hk⟩,h,Q,hh,le,only,w⟩
  · exact done
  · apply triangle_mono le
    let g : Fixed k := ⟨f∘h,hf.comp hh,Q,only,fun p => bad (le _ p)⟩
    have cases_k : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases cases_k with rfl | rfl | rfl | rfl
    · exact W19SingletonZero.run g floor w
    · exact W19SingletonOne.run g floor w
    · exact W19SingletonTwo.run g floor w
    · exact W19SingletonThree.run g floor w

theorem edges (P : Pay V V) (supported : Promised P 0) (bad : ¬P none) (f : ℕ→ℕ)
    (hf : StrictMono f) (floor : ℕ) (win : RootWin f P floor) (E : V → V → Prop)
    (accepted : ∀ ls x rs y b, P (some ((ls,x),(rs,y),b)) → E x y) :
    ∃ x y z, E x y ∧ E x z ∧ E y z := by
  obtain ⟨x,y,z,_,_,_,_,_,_,_,hxy,hxz,hyz⟩ := common P supported bad f hf floor win
  exact ⟨x,y,z,accepted _ _ _ _ _ hxy,accepted _ _ _ _ _ hxz,accepted _ _ _ _ _ hyz⟩

end W19CommonLateTriangle
