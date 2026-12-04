/- SPDX-License-Identifier: Apache-2.0
A first-lane prefix ending in a shared leaf gives one root-opening mark
in each lane while preserving an arbitrary physical tail exactly.
-/
import W19LeafTape
namespace W19HeardPivot
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19GapTableDecoder W19GapSchedule
  W19AlignedPhysicalTrees W19LeafTape

theorem splitLast (h : Height) (xs : List Height) : ∃ p j,p++[j]=h::xs := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨[],h,rfl⟩
  | append_singleton xs j _ => exact ⟨h::xs,j,rfl⟩

theorem root (Z : List Height) (post : Tape) :
    ∃ t : Tree, leavesOf t=List.replicate Z.length .first++ .both::post.map Prod.snd ∧
      actual false t=(true,Z.map val++heard false 0 post) ∧ actual true t=(true,heard true 0 post) := by
  obtain ⟨p,j,eq⟩ := splitLast .three Z
  have pl : p.length=Z.length := by simpa using congrArg List.length eq
  let ts : Tape := paint p .first++(j,.both)::post
  have start : ts.map Prod.fst=.three::(Z++post.map Prod.fst) := by
    simpa [ts,(stamp p .first).1,List.append_assoc] using congrArg (fun l => l++post.map Prod.fst) eq
  obtain ⟨t,l,h⟩ := W19LeafTape.realize start
  have equalHeights : p.map val++[val j]=3::Z.map val := by
    simpa only [List.map_append,List.map_cons,List.map_nil,show val .three=3 from rfl] using congrArg (List.map val) eq
  have top : max (peak 0 p) (val j)=3 := by
    calc max (peak 0 p) (val j)=peak 0 (p++[j]) := by simp [peak,List.foldl_append]
         _=peak 3 Z := by rw [eq];rfl
         _=3 := threeBound Z
  have first : heard false 0 ts=3::(Z.map val++heard false 0 post) := by
    rw [show ts=_ from rfl,hearing false p .first rfl]
    simpa [heard,HeaderReader.reads,List.append_assoc] using congrArg (fun l => l++heard false 0 post) equalHeights
  have second : heard true 0 ts=3::heard true 0 post := by
    rw [show ts=_ from rfl,silent true 0 p .first rfl]; simp [heard,HeaderReader.reads,top]
  exact ⟨t,by simpa [ts,(stamp p .first).2,pl] using l,by rw [h,first];rfl,by rw [h,second];rfl⟩

theorem onlyHeard (b : Bool) (hs : List Height) (r : HeaderReader) (on : r.reads b=true) :
    heard b 0 (paint hs r)=hs.map val := by simpa [heard] using hearing b hs r on []

theorem onlySilent (b : Bool) (k : ℕ) (hs : List Height) (r : HeaderReader) (off : r.reads b=false) :
    heard b k (paint hs r)=[] := by simpa [heard] using silent b k hs r off []

theorem peakAppendPivot (P : List Height) (h : Height) (S : List Height)
    (bound : ∀ t∈P++h::S,val t≤val h) : peak 0 (P++h::S)=val h := by
  have carry (k : ℕ) (ts : List Height) (lo : k≤val h) (within : ∀ a∈ts,val a≤val h) :
      peak k ts≤val h := by
    induction ts generalizing k with
    | nil => exact lo
    | cons a u ih => exact ih _ (max_le lo (within a (by simp))) (fun x hx => within x (by simp [hx]))
  have pre := carry 0 P (Nat.zero_le _) (fun a ha => bound a (by simp [ha]))
  change (P++h::S).foldl _ 0=_
  rw [List.foldl_append,List.foldl_cons]
  change peak (max (peak 0 P) (val h)) S=_
  rw [Nat.max_eq_right pre]
  exact peakBound (fun t ht => bound t (by simp [ht]))
end W19HeardPivot
