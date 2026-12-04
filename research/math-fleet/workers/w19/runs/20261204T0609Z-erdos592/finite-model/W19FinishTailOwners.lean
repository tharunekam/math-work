/- SPDX-License-Identifier: Apache-2.0
Physical owner projections for a constant right height with an arbitrarily
long bounded BC suffix before termination.
-/
import W19FinishTailTurns
import W19SharedLeafSpan
import W19LaneSwap
namespace W19FinishTailOwners
open W19PredictedHeader W19MaskedOwnerTree W19OwnerTraversal W19GapTableDecoder W19GapSchedule
  W19AlignedPhysicalTrees W19LeafTape W19SharedLeafSpan W19HeardPivot W19FinishTailTurns

private theorem smallPeak (hs : List Height) (k : ℕ) (bound : ∀ t∈hs,val t≤k) : peak 0 hs≤k := by
  have aux (l : ℕ) (start : l≤k) : peak l hs≤k := by
    induction hs generalizing l with
    | nil => exact start
    | cons h t ih =>
      exact ih (fun x hx => bound x (by simp [hx])) _ (max_le start (bound h (by simp)))
  exact aux 0 (Nat.zero_le _)

private theorem constant (h : Height) (rs : List HeaderReader) (b : Bool) (k : ℕ) (low : k≤val h) :
    heard b k (rs.map (fun r => (h,r)))=List.replicate (rs.filter (fun r => r.reads b)).length (val h) := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    cases eq : r.reads b <;>
      simp [heard,eq,Nat.max_eq_right low,ih _ le_rfl,ih 0 (Nat.zero_le _),List.replicate_succ]

theorem bTree (P T : List Height) (w v : Height) (q e : ℕ) (host : val v≤val w)
    (tail : ∀ t∈T,val t≤val v) :
    ∃ y : Tree, leavesOf y=bMasks P.length q T.length++List.replicate e .first ∧
      actual false y=(true,List.replicate (q+1+e) (val v)) ∧
      actual true y=(true,(P++w::T).map val) := by
  let Z := List.replicate q v
  let E := List.replicate e HeaderReader.first
  let es : Tape := E.map (fun r => (v,r))
  let body := span .first Z v (paint T .second++es)
  let tape : Tape := paint (.three::P) .second++(w,.first)::body
  have esM : es.map Prod.snd=E := by simp [es,List.map_map,Function.comp_def]
  have starts : tape.map Prod.fst=.three::(P++w::body.map Prod.fst) := by
    simp [tape,(stamp (.three::P) .second).1]
  obtain ⟨y,ls,views⟩ := W19LeafTape.realize starts
  have ef : heard false (peak 0 T) es=List.replicate e (val v) := by
    simpa [es,E,List.filter_replicate,HeaderReader.reads] using constant v E false _ (smallPeak T _ tail)
  have et : heard true 0 es=[] := by
    simpa [es,E,List.filter_replicate,HeaderReader.reads] using constant v E true 0 (Nat.zero_le _)
  have bf : heard false 0 body=List.replicate (q+1+e) (val v) := by
    rw [show body=_ from rfl,heardOn false .first rfl,silent false 0 T .second rfl,ef]
    simp [Z,List.replicate_add,List.append_assoc]
  have bz : peak (val w) Z=val w := peakBound (fun t ht => (List.eq_of_mem_replicate ht) ▸ host)
  have bt : heard true (val w) body=val w::T.map val := by
    rw [show body=_ from rfl,heardOff true .first rfl,bz,Nat.max_eq_left host,hearing true T .second rfl,et,List.append_nil]
  have w3 : val w≤3 := by cases w <;> decide
  refine ⟨y,?_,?_,?_⟩
  · simpa [tape,body,masks,(stamp (.three::P) .second).2,(stamp T .second).2,esM,E,Z,
      bMasks,List.replicate_succ',List.append_assoc] using ls
  · rw [views,show tape=_ from rfl,silent false 0 (.three::P) .second rfl]
    change profile (max (peak 3 P) (val w)::heard false 0 body)=_
    rw [threeBound,Nat.max_eq_left w3,bf];rfl
  · rw [views,show tape=_ from rfl,hearing true (.three::P) .second rfl]
    simp [heard,HeaderReader.reads,bt,profile]

theorem cTree (v : Height) (n k t : ℕ) :
    ∃ z : Tree, leavesOf z=cMasks n k t ∧ actual false z=(true,List.replicate (k+1) (val v)) ∧
      actual true z=(true,List.replicate (n+t) (val v)) := by
  let rs := List.replicate (k+1) HeaderReader.second++List.replicate t HeaderReader.first
  let body : Tape := rs.map (fun r => (v,r))
  obtain ⟨z,lz,zf,zt⟩ := W19HeardPivot.root (List.replicate n v) body
  have e1 : heard false 0 body=List.replicate t (val v) := by
    simpa [body,rs,List.filter_replicate,HeaderReader.reads] using constant v rs false 0 (Nat.zero_le _)
  have e2 : heard true 0 body=List.replicate (k+1) (val v) := by
    simpa [body,rs,List.filter_replicate,HeaderReader.reads] using constant v rs true 0 (Nat.zero_le _)
  refine ⟨W19LaneSwap.flipTree z,?_,?_,?_⟩
  · rw [W19LaneSwap.masks,lz]
    simp [body,rs,cMasks,W19LaneSwap.swap,List.replicate_succ',List.append_assoc]
  · rw [W19LaneSwap.profile];simpa [e2] using zt
  · rw [W19LaneSwap.profile];change actual false z=_;rw [zf,e1,List.map_replicate,←List.replicate_add]
end W19FinishTailOwners
