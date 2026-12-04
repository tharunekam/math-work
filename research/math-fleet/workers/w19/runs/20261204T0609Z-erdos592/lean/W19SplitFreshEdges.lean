/- SPDX-License-Identifier: Apache-2.0
One sufficiently late, fixed child and one fixed record pair can avoid every
finite set of physical endpoints. Marked leaves contribute genuine vertex
coordinates, and each side eventually has more of them than the whole
prescribed chronological prefix can contain.
-/
import W19SplitGrowthWitness
namespace W19SplitFreshEdges
open W19MarkedCuts W19ControlShape W19CursorTransfer W19GlobalTurns W19ActualTraceCover
  W19PhysicalTrace W19SplitGrowthWitness W19SplitTracePrefix W19FamilyReduction W19GamePrediction
  W19IncreasingRecordBarrier W19FixedOrEscaping W19StrictRecordGrowth W19UnmarkedInsideObstruction
noncomputable section

theorem token_bounds (ts : List Token) :
    (ts.flatMap Token.trace).count .cut≤(ts.filterMap Token.physical).length ∧
    (ts.filterMap Token.physical).Sublist ((ts.flatMap Token.trace).filterMap Event.number) := by
  induction ts with
  | nil => exact ⟨le_rfl,.slnil⟩
  | cons t ts ih =>
    cases t with
    | arch n =>
      refine ⟨?_,ih.2⟩
      change (Event.architect n::ts.flatMap Token.trace).count .cut≤(ts.filterMap Token.physical).length
      simpa using ih.1
    | index n =>
      refine ⟨?_,ih.2.cons n⟩
      change (Event.builder n::ts.flatMap Token.trace).count .cut≤(ts.filterMap Token.physical).length
      simpa using ih.1
    | cell n =>
      exact ⟨by simpa [Token.trace,Token.physical] using ih.1.trans (Nat.le_succ _),ih.2.cons_cons n⟩
    | marked n =>
      exact ⟨by simpa [Token.trace,Token.physical] using Nat.succ_le_succ ih.1,ih.2.cons_cons n⟩

theorem physical_bounds {s : List Event} {x : V} (read : Reads (root 2) s x)
    (sorted : (0::s.filterMap Event.number).Pairwise (·<·)) :
    s.count .cut≤(transcript 3 x).length ∧
      (transcript 3 x).Sublist (s.filterMap Event.number) := by
  obtain ⟨ts,he,hp,_⟩ := rootPhysical 2 read sorted
  simpa only [he,hp] using token_bounds ts

theorem escaping_cell {xs pre tail : List ℕ} {M : ℕ} (sub : xs.Sublist (pre++tail))
    (large : pre.length<xs.length) (late : ∀ v∈tail,M<v) : ∃ x∈xs,M<x := by
  by_contra! small
  let keep (v : ℕ) := decide (v≤M)
  have all : xs.filter keep=xs := List.filter_eq_self.mpr (fun v hv => by simpa [keep] using small v hv)
  have none : tail.filter keep=[] := List.filter_eq_nil_iff.mpr (fun v hv => by simpa [keep] using late v hv)
  have bound := (sub.filter keep).length_le
  rw [all,List.filter_append,none,List.append_nil] at bound
  exact large.not_ge (bound.trans (List.length_filter_le _ _))

theorem both_large {G : SimpleGraph V} {floor pre move tail k bound}
    (w : Certificate floor (markedInside G) pre move tail k bound) (M : ℕ)
    (late : ∀ i,M<tail i) (big : 6*((pre.filterMap Event.number).length+1)+8<bound) :
    (∃ x∈transcript 3 w.trace.x,M<x) ∧ ∃ y∈transcript 3 w.trace.y,M<y := by
  obtain ⟨_,_,eq,le⟩ := graph_facts w
  obtain ⟨l,r⟩ := w.trace.woven.localNumbers
  have sorted : (0::w.trace.allEvents.filterMap Event.number).Pairwise (·<·) :=
    List.pairwise_cons.mpr ⟨fun a ha => (Nat.zero_le floor).trans_lt ((List.pairwise_cons.mp w.trace.sorted).1 a ha),
      (List.pairwise_cons.mp w.trace.sorted).2⟩
  obtain ⟨xl,xsub⟩ := physical_bounds w.trace.leftRead (sorted.sublist (l.cons_cons 0))
  obtain ⟨yl,ysub⟩ := physical_bounds w.trace.rightRead (sorted.sublist (r.cons_cons 0))
  have es : w.trace.allEvents.filterMap Event.number=
      (pre.filterMap Event.number++[move])++w.suffix.filterMap Event.number := by
    rw [w.events,List.filterMap_append]
    simp [Event.number]
  have after (v) (hv : v∈w.suffix.filterMap Event.number) : M<v := by
    obtain ⟨i,rfl⟩ := w.late v hv
    exact late i
  have xs := es ▸ xsub.trans l
  have ys := es ▸ ysub.trans r
  constructor
  · exact escaping_cell xs (by simp only [List.length_append,List.length_singleton]; omega) after
  · exact escaping_cell ys (by simp only [List.length_append,List.length_singleton]; omega) after

private theorem member_sum {n : ℕ} {xs : List ℕ} (h : n∈xs) : n≤xs.sum := by
  induction xs with
  | nil => contradiction
  | cons x xs ih => rcases List.mem_cons.mp h with rfl|h; simp; exact (ih h).trans (Nat.le_add_left _ _)

theorem fixed_child_fresh {G : SimpleGraph V} {g h : ℕ→ℕ} {floor p kids c}
    (live : Supported (markedInside G) g h floor p kids c) (strict : StrictMono (g∘h))
    (n : ℕ) (hn : Encodable.encode p≤n)
    (big : 6*((addressEvents g (rootGame floor) p).filterMap Event.number).length+14 <
      weight (c (Encodable.encode p))+(n-Encodable.encode p)) (forbidden : List V) :
    ∃ t : Trace floor, G.Adj t.x t.y ∧ t.side=true ∧ record t.label=c n ∧
      t.x∉forbidden ∧ t.y∉forbidden ∧ ∃ suffix,
      t.allEvents=addressEvents g (rootGame floor) p ++ .builder ((g∘h) n)::suffix := by
  let M := (forbidden.flatMap (transcript 3)).sum
  let s (i : ℕ) := (M+1)+i
  have hs : StrictMono s := fun _ _ h => Nat.add_lt_add_left h _
  obtain ⟨w⟩ := (live n hn).2.2.2 s hs
  obtain ⟨⟨a,ha,al⟩,⟨b,hb,bl⟩⟩ := both_large w M
    (fun i => (show M<s i by dsimp [s]; omega).trans_le (strict.id_le _)) (by omega)
  have exclude (v : V) (z : ℕ) (hz : z∈transcript 3 v) (lo : M<z) : v∉forbidden := by
    intro hv
    exact lo.not_ge (member_sum (List.mem_flatMap.mpr ⟨v,hv,hz⟩))
  obtain ⟨edge,dir,_,_⟩ := graph_facts w
  exact ⟨_,edge,dir,w.exactRecord,exclude _ _ ha al,exclude _ _ hb bl,_,w.events⟩

end
end W19SplitFreshEdges
