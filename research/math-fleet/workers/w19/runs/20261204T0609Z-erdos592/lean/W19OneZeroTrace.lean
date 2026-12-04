/- SPDX-License-Identifier: Apache-2.0
A physical one-left-cut/zero-right-cut trace exists above each starting
floor. After finding the actual left cut, the left suffix is read afresh
above all right Builder values.
-/
import W19OneLeafControl
namespace W19OneZeroTrace
open W19PlainFinish W19PlainFinish.Script W19CursorTransfer W19ControlShape W19MarkedCuts
  W19WeaveTokens W19ShapeCodec W19GlobalTurns W19ActualTraceCover W19EmptyTrace W19OneLeafControl

private def Sorted (floor : ℕ) (s : List Event) := (floor::s.filterMap Event.number).Pairwise (·<·)

private theorem zeroFloor {a s} (h : Sorted a s) : Sorted 0 s :=
  List.pairwise_cons.mpr ⟨fun n hn => (Nat.zero_le a).trans_lt ((List.pairwise_cons.mp h).1 n hn),
    (List.pairwise_cons.mp h).2⟩

private theorem bound (s : List ℕ) : ∃ N,∀ a∈s,a≤N := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons x s ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨max x n,fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ le_max_left _ _)
      (fun z => (hn a z).trans (le_max_right _ _))⟩

private theorem join {a N l r} (h : Sorted a l) (b : ∀n∈a::l.filterMap Event.number,n≤N)
    (h' : Sorted N r) : Sorted a (l++r) := by
  unfold Sorted
  rw [List.filterMap_append]
  exact List.pairwise_append.mpr ⟨h,(List.pairwise_cons.mp h').2,
    fun u hu v hv => (b u hu).trans_lt ((List.pairwise_cons.mp h').1 v hv)⟩

private theorem beforeL {l r w side} (pre : List Event) (h : Event.cut ∉ pre)
    (weave : Weave true l r w side) : Weave true (pre++l) r (pre++w) side := by
  induction pre with
  | nil => exact weave
  | cons e t ih =>
    exact .leftMove (fun eq => h (eq ▸ List.mem_cons_self)) (ih (fun ht => h (List.mem_cons_of_mem _ ht)))

private theorem beforeR {l r w side} (pre : List Event) (h : Event.cut ∉ pre)
    (weave : Weave false l r w side) : Weave false l (pre++r) (pre++w) side := by
  induction pre with
  | nil => exact weave
  | cons e t ih =>
    exact .rightMove (fun eq => h (eq ▸ List.mem_cons_self)) (ih (fun ht => h (List.mem_cons_of_mem _ ht)))

theorem oneZero (floor : ℕ) :
    ∃ t : Trace floor,t.side=true ∧ t.leftEvents.count .cut=1 ∧ t.rightEvents.count .cut=0 := by
  obtain ⟨s,x,read,sorted,zeros⟩ := zeroRead (node 1 (sub 2)) floor
  have hc := oneCut read (zeroFloor sorted) zeros
  have present : Event.cut∈s := by
    by_contra no
    have zz := List.count_eq_zero_of_not_mem no
    omega
  obtain ⟨pre,tail,rfl⟩ := List.append_of_mem present
  have pc : pre.count .cut=0 := by simp [List.count_append] at hc; omega
  obtain ⟨rest,resume⟩ := afterCut _ pre tail x read
  rw [List.filterMap_append] at sorted zeros
  have sp : Sorted floor pre := sorted.sublist ((List.sublist_append_left _ _).cons_cons floor)
  have pzero : ∀n∈pre.filterMap countEvent,n=0 :=
    fun n hn => zeros n (List.mem_append_left _ hn)
  obtain ⟨N,boundPre⟩ := bound (floor::pre.filterMap Event.number)
  obtain ⟨r,y,readRight,sortedR⟩ := plainRead (node 0 (sub 2)) (subFalsePlain 3) N
  let rs := Event.architect 0::r
  have rz : rs.count .cut=0 := by simpa [rs] using plainNoCuts _ (subFalsePlain 3) readRight
  have joined := join sp boundPre (show Sorted N rs from sortedR)
  obtain ⟨M,boundBoth⟩ := bound (floor::(pre++rs).filterMap Event.number)
  obtain ⟨us,v,ru,su,uz⟩ := zeroRead rest M
  have total := join joined boundBoth su
  have boundPre' : ∀n∈floor::pre.filterMap Event.number,n≤M := by
    rw [List.filterMap_append] at boundBoth
    exact fun n hn => boundBoth n (((List.sublist_append_left _ _).cons_cons floor).subset hn)
  let ls := pre++(.cut::us)
  have sl : Sorted floor ls := join sp boundPre' (show Sorted M (.cut::us) from su)
  have zls : ∀n∈ls.filterMap countEvent,n=0 := by
    intro n hn
    change n∈(pre++(.cut::us)).filterMap countEvent at hn
    rw [List.filterMap_append] at hn
    exact (List.mem_append.mp hn).elim (pzero n) (uz n)
  have lr : Reads (node 1 (sub 2)) ls v := resume us v ru
  have lc := oneCut lr (zeroFloor sl) zls
  have uc : us.count .cut=0 := by
    simp [ls,List.count_append,pc] at lc
    omega
  have back := beforeR rs (List.count_eq_zero.mp rz) (Weave.finishRight (List.count_eq_zero.mp uc))
  rw [List.append_nil] at back
  have woven := beforeL pre (List.count_eq_zero.mp pc) (Weave.leftCut back)
  refine ⟨⟨v,y,true,.architect 1::ls,rs,.architect 1::(pre++(rs++us)),
    .architect lr,.architect readRight,.leftMove (by decide) woven,?_⟩,rfl,?_,rz⟩
  · change Sorted floor (pre++(rs++us))
    simpa only [List.append_assoc] using total
  · simpa using lc

end W19OneZeroTrace
