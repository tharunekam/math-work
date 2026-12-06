import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1

namespace Erdos64ShellCycles6.ShellDistance6Region2

open Erdos64MarkedTables.Distance6
open SimpleGraph

private def blockLength (i : ℕ) : ℕ :=
  (blockLengthData >>> (162*i)) &&& 5846006549323611672814739330865132078623730171903

private def blockStart (i : ℕ) : ℕ :=
  (blockStartData >>> (18*i)) &&& 262143

private def rowBlock (i : ℕ) : ℕ × ℕ :=
  let first := blockStart i
  let past := blockStart (i+1)
  (blockLength i,(blockData >>> first) % (2^(past-first)))

private def base (i : ℕ) : ℕ :=
  (baseData >>> (209*i)) &&& 822752278660603021077484591278675252491367932816789931674304511

private def fields (i : ℕ) : DecodedGraph :=
  let block := rowBlock (i/16)
  subsetRowFields 21 (base (i/32)) (finiteRowWord block (i%16))

private def rowActions (i : ℕ) : List (Outcome × LocalWitness) :=
  let r := fields i
  sharedRanklessActions i r.pivot r.neighborhoods r.matrix r.seen (r.order+(if r.order < 21 then 1 else 0)) r.residual

private def mask (i : ℕ) : ℕ := (fields i).edgeMask

private def active (i : ℕ) : Bool := decide (i ≤ 443 ∨ (1044 ≤ i ∧ i ≤ 1048))

private def kept (i : ℕ) : Bool := active i || decide (i = 1043)

private def rowOrder (i : ℕ) : ℕ := if kept i then (fields i).order else 0

private def db (i : ℕ) : SearchRow :=
  let r := fields i
  ⟨rowOrder i,unpackEdges r.edgeMask (rowOrder i),r.pivot,r.seen,(rowActions i).map Prod.fst⟩

private def witness (i j : ℕ) : LocalWitness :=
  ((rowActions i).map Prod.snd)[j]?.getD (.ordinary .none)

private def groupPresence (i : ℕ) : ℕ :=
  (groupPresenceData >>> (32*i)) &&& 4294967295

private def firstGuardRow (i : ℕ) : ℕ :=
  (firstGuardRowData >>> (10*i)) &&& 1023

private def guardPresence (i : ℕ) : ℕ :=
  (guardPresenceData >>> (21*i)) &&& 2097151

private def firstGuard (i : ℕ) : ℕ :=
  (firstGuardData >>> (12*i)) &&& 4095

private def guardWord (i : ℕ) : ℕ :=
  (guardWordData >>> (13*i)) &&& 8191

private def unpackChildren : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,bits => (bits &&& 8191) ||| (unpackChildren k (bits >>> 13) <<< 20)

private def growthGroup0 (i : ℕ) : ℕ :=
  (growthGroup0Data >>> (5*i)) &&& 31

private def growthGroup1 (i : ℕ) : ℕ :=
  (growthGroup1Data >>> (23*i)) &&& 8388607

private def growthGroup2 (i : ℕ) : ℕ :=
  (growthGroup2Data >>> (18*i)) &&& 262143

private def growthGroup3 (i : ℕ) : ℕ :=
  (growthGroup3Data >>> (53*i)) &&& 9007199254740991

private def growthGroup4 (i : ℕ) : ℕ :=
  (growthGroup4Data >>> (53*i)) &&& 9007199254740991

private def growthGroup5 (i : ℕ) : ℕ :=
  (growthGroup5Data >>> (66*i)) &&& 73786976294838206463

private def growthGroup6 (i : ℕ) : ℕ :=
  (growthGroup6Data >>> (66*i)) &&& 73786976294838206463

private def growthGroup7 (i : ℕ) : ℕ :=
  (growthGroup7Data >>> (79*i)) &&& 604462909807314587353087

private def growthGroup8 (i : ℕ) : ℕ :=
  (growthGroup8Data >>> (79*i)) &&& 604462909807314587353087

private def growthWord (i : ℕ) : ℕ :=
  if i = 0 ∨ 5552 ≤ i then 7 else
    if i < 3441 then
      if i < 1267 then
        if i < 15 then
          (growthGroup0 (i-1)) * 8 + 2
        else
          (growthGroup1 (i-15)) * 8 + 3
      else
        if i < 2737 then
          (growthGroup2 (i-1267)) * 8 + 4
        else
          ((let z := growthGroup3 (i-2737); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 5
    else
      if i < 4695 then
        if i < 4152 then
          ((let z := growthGroup4 (i-3441); (z &&& 134217727) ||| (unpackChildren 2 (z >>> 27) <<< 27))) * 8 + 6
        else
          ((let z := growthGroup5 (i-4152); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 5
      else
        if i < 5098 then
          ((let z := growthGroup6 (i-4695); (z &&& 134217727) ||| (unpackChildren 3 (z >>> 27) <<< 27))) * 8 + 6
        else
          if i < 5463 then
            ((let z := growthGroup7 (i-5098); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 5
          else
            ((let z := growthGroup8 (i-5463); (z &&& 134217727) ||| (unpackChildren 4 (z >>> 27) <<< 27))) * 8 + 6

private def before : ℕ → ℕ → ℕ
  | _,0 => 0
  | m,k+1 => before m k + (if m.testBit k then 1 else 0)

private def programs (i j : ℕ) : ℕ :=
  let group := i/32
  let offset := i%32
  let rows := groupPresence group
  if !rows.testBit offset then 0 else
    let row := firstGuardRow group + before rows offset
    let neighbors := guardPresence row
    if !neighbors.testBit j then 0 else
      guardWord (firstGuard row + before neighbors j)

private def matrixProgram : ℕ → ℕ → ℕ :=
  Erdos64ShellSearch6.EdgeMinimal.initialMatrixAddress programs (fun i => (fields i).matrix) (fun i => (fields i).pivot)

private def guard (i j k : ℕ) (E : EdgeList) : Bool := shellGrowthGuard matrixProgram growthWord 9 21 i j k E || localOK 6 k E (witness i j)

private theorem encoded (i : ℕ) : (db i).edges = unpackEdges (mask i) (db i).order := rfl

private theorem join {P : ℕ → Prop} {offset left right : ℕ}
    (a : ∀ j : Fin left, P (offset+j.val))
    (b : ∀ j : Fin right, P ((offset+left)+j.val)) :
    ∀ j : Fin (left+right), P (offset+j.val) := by
  intro j
  by_cases low : j.val < left
  · exact a ⟨j.val,low⟩
  · have inside : j.val-left < right := by have := j.isLt; omega
    have step := b ⟨j.val-left,inside⟩
    change P ((offset+left)+(j.val-left)) at step
    rwa [show (offset+left)+(j.val-left) = offset+j.val by omega] at step

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem diagram1043 {V : Type*} {G : SimpleGraph V} {a b : V} :
    (∃ xs, Placement G a b xs (db 1043).order (db 1043).edges) ↔ (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,4),(6,1),(6,5),(7,0),(8,1),(9,4),(10,7),(11,2)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)) := by
  have size : (db 1043).order = 12 := by decide +kernel
  have edges : (db 1043).edges = ([(2,0),(3,2),(4,3),(5,4),(6,1),(6,5),(7,0),(8,1),(9,4),(10,7),(11,2)] : List (ℕ × ℕ)) := by decide +kernel
  rw [size, edges]
  apply diagram_iff_marked_list
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private abbrev Good (i : ℕ) := (if active i then enhancedPairedRow (shellGrowthGuard matrixProgram growthWord 9 21) db mask 6 21 i (rowActions i) else true) = true
private abbrev Segment (offset length : ℕ) := ∀ j : Fin length, Good (offset+j.val)
private theorem append {a l r : ℕ} (hl : Segment a l) (hr : Segment (a+l) r) : Segment a (l+r) :=
  join (P := Good) (offset := a) (left := l) (right := r) hl hr

private theorem eightBlocks {a : ℕ}
    (h0 : Segment a 16)
    (h1 : Segment (a+16) 16)
    (h2 : Segment (a+32) 16)
    (h3 : Segment (a+48) 16)
    (h4 : Segment (a+64) 16)
    (h5 : Segment (a+80) 16)
    (h6 : Segment (a+96) 16)
    (h7 : Segment (a+112) 16)
    : Segment a 128 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

private theorem eightPages {a : ℕ}
    (h0 : Segment a 128)
    (h1 : Segment (a+128) 128)
    (h2 : Segment (a+256) 128)
    (h3 : Segment (a+384) 128)
    (h4 : Segment (a+512) 128)
    (h5 : Segment (a+640) 128)
    (h6 : Segment (a+768) 128)
    (h7 : Segment (a+896) 128)
    : Segment a 1024 :=
  (append (append (append h0 h1) (append h2 h3)) (append (append h4 h5) (append h6 h7)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan0 : Segment 0 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan128 : Segment 128 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan256 : Segment 256 128 :=
  by apply eightBlocks <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan384 : Segment 384 16 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan400 : Segment 400 16 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan416 : Segment 416 16 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan432 : Segment 432 12 :=
  by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checkedSpan1044 : Segment 1044 5 :=
  by decide +kernel

private theorem in_checked_span {lo size i : ℕ} (span : Segment lo size) (low : lo ≤ i) (high : i < lo+size) : Good i := by
  have result := span ⟨i-lo, by omega⟩
  simpa only [show lo+(i-lo)=i by omega] using result

private theorem activeRows (i : ℕ) (live : active i = true) : Good i := by
  have inside : i ≤ 443 ∨ (1044 ≤ i ∧ i ≤ 1048) := of_decide_eq_true live
  rcases inside with range | range
  · exact in_checked_span (lo := 0) (size := 444) (append (append (append checkedSpan0 checkedSpan128) (append checkedSpan256 checkedSpan384)) (append (append checkedSpan400 checkedSpan416) checkedSpan432)) (by omega) (by omega)
  · exact in_checked_span (lo := 1044) (size := 5) checkedSpan1044 (by omega) (by omega)

private theorem allRows {V : Type*} {G : SimpleGraph V} {a b : V}
    (no0 : ¬ (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,4),(6,1),(6,5),(7,0),(8,1),(9,4),(10,7),(11,2)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a)))
    (i : Fin 1049) (present : ∃ xs, Placement G a b xs (db i).order (db i).edges) :
    guardedRowValid db guard 21 i = true := by
  by_cases live : active i = true
  · apply enhancedMaskedRow_sound (shellGrowthGuard matrixProgram growthWord 9 21) db mask witness encoded 6 21 i
    apply enhancedPairedRow_sound (shellGrowthGuard matrixProgram growthWord 9 21) db mask witness 6 21 i (rowActions i) rfl (fun _ => rfl)
    have ok : Good i := activeRows i live
    simpa [Good, live] using ok
  · have dead : active i = false := by cases h : active i <;> simp_all
    by_cases hit0 : i.val = 1043
    · exact (no0 (diagram1043.mp (by simpa only [hit0] using present))).elim
    obtain ⟨xs, placed⟩ := present
    exact (marked_order_zero_impossible placed (by simp [db, rowOrder, kept, dead, hit0])).elim

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem complete {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (connected : G.Connected)
    (distance : G.dist a b = 6) (cap : Fintype.card V ≤ 21)
    (floor : ∀ v, 2 ≤ G.degree v) (ordinary : ∀ v, v ≠ a → v ≠ b → 3 ≤ G.degree v)
    (atA : G.degree a ≤ 2) (atB : G.degree b ≤ 2)
    (near : ∀ c, G.Adj a c ∨ G.Adj b c → G.degree c = 3)
    (no0 : ¬ (∃ xs : List V, xs.length = 12 ∧ xs.Nodup ∧ xs.take 2 = [a,b] ∧ ∀ e ∈ ([(2,0),(3,2),(4,3),(5,4),(6,1),(6,5),(7,0),(8,1),(9,4),(10,7),(11,2)] : List (ℕ × ℕ)), G.Adj ((xs[e.1]?).getD a) ((xs[e.2]?).getD a))) : Dyadic G := by
  apply shell_search_from_marked_row (total := 1049) (root := 1048) G
    distance cap floor ordinary atA atB near matrixProgram growthWord 9 db witness (by decide)
  · exact marked_root_of_distance G connected (by decide : 0 < 6) distance (db 1048) [0,1,2,3,4,5,6] (by decide +kernel)
  · exact allRows no0

end Erdos64ShellCycles6.ShellDistance6Region2

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro V _ G _ a b conn distance cap floor ordinary atA atB near no0
  exact Erdos64ShellCycles6.ShellDistance6Region2.complete G conn distance cap floor ordinary atA atB near no0
