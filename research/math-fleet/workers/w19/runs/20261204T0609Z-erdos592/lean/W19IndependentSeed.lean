/- SPDX-License-Identifier: Apache-2.0
The physical nine-gap argument is invariant under replacing word lengths
by separate graph seeds. Both vertices still depend only on one source.
-/
import W19SeededSchedule
import W19ScheduledNine
import W19ScheduleAcceptance
namespace W19IndependentSeed
open W19FreedomProgram W19EmissionBlocks W19PrunedGeometry W19FourLevelExtraction
open W19DecoratedEmission W19SeededSchedule W19PhysicalHeights W19FirstRunSemantics
open W19ThirteenSerialization W19ScanChunkBridge W19FirstRunGraph
theorem pieces {a b : ℕ} {height x y} (s : Scheduled a b height x y) :
    ∃ A B T, s.ds=A::B::T ∧ erase A = (false,s.p.u) ∧ erase B = (true,s.p.z) ∧
       T.map erase = s.p.gs ∧ ∀ d∈T, Controlled (erase d) := by
  obtain ⟨a,l,he,ha,hl⟩ := List.map_eq_cons_iff.mp s.erase_eq
  obtain ⟨b,T,hr,hb,ht⟩ := List.map_eq_cons_iff.mp hl
  refine ⟨a,b,T,he.trans (congrArg (a::·) hr),ha,hb,ht,?_⟩
  intro d hd
  apply s.p.controlled
  rw [← ht]
  exact List.mem_map_of_mem hd

theorem owners {a b : ℕ} {height x y} (s : Scheduled a b height x y) :
    s.ds.map Prod.fst = false :: true :: shape 5 := by
  have h := congrArg (List.map Prod.fst) s.erase_eq
  simpa [erase,rawBlocks,List.map_map,Function.comp_def,s.p.sides] using h

theorem nonempty {a b : ℕ} {height x y} (s : Scheduled a b height x y) : ∀ d∈s.ds, d.2 ≠ [] := by
  obtain ⟨A,B,T,hds,ha,hb,_,hT⟩ := pieces s
  have hini (d : Decor) (h : Initial (erase d)) : d.2 ≠ [] := by
    obtain ⟨l,k,r,hr⟩ := h
    intro eq
    simp [erase,eq] at hr
  have hcon (d : Decor) (h : Controlled (erase d)) : d.2 ≠ [] := by
    obtain ⟨k,r,hr⟩ := h
    intro eq
    simp [erase,eq] at hr
  intro d hd
  rw [hds] at hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hini _ (ha.symm ▸ s.p.firstA)
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hini _ (hb.symm ▸ s.p.firstB)
  exact hcon _ (hT d hd)
def leafHeightFlag (l : Leaf) : ℕ × Bool := (l.2.val+1,l.1.2)

private theorem controlled_body (d : Decor) (h : Controlled (erase d)) :
    d.2.map leafHeightFlag = body (chunkOf d.2) := by
  obtain ⟨x,xs,h⟩ := h
  change d.2.map Prod.fst=(x,true)::W19FreedomProgram.plain xs at h
  cases hd : d.2 with
  | nil => simp [hd] at h
  | cons l ls =>
    rw [hd,List.map_cons] at h
    obtain ⟨hh,ht⟩ := List.cons.inj h
    have hall (a : Leaf) (ha : a∈ls) : a.1.2=false := by
      have hm : a.1∈W19FreedomProgram.plain xs := ht ▸ List.mem_map_of_mem ha
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
      exact congrArg Prod.snd hi.symm
    have tail_eq : ls.map leafHeightFlag = W19ScanChunkBridge.plain (ls.map Prod.snd) := by
      simp only [W19ScanChunkBridge.plain,List.map_map]
      apply List.map_congr_left
      intro a ha
      simp [leafHeightFlag,hall a ha]
    simp only [List.map_cons,chunkOf,body,tail_eq]
    change (l.2.val+1,l.1.2)::_ = _
    rw [hh]

private theorem take_cons (b : Bool) (d : Decor) (ds : List Decor) :
    takeSide b (d::ds)=if d.1=b then d.2++takeSide b ds else takeSide b ds := by
  cases d
  rfl

private theorem take_nil (b : Bool) : takeSide b []=[] := rfl

theorem colours {height : W4 → List (Fin 4)} {a b : ℕ} {x y : W4} (s : Scheduled a b height x y) :
    s.ds.map Prod.fst=[false,true]++shape 5 := by
  calc
    _ = (s.ds.map erase).map Prod.fst := by simp [erase,List.map_map,Function.comp_def]
    _ = _ := by rw [s.erase_eq]; simp [rawBlocks,s.p.sides]

theorem scheduled_nine {height : W4 → List (Fin 4)} {a b : ℕ} {x y : W4} (s : Scheduled a b height x y)
    (ha : (scan 0 ((takeSide false s.ds).map leafHeightFlag)).1=[4,4,2,3,4,3,2])
    (hb : (scan 0 ((takeSide true s.ds).map leafHeightFlag)).1=[4,4,1,1,1,1]) :
    Nine (chunks s.ds) := by
  let d := blockAt s.ds
  have col := colours s
  have hds : s.ds=[d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7,d 8,d 9,d 10,d 11,d 12] := (ofFn_blocks s.ds (length_of_colours col)).symm
  have he : [erase (d 0),erase (d 1),erase (d 2),erase (d 3),erase (d 4),erase (d 5),erase (d 6),erase (d 7),erase (d 8),erase (d 9),erase (d 10),erase (d 11),erase (d 12)] = rawBlocks s.p :=
    (congrArg (List.map erase) hds).symm.trans s.erase_eq
  have hg : [erase (d 2),erase (d 3),erase (d 4),erase (d 5),erase (d 6),erase (d 7),erase (d 8),erase (d 9),erase (d 10),erase (d 11),erase (d 12)] = s.p.gs :=
    (List.cons.inj (List.cons.inj he).2).2
  have ok (i : Fin 13) (hi : erase (d i)∈[erase (d 2),erase (d 3),erase (d 4),erase (d 5),erase (d 6),erase (d 7),erase (d 8),erase (d 9),erase (d 10),erase (d 11),erase (d 12)]) :
      (d i).2.map leafHeightFlag=body (chunkOf (d i).2) :=
    controlled_body _ (s.p.controlled _ (hg ▸ hi))
  have c0 : (d 0).1=false := blockAt_colour col 0
  have c1 : (d 1).1=true := blockAt_colour col 1
  have c2 : (d 2).1=false := blockAt_colour col 2
  have c3 : (d 3).1=true := blockAt_colour col 3
  have c4 : (d 4).1=false := blockAt_colour col 4
  have c5 : (d 5).1=true := blockAt_colour col 5
  have c6 : (d 6).1=false := blockAt_colour col 6
  have c7 : (d 7).1=true := blockAt_colour col 7
  have c8 : (d 8).1=false := blockAt_colour col 8
  have c9 : (d 9).1=true := blockAt_colour col 9
  have c10 : (d 10).1=false := blockAt_colour col 10
  have c11 : (d 11).1=true := blockAt_colour col 11
  have c12 : (d 12).1=false := blockAt_colour col 12
  have p2 := ok 2 (by simp)
  have p3 := ok 3 (by simp)
  have p4 := ok 4 (by simp)
  have p5 := ok 5 (by simp)
  have p6 := ok 6 (by simp)
  have p7 := ok 7 (by simp)
  have p8 := ok 8 (by simp)
  have p9 := ok 9 (by simp)
  have p10 := ok 10 (by simp)
  have p11 := ok 11 (by simp)
  have p12 := ok 12 (by simp)
  apply nine_of_scans (chunks s.ds) ((d 0).2.map leafHeightFlag) ((d 1).2.map leafHeightFlag)
  · rw [hds] at ha
    change (scan 0 (_++(leftRuns (fun i => chunkOf (d i).2)).flatMap body)).1=_
    simpa only [take_cons,take_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,
      Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,List.map_append,List.map_nil,List.append_nil,
      leftRuns,List.flatMap_cons,List.flatMap_nil,p2,p4,p6,p8,p10,p12,List.append_assoc] using ha
  · rw [hds] at hb
    change (scan 0 (_++(rightRuns (fun i => chunkOf (d i).2)).flatMap body)).1=_
    simpa only [take_cons,take_nil,c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,
      Bool.false_eq_true,Bool.true_eq_false,if_false,if_true,List.map_append,List.map_nil,List.append_nil,
      rightRuns,List.flatMap_cons,List.flatMap_nil,p3,p5,p7,p9,p11,List.append_assoc] using hb

theorem scan_input (ts : List Token) (hs : List (Fin 4)) :
    (ts.zip hs).map leafHeightFlag=tagged (hs.map (fun c => c.val+1)) ts := by
  induction ts generalizing hs with
  | nil => simp [tagged]
  | cons t ts ih =>
    cases hs with
    | nil => simp [tagged]
    | cons h hs => simp [leafHeightFlag,tagged,ih]

theorem physical_nine {a b : ℕ} {x y : W4} (s : Scheduled a b physicalCodes x y) : Nine (chunks s.ds) := by
  apply scheduled_nine s
  · rw [s.left,scan_input,decoded_codes]
    exact scanned_A x _ s.p.paintedA
  · rw [s.right,scan_input,decoded_codes]
    exact scanned_B y _ s.p.paintedB

theorem arc {a b : ℕ} {x y : W4} (p : Pattern a b x y) :
    Arc (vertex a physicalCodes x) (vertex b physicalCodes y) := by
  obtain ⟨s⟩ := schedule p physicalCodes (fun w => (code_length w).symm)
  apply to_arc s
  rw [serialize _ _ _ (owners s) (nonempty s)]
  exact nine_accept _ (physical_nine s)
end W19IndependentSeed
