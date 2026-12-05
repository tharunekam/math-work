import HookContentMarkerAncestors
import HookContentLowerJoin
import HCOwnPathBarrier
import GeometricPriority
import HCForwardVisits
import HookContentReplay

/-! # The recorded endpoint is the first candidate of the reverse hook-content algorithm -/

namespace TableauFleet

/-- Every competing hook gives a successful path, and the true forward
path precedes it in the actual ordering used by HC*. -/
theorem hcForward_candidate_priority (μ : YoungDiagram) (t h : HCGrid) (p : Cell)
    (hp : p ∈ μ.cells) (prev : HCOldCandidates μ t h p) (path : List Cell)
    (raw : let out := hcForwardWalk μ.cells (hcFuel μ.cells) t p
      hcBackPath μ.cells out.1 p (μ.cells.card+1) out.2 = some path)
    (visits : ∀ z ∈ path, ∃ n, (hcForwardWalk μ.cells n t p).2 = z)
    (c : Cell) (enroll : hcEnrolled μ.cells (hcInsert μ.cells (t,h) p).2 p c) :
    ∃ ys, hcCandidatePath μ.cells (hcInsert μ.cells (t,h) p).1
      (hcInsert μ.cells (t,h) p).2 p c ys ∧
      compare (hcPathKey path) (hcPathKey ys) ≠ .gt := by
  let out := hcForwardWalk μ.cells (hcFuel μ.cells) t p
  let e := out.2
  let u := out.1
  let v := (hcInsert μ.cells (t,h) p).2
  let a := hcHookStart v p c
  have ok : hcBackPath μ.cells u p (μ.cells.card+1) e = some path := raw
  have tr := (hcBackPath_compared _ _ _ _ _ _ ok).trace
  have ar : a.1 = c.1 := rfl
  have ac : p.2 ≤ a.2 := Nat.le_add_right _ _
  obtain ⟨em,er,ec,_⟩ := hcWalk_preserves μ.cells (hcFuel μ.cells) t p hp
  change p.1 ≤ e.1 at er
  change p.2 ≤ e.2 at ec
  rcases lt_trichotomy c.1 e.1 with above | same | below
  · let d : Cell := (c.1+1,p.2)
    let b := hcHookStart h (hcDown p) d
    obtain ⟨xs,older,shift,strict⟩ := hcUpper_oldCandidate μ t h p c hp prev enroll above
    have bm : b ∈ μ.cells := older.2.1
    have old := hcBackPath_compared _ _ _ _ _ _ older.2.2
    have supp := hcBackPath_mem _ _ _ _ _ _ bm older.2.2
    have eq : b = hcDown (hcRight a) := shift
    have br : b.1 = a.1+1 := congrArg Prod.fst eq
    have bc : b.2 = a.2+1 := congrArg Prod.snd eq
    have am : a ∈ μ.cells := μ.up_left_mem
      (show a.1 ≤ b.1 from (Nat.le_succ a.1).trans_eq br.symm)
      (show a.2 ≤ b.2 from (Nat.le_succ a.2).trans_eq bc.symm) bm
    obtain ⟨z,hz,east,row⟩ := hcShifted_east_witness μ t (hcDown p) p b e xs path
      old supp tr visits hp rfl rfl strict (by omega)
    have east' : a.2 < z.2 := by omega
    have row' : z.1 = a.1 := by omega
    obtain ⟨ys,hy⟩ := hcBackPath_below_vertex ok am ac hz east'.le row'.le
    refine ⟨ys,⟨enroll,am,hy⟩,hcPriority_of_sides ok hy ?_ ?_ ?_⟩
    · exact fun _ => ⟨z,hz,east',row'.le⟩
    · intro h; omega
    · intro h; omega
  · have cm : c = (e.1,p.2) := Prod.ext same enroll.2.1
    have hend := hcNew_endpoint_candidate μ t h p hp path raw
    refine ⟨path,by simpa only [cm] using hend,?_⟩
    rw [Std.ReflOrd.compare_self]
    decide
  · obtain ⟨xs,older,shift⟩ := hcLower_oldCandidate μ t h p c hp prev enroll below
    have eq : hcHookStart h (hcDown p) c = a := shift
    have bm : a ∈ μ.cells := eq ▸ older.2.1
    have oldOk : hcBackPath μ.cells t (hcDown p) (μ.cells.card+1) a = some xs := by
      simpa only [← eq] using older.2.2
    have old := hcBackPath_compared _ _ _ _ _ _ oldOk
    have supp := hcBackPath_mem _ _ _ _ _ _ bm oldOk
    have beyond := hcOld_beyond μ t (hcDown p) p a xs old supp hp rfl rfl (hcFuel μ.cells)
    have unchanged : ∀ z, e.1 < z.1 ∨ e.2 < z.2 → u z = t z :=
      fun z hz => hcWalk_unchanged_beyond μ.cells (hcFuel μ.cells) t p z hp hz
    have join : ∀ x ∈ μ.cells, p.2 ≤ x.2 → x.2 ≤ e.2 → e.1 ≤ x.1 →
        ∀ n, hcRank x ≤ n → ∃ ys, hcBackPath μ.cells u p n x = some ys := by
      intro x hx lo hi down n room
      have endpoint : e ∈ path := by
        obtain ⟨rest,eq⟩ := tr.head
        simp [eq]
      have flo := ((hcOwnFloor_mono p path hi).trans (tr.at_ownFloor e endpoint)).trans down
      obtain ⟨ys,hy,_⟩ := hcBackPath_in_barrier (hcBarrier_of_own_path ok) n x hx lo hi flo room
      exact ⟨ys,hy⟩
    have room := hcRank_succ_le_card (μ := μ) bm
    obtain ⟨ys,hy,sep⟩ := hcFollow_lower (oldP := hcDown p) (p := p) (e := e) rfl ec er unchanged join
      (μ.cells.card+1) a xs old bm (by omega) (by intro _; omega) beyond
    refine ⟨ys,⟨enroll,bm,hy⟩,hcPriority_of_sides ok hy ?_ ?_ ?_⟩
    · intro h; omega
    · intro _ z hz row
      by_contra! east
      have := sep z hz east
      omega
    · intro h; omega

/-- One insertion can be replayed immediately and provides the entire
candidate-family invariant needed for the next pivot one row higher. -/
theorem hcInsert_replay_and_candidates {μ : YoungDiagram} {active : Set Cell}
    (R : HCActiveRegion μ.cells active) (t h : HCGrid) (p : Cell)
    (hp : p ∈ active) (covered : HCSuffixCovered μ.cells active p)
    (ord : HCOrderedExcept active (hcNormal t) p) (pred : HCPredecessorBound active (hcNormal t) p)
    (zero : h p = 0) (prev : HCOldCandidates μ t h p) :
    let out := hcInsert μ.cells (t,h) p
    hcExtract μ.cells out p = some (t,h) ∧ HCAllCandidates μ.cells out.1 out.2 p := by
  let out := hcInsert μ.cells (t,h) p
  have pm := R.subset p hp
  obtain ⟨path,tr,raw,undo⟩ := hcForwardWalk_reciprocal R p covered t hp ord pred
  have recordedVisits := hcForwardWalk_reciprocal_visits R p covered t hp ord pred path raw
  have priority := hcForward_candidate_priority μ t h p pm prev path raw (fun z hz => by
    obtain ⟨m,_,hm⟩ := recordedVisits z hz
    exact ⟨m,hm⟩)
  have all : HCAllCandidates μ.cells out.1 out.2 p := by
    intro c hc
    obtain ⟨ys,hy,_⟩ := priority c hc
    exact ⟨ys,hy⟩
  have mark := hcNew_endpoint_candidate μ t h p pm path raw
  have pick := hcPickPath_eq_of_minimum mark all (by
    intro c ys hy
    obtain ⟨xs,hx,least⟩ := priority c hy.1
    have eq := Option.some.inj (hx.2.2.symm.trans hy.2.2)
    exact eq ▸ least)
  exact ⟨hcExtract_after_insert μ.cells t h p pm zero path tr pick undo,all⟩

end TableauFleet
