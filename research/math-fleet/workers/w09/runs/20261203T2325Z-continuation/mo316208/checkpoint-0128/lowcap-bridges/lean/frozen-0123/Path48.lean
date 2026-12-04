import Cover48

namespace MO316208Lift

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def onEdge (f : Int → Int) (e : Edge) : Edge := (f e.1,f e.2)

def CappedPath (l : Int) (size extra : Nat) (caps : List Edge) : Prop :=
  ∃ a xs, (a :: xs).Perm (intRange l size) ∧
    (walkEdges a xs).Perm (caps ++ bulk (3+extra))

private theorem seam_meets_fresh : ∀ p∈seams, p.1.1∈fresh ∨ p.1.2∈fresh := by decide

theorem moved_edge_no_word (e : Edge) : word (onEdge move e)=[] := by
  have hk : seams.lookup (onEdge move e)=none := by
    apply List.lookup_eq_none_iff.mpr
    intro p hp
    apply bne_iff_ne.mpr
    intro h
    have hf := seam_meets_fresh p hp
    rw [←h] at hf
    rcases hf with ha|hb
    · exact move_not_fresh e.1 ha
    · exact move_not_fresh e.2 hb
  simp [word,hk]

private theorem cap_stretch (caps : List Edge) (h : ∀ e∈caps, word e=[]) :
    caps.flatMap stretch=caps.map (onEdge move) := by
  induction caps with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons,List.map_cons]
    rw [ih (by intro p hp; exact h p (by simp [hp]))]
    simp [stretchEdge,h e (by simp),walkEdges,onEdge]

/-- One actual Hamiltonian witness lifts, using an arbitrary seam-free list of cap edges. -/
theorem cappedPath_step (l : Int) (size extra : Nat) (caps : List Edge)
    (hl : l≤0) (hu : 16≤l+(size:Int)) (hc : ∀ e∈caps, word e=[])
    (old : CappedPath l size extra caps) :
    CappedPath l (size+48) (extra+6) (caps.map (onEdge move)) := by
  obtain ⟨a,xs,dom,edgeCert⟩ := old
  have names : ((caps ++ bulk (3+extra)).flatMap word).Perm fresh := by
    rw [List.flatMap_append,List.flatMap_eq_nil_iff.mpr hc,List.nil_append]
    exact all_fresh_used extra
  have enlarged := ((dom.map move).append names).trans (range_subdivision l size hl hu)
  have edges : ((caps ++ bulk (3+extra)).flatMap stretch).Perm
      (caps.map (onEdge move) ++ bulk (3+(extra+6))) := by
    rw [List.flatMap_append,cap_stretch caps hc,show 3+(extra+6)=9+extra by omega]
    exact List.Perm.append_left _ (stretch_bulk extra)
  exact ⟨move a,subdivideTail move word a xs,
    subdivide_certificate move word a xs _ _ _ edgeCert enlarged edges⟩

/-- Closed form for a vertex after i lifts, in coordinates relative to the lower phase. -/
def moveN (i : Nat) (z : Int) : Int := if z<threshold z then z else z+48*(i:Int)

theorem moveN_zero (z : Int) : moveN 0 z=z := by simp [moveN]

theorem move_moveN (i : Nat) (z : Int) : move (moveN i z)=moveN (i+1) z := by
  by_cases h : z<threshold z
  · simp [moveN,move,h]
  · have hw : threshold (z+48*(i:Int))=threshold z := threshold_congr (by omega)
    simp only [moveN,if_neg h,move,hw,if_neg (by omega : ¬z+48*(i:Int)<threshold z)]
    omega

theorem moveN_fixed (z : Int) (h : move z=z) (i : Nat) : moveN i z=z := by
  unfold move at h
  split at h
  · rename_i lo; simp [moveN,lo]
  · omega

theorem moveN_shifted (z : Int) (h : move z=z+48) (i : Nat) : moveN i z=z+48*(i:Int) := by
  unfold move at h
  split at h
  · omega
  · rename_i hi; simp [moveN,hi]

def capsAt (caps : List Edge) (i : Nat) : List Edge := caps.map (onEdge (moveN i))

theorem capsAt_zero (caps : List Edge) : capsAt caps 0=caps := by
  have h : onEdge (moveN 0)=id := by funext e; simp [onEdge,moveN_zero]
  simp [capsAt,h]

theorem capsAt_succ (caps : List Edge) (i : Nat) :
    (capsAt caps i).map (onEdge move)=capsAt caps (i+1) := by
  simp [capsAt,List.map_map,Function.comp_def,onEdge,move_moveN]

/-- An arbitrary certified base and cap list give a Hamiltonian word at every 48-label extension. -/
theorem cappedPath_all (l : Int) (size extra : Nat) (caps : List Edge)
    (hl : l≤0) (hu : 16≤l+(size:Int)) (hc : ∀ e∈caps, word e=[])
    (old : CappedPath l size extra caps) (i : Nat) :
    CappedPath l (size+48*i) (extra+6*i) (capsAt caps i) := by
  induction i with
  | zero => simpa only [capsAt_zero,Nat.mul_zero,Nat.add_zero] using old
  | succ i ih =>
    have hc' : ∀ e∈capsAt caps i, word e=[] := by
      cases i with
      | zero => simpa only [capsAt_zero] using hc
      | succ i =>
        rw [←capsAt_succ]
        intro e he
        obtain ⟨p,_,rfl⟩ := List.mem_map.mp he
        exact moved_edge_no_word p
    have step := cappedPath_step l (size+48*i) (extra+6*i) (capsAt caps i) hl (by omega) hc' ih
    rw [capsAt_succ] at step
    simpa only [Nat.mul_succ,Nat.add_assoc] using step

#print axioms moved_edge_no_word
#print axioms cappedPath_step
#print axioms cappedPath_all
#print axioms moveN_fixed
#print axioms moveN_shifted

end MO316208Lift
