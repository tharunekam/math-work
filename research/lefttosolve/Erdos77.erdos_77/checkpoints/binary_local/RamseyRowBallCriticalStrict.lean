import RamseyRowBallBalanced
import Support

namespace Erdos77RowBalls

open Erdos77Bounds Erdos77Research

variable {V : Type*} [Fintype V]

/-- All D available discrepancies of every close point in a sharp color
class have been spent inside its own part. Every exterior coordinate is
therefore identical to the coordinate of the center. -/
theorem outside_agreement_of_tight_color (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (D : ℕ) {m : ℕ} (pos : 0<m) (red : G.CliqueFree (m+2))
    (tight : (nearNeighbors G v D).card=m*(D+1)) :
    ∀x∈nearNeighbors G v D,∀y,y≠v → y∉nearNeighbors G v D →
      (G.Adj x y ↔ G.Adj v y) := by
  classical
  let C := nearNeighbors G v D
  obtain ⟨T,_,_,unique,parts⟩ := balanced_parts_of_tight_color G v D pos red tight
  intro x hx y yv away
  obtain ⟨a,⟨ha,ax⟩,_⟩ := unique x hx
  let B := C.filter (fun z => ¬G.Adj a z)
  have xb : x∈B := Finset.mem_filter.mpr ⟨hx,ax⟩
  obtain ⟨num,rows⟩ := parts a ha
  have matched : B.erase x ⊆ mismatches G v x := by
    intro z hz
    obtain ⟨zx,bz⟩ := Finset.mem_erase.mp hz
    obtain ⟨zc,absent⟩ := Finset.mem_filter.mp bz
    have vz : G.Adj v z := (Finset.mem_filter.mp zc).2.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,vz.ne.symm,zx,
      fun eqn => absent ((rows x hx ax z zc).mp (eqn.mpr vz))⟩
  have sz : (B.erase x).card=D := by
    rw [Finset.card_erase_of_mem xb,show B.card=D+1 from num,Nat.add_sub_cancel]
  have cost : (mismatches G v x).card≤D :=
    (mismatch_count G v x).le.trans (Finset.mem_filter.mp hx).2.2
  have eqn : B.erase x=mismatches G v x :=
    Finset.eq_of_subset_of_card_le matched (cost.trans_eq sz.symm)
  by_contra miss
  have yx : y≠x := fun h => away (h ▸ hx)
  have paid : y∈mismatches G v x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,yv,yx,miss⟩
  rw [←eqn] at paid
  exact away (Finset.mem_filter.mp (Finset.mem_erase.mp paid).2).1

/-- A positive-radius sharp red class is incompatible with a maximum
opposite-color clique through the center: replace the center by two points
of one part to extend that opposite-color clique. -/
theorem tight_color_excludes_opposite_cover (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (D : ℕ) {m : ℕ} (pos : 0<m) (radius : 0<D)
    (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2))
    (tight : (nearNeighbors G v D).card=m*(D+1)) :
    ¬∃Q : Finset V,v∈Q ∧ Gᶜ.IsNClique (m+1) Q := by
  classical
  let C := nearNeighbors G v D
  obtain ⟨T,_,hit,_,parts⟩ := balanced_parts_of_tight_color G v D pos red tight
  have card := hit.card_eq
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0<T.card by omega)
  obtain ⟨num,rows⟩ := parts a ha
  let B := C.filter (fun z => ¬G.Adj a z)
  have nb : 1<B.card := by change 1<(C.filter (fun z => ¬G.Adj a z)).card;rw [num];omega
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp nb
  obtain ⟨xc,ax⟩ := Finset.mem_filter.mp hx
  obtain ⟨yc,ay⟩ := Finset.mem_filter.mp hy
  have pair : Gᶜ.Adj x y := ⟨xy,fun edge => ay ((rows x xc ax y yc).mp edge)⟩
  rintro ⟨Q,hv,q⟩
  have extRows := outside_agreement_of_tight_color G v D pos red tight
  have cross (w : V) (wc : w∈C) (z : V) (hz : z∈Q.erase v) : Gᶜ.Adj w z := by
    obtain ⟨zv,zq⟩ := Finset.mem_erase.mp hz
    have vz := q.isClique hv zq zv.symm
    have outside : z∉C := fun zc => vz.2 (Finset.mem_filter.mp zc).2.1
    exact ⟨fun e => outside (e ▸ wc),fun h => vz.2 ((extRows w wc z zv outside).mp h)⟩
  have tail := q.erase_of_mem hv
  have plusX := tail.insert (a:=x) (cross x xc)
  have plusY := plusX.insert (a:=y) (by
    intro w hw
    rcases Finset.mem_insert.mp hw with e|hz
    · subst w
      exact pair.symm
    · exact cross y yc w hz)
  apply blue _
  simpa only [Nat.add_sub_cancel] using plusY

/-- The linear cap is never attained at a positive radius in any actual
Ramsey-critical graph when m≥3, including radii ≤m at which noncritical
avoiders attain it exactly. -/
theorem strict_ball_in_every_critical_graph (G : SimpleGraph V) (v : V) (D : ℕ)
    {m : ℕ} (large : 2<m) (radius : 0<D)
    (critical : SimpleGraph.diagonalRamsey (m+2)≤Fintype.card V+1)
    (red : G.CliqueFree (m+2)) (blue : Gᶜ.CliqueFree (m+2)) :
    (puncturedBall G v D).card<m*(D+1) := by
  classical
  have cap := actual_punctured_ball_bound G v D (a:=m) (b:=m) (by simpa only [max_self] using large.le) red blue
  rw [max_self] at cap
  apply lt_of_le_of_ne cap
  intro tight
  have ext : ∀H : SimpleGraph (Option V),¬(H.CliqueFree (m+2) ∧ Hᶜ.CliqueFree (m+2)) := by
    intro H
    exact diagonalRamsey_property_of_card (m+2) (by simpa only [Fintype.card_option] using critical) H
  obtain ⟨rc,bc⟩ := both_colors_cover_of_no_extension (n:=m+1) red blue ext v
  have both := (punctured_ball_partition G v D).trans tight
  rcases pure_of_punctured_equality G v D large red blue tight with R|B
  · have bcTight : (nearNeighbors Gᶜ v D).card=m*(D+1) := by omega
    apply tight_color_excludes_opposite_cover Gᶜ v D (by omega) radius blue
      (by simpa only [compl_compl] using red) bcTight
    simpa only [compl_compl] using rc
  · have rcTight : (nearNeighbors G v D).card=m*(D+1) := by omega
    exact tight_color_excludes_opposite_cover G v D (by omega) radius red blue rcTight bc

end Erdos77RowBalls

#print axioms Erdos77RowBalls.outside_agreement_of_tight_color
#print axioms Erdos77RowBalls.tight_color_excludes_opposite_cover
#print axioms Erdos77RowBalls.strict_ball_in_every_critical_graph
