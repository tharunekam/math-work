import GramRootCoupling
import PhysicalGramEliminants
import RealRootCoverSoundness

namespace Erdos132.GramRootCoupling
open Erdos132.ReflectedSparse
open Erdos132.PositiveGramPacket (hue variables)
open Erdos132.RealRootCover (atIndex)
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ReflectedPattern (digit)

private theorem val_horner (X : Nat → ℝ) (v : Poly) (f : List Int) :
    eval X (horner v f) = RealRootCover.val (eval X v) f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    simp only [horner,eval_add,eval_constant,eval_mul,ih,RealRootCover.val]

private theorem matching {f : List Int} (goals : List (Nat × Poly))
    (fs : List (List Int)) (first j : Nat) (ok : links first goals fs = true)
    (hit : atIndex fs j = some f) :
    ∃ q ∈ goals, isZero (sub q.2 (horner (hue (first+j)) f))=true := by
  induction goals generalizing fs first j with
  | nil =>
    cases fs with
    | nil => cases j <;> simp [atIndex] at hit
    | cons f fs => simp [links] at ok
  | cons q qs ih =>
    cases fs with
    | nil => cases j <;> simp [atIndex] at hit
    | cons p fs =>
      obtain ⟨row,tail⟩ := Bool.and_eq_true_iff.mp ok
      cases j with
      | zero =>
        have e : p=f := Option.some.inj hit
        exact ⟨q,.head _,by simpa [e] using row⟩
      | succ j =>
        obtain ⟨u,hu,eq⟩ := ih fs (first+1) j tail hit
        have arithmetic : first+j.succ = (first+1)+j := by omega
        exact ⟨u,.tail _ hu,by rw [arithmetic]; exact eq⟩

/-- Every unnormalized Euclidean realization of the word places each true
squared-length ratio in a specific allowed certified root box. -/
theorem actual_ratio_witness (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet)
    (gg : PositiveGramPacket.valid g=true) (rg : RealRootCover.valid r=true) (agree : linked g r=true)
    (hn : 0<g.n) (hk : 0<g.k) (hb : g.k≤6) (sites : Nat → Plane) (radius : Nat → ℝ)
    (pos : ∀ c, c<g.k → 0<radius c)
    (different : ∀ c d, c<g.k → d<g.k → c≠d → radius c≠radius d)
    (edges : ∀ i j, i<g.n → j<g.n → i≠j →
      sqDist (sites i) (sites j) = radius (digit g.n g.word i j % g.k))
    (j : Nat) (validHue : j+1<g.k) (f : List Int) (hit : atIndex r.inputs j=some f) :
    ∃ c ∈ r.cells, c.isBay=true ∧ (c.lo : ℝ) ≤ r.den*((radius 0)⁻¹*radius (j+1)) ∧
      r.den*((radius 0)⁻¹*radius (j+1)) < (c.hi : ℝ) ∧ atIndex c.exclusions j=some 0 ∧
      RealRootCover.val ((radius 0)⁻¹*radius (j+1)) r.carrier=0 := by
  let n := fun c => (radius 0)⁻¹ * radius c
  have first : radius 0 ≠ 0 := ne_of_gt (pos 0 hk)
  have unit : n 0=1 := inv_mul_cancel₀ first
  obtain ⟨⟨idx,p⟩,hp,identity⟩ := matching g.goals r.inputs 1 j agree hit
  have hzero := PositiveGramPacket.actual_palette_goal g gg hn hk hb sites radius pos different
    edges idx p hp
  have hs := equal_of_checked (variables n) identity
  change eval (variables n) p = eval (variables n) (horner (hue (1+j)) f) at hs
  rw [val_horner,PositiveGramPacket.eval_hue_of_lt_six n unit (1+j) (by omega)] at hs
  have rzero : RealRootCover.val (n (j+1)) f = 0 := by
    rw [Nat.add_comm j 1]
    exact hs.symm.trans hzero
  have nz : n (j+1)≠1 := by
    intro e
    have h : (radius 0)⁻¹ * (radius (j+1)-radius 0)=0 := by
      rw [mul_sub]
      exact sub_eq_zero.mpr (e.trans unit.symm)
    exact (different _ _ validHue hk (by omega))
      (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (inv_ne_zero first)))
  have pn := mul_pos (inv_pos.mpr (pos 0 hk)) (pos _ validHue)
  obtain ⟨c,hc,bay,lo,hi,flag⟩ := RealRootCover.root_in_allowed_bay r rg j f hit (n (j+1)) pn nz rzero
  exact ⟨c,hc,bay,lo,hi,flag,RealRootCover.carrier_of_input r rg j f hit _ pn nz rzero⟩

theorem actual_ratio_in_bay (g : PositiveGramPacket.Packet) (r : RealRootCover.Packet)
    (gg : PositiveGramPacket.valid g=true) (rg : RealRootCover.valid r=true) (agree : linked g r=true)
    (hn : 0<g.n) (hk : 0<g.k) (hb : g.k≤6) (sites : Nat → Plane) (radius : Nat → ℝ)
    (pos : ∀ c, c<g.k → 0<radius c)
    (different : ∀ c d, c<g.k → d<g.k → c≠d → radius c≠radius d)
    (edges : ∀ i j, i<g.n → j<g.n → i≠j →
      sqDist (sites i) (sites j) = radius (digit g.n g.word i j % g.k))
    (j : Nat) (validHue : j+1<g.k) (f : List Int) (hit : atIndex r.inputs j=some f) :
    ∃ c ∈ r.cells, c.isBay=true ∧ (c.lo : ℝ) ≤ r.den*((radius 0)⁻¹*radius (j+1)) ∧
      r.den*((radius 0)⁻¹*radius (j+1)) < (c.hi : ℝ) ∧ atIndex c.exclusions j=some 0 := by
  obtain ⟨c,hc,bay,lo,hi,flag,_⟩ := actual_ratio_witness g r gg rg agree hn hk hb sites radius
    pos different edges j validHue f hit
  exact ⟨c,hc,bay,lo,hi,flag⟩

/-- Distinct normalized length labels cannot occupy the same registered root
interval because the common carrier has at most one real root there. -/
theorem no_shared_bay (r : RealRootCover.Packet) (ok : RealRootCover.valid r=true)
    (c : RealRootCover.Cell) (mem : c ∈ r.cells) (hc : c.isBay=true) (u v : ℝ) (ne : u≠v)
    (hu : (c.lo:ℝ)≤r.den*u ∧ r.den*u<(c.hi:ℝ)) (hv : (c.lo:ℝ)≤r.den*v ∧ r.den*v<(c.hi:ℝ))
    (zu : RealRootCover.val u r.carrier=0) (zv : RealRootCover.val v r.carrier=0) : False :=
  ne (RealRootCover.roots_in_same_bay r ok c mem hc u v ⟨hu.1,hu.2.le⟩ ⟨hv.1,hv.2.le⟩ zu zv)

end Erdos132.GramRootCoupling
#print axioms Erdos132.GramRootCoupling.actual_ratio_in_bay
#print axioms Erdos132.GramRootCoupling.actual_ratio_witness
#print axioms Erdos132.GramRootCoupling.no_shared_bay
