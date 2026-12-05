module
prelude
public import SlidingStretchLocal

@[expose] public section
namespace Erdos41.SlidingStretchFamily
open CrossingBoxes CrossingHorizon SmoothStretchPacking StretchPartition StretchFamilies
open SlidingStretchSize SlidingStretchLocal WideDyadicHarmonic
open CubicDeletionBox (pick_mem pick_nodup)

noncomputable def entries (f : Nat → Nat) (K P : Nat) (origin : Scale → Nat) (ws : List Scale) :=
  family ws (fun w => useful f K P w.1 (origin w))

def rect (d P K : Nat) (x : Entry) := cell d P K x.1.1 x.2.1 x.2.2 x.1.2
def anchor_disjoint (d P : Nat) (ws : List Scale) :=
  ∀w∈ws,∀u∈ws,w≠u → ∀i,anchor d P w.1≤i → i<2*anchor d P w.1 →
    anchor d P u.1≤i → i<2*anchor d P u.1 → False

private theorem apart_runs (xs : List Run) (ord : xs.Pairwise Separated) {a b : Run}
    (ha : a∈xs) (hb : b∈xs) (ne : a≠b) (j : Nat)
    (al : a.1≤j) (ah : j<a.1+a.2) (bl : b.1≤j) (bh : j<b.1+b.2) : False := by
  induction xs with
  | nil => simp at ha
  | cons t xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp ha with h|h
    · subst a; rcases List.mem_cons.mp hb with eq|rest
      · exact ne eq.symm
      · have cut := head b rest; dsimp only [Separated] at cut; omega
    · rcases List.mem_cons.mp hb with eq|rest
      · subst b; have cut := head a h; dsimp only [Separated] at cut; omega
      · exact ih tail h rest

private theorem localization (b len j : Nat) (low : b+extent len≤j) (high : j<(b+extent len)+extent len) :
    b≤j ∧ j<b+len := by
  have bound := Nat.mul_div_le len 32
  change 32*extent len≤len at bound
  omega

theorem nonoverlap (f : Nat → Nat) (d P K : Nat) (origin : Scale → Nat) (ws : List Scale)
    (separate : anchor_disjoint d P ws) {x y : Entry} (hx : x∈entries f K P origin ws)
    (hy : y∈entries f K P origin ws) (ne : x≠y) (i j : Nat)
    (xa : (rect d P K x).anchors≤i) (xb : i<2*(rect d P K x).anchors)
    (xl : (rect d P K x).start≤j) (xh : j<(rect d P K x).start+(rect d P K x).middle)
    (ya : (rect d P K y).anchors≤i) (yb : i<2*(rect d P K y).anchors)
    (yl : (rect d P K y).start≤j) (yh : j<(rect d P K y).start+(rect d P K y).middle) : False := by
  obtain ⟨w,a⟩ := x; obtain ⟨u,b⟩ := y
  obtain ⟨win,am⟩ := mem_family.mp hx
  obtain ⟨uin,bm⟩ := mem_family.mp hy
  by_cases eq : w=u
  · subst u
    have neq : a≠b := fun e => ne (e ▸ rfl)
    have h1 := localization a.1 a.2 j xl xh
    have h2 := localization b.1 b.2 j yl yh
    exact apart_runs _ (separated _ _ _) (pick_mem.mp am).1 (pick_mem.mp bm).1 neq j h1.1 h1.2 h2.1 h2.2
  · exact separate w win u uin eq i xa xb ya yb

theorem packing (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d P K X : Nat} (dp : 0<d) (pp : 0<P) (cap : ∀i,f i≤(d*(i+1))^3)
    (origin : Scale → Nat) (ws : List Scale) (nd : ws.Nodup) (separate : anchor_disjoint d P ws)
    (size : ∀w∈ws,4096*d*P≤w.1 ∧ 256*P*w.2≤w.1 ∧ w.1*w.1*w.2=X) :
    measure (entries f K P origin ws) (fun x => anchor d P x.1.1*extent x.2.2*x.1.2)≤K*X+1 := by
  let ps := entries f K P origin ws
  let rects := ps.map (rect d P K)
  have ndp : ps.Nodup := by
    apply distinct_family nd
    intro w hw; apply pick_nodup
    apply List.Pairwise.imp _ (separated _ _ _)
    intro a b sep eq; subst b; dsimp [Separated] at sep; omega
  have yes (p : Entry) (hp : p∈ps) : Good f (K*X) (rect d P K p) := by
    obtain ⟨wi,ri⟩ := mem_family.mp hp
    obtain ⟨rm,len⟩ := pick_mem.mp ri
    obtain ⟨large,offsets,vol⟩ := size p.1 wi
    apply SlidingStretchSize.good f dp pp cap large offsets len vol
    intro j lo hi
    have clear := (members (test f K p.1.1) p.1.1 (origin p.1) p.2 rm).2.2 j lo hi
    have bound : ¬K*p.1.1^2<f (j+1)-f j := of_decide_eq_false clear
    omega
  have live (p : Entry) (hp : p∈ps) : 0<(rect d P K p).anchors ∧ 0<(rect d P K p).middle := by
    obtain ⟨wi,ri⟩ := mem_family.mp hp
    obtain ⟨a,b,_⟩ := size p.1 wi
    obtain ⟨ep,_,fit,_,_⟩ := stretch_bounds dp pp a b (pick_mem.mp ri).2
    have positive := Nat.mul_pos (Nat.mul_pos (by decide : 0<2) dp) ep
    exact ⟨ep,Nat.lt_of_lt_of_le positive fit⟩
  have separate_rects : rects.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp_of_mem _ ndp
    intro p q hp hq diff eq
    have l := live p hp
    have a := congrArg Stretch.anchors eq
    have b := congrArg Stretch.start eq
    have t := congrArg Stretch.middle eq
    exact nonoverlap f d P K origin ws separate hp hq diff (rect d P K p).anchors (rect d P K p).start
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have ok (s : Stretch) (h : s∈rects) : Good f (K*X) s := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact yes p hp
  have apart (s : Stretch) (hs : s∈rects) (u : Stretch) (hu : u∈rects) (diff : s≠u) (i j : Nat) :
      s.anchors≤i → i<2*s.anchors → s.start≤j → j<s.start+s.middle →
      u.anchors≤i → i<2*u.anchors → u.start≤j → j<u.start+u.middle → False := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    exact nonoverlap f d P K origin ws separate hp hq (fun e => diff (e ▸ rfl)) i j
  have bound := SmoothRectanglePacking.budget f inc valid (K*X) rects separate_rects ok apart
  change measure (ps.map (rect d P K)) _≤_ at bound
  rw [StretchSums.map] at bound
  exact bound

end Erdos41.SlidingStretchFamily
#print axioms Erdos41.SlidingStretchFamily.nonoverlap
#print axioms Erdos41.SlidingStretchFamily.packing
