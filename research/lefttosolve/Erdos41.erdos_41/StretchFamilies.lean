module
prelude
public import SmoothStretchSizes
public import StretchPartition

@[expose] public section
namespace Erdos41.StretchFamilies
open CrossingBoxes CrossingHorizon SmoothStretchPacking SmoothStretchSizes StretchPartition WideDyadicHarmonic
open CubicDeletionBox (pick pick_mem pick_nodup)

abbrev Scale := Nat × Nat
abbrev Entry := Scale × Run

def bad (f : Nat → Nat) (K j : Nat) : Bool := decide (K*(j+1)^2<f (j+1)-f j)
def parts (f : Nat → Nat) (K : Nat) (w : Scale) := runs (bad f K) w.1 w.1
def big (d : Nat) (p : Entry) := 32*p.1.2+256*d+32≤p.2.2
def make (d K : Nat) (p : Entry) := block d K p.1.1 p.2.1 p.2.2 p.1.2
noncomputable def selected (f : Nat → Nat) (d K : Nat) (ws : List Scale) :=
  pick (big d) (family ws (parts f K))

private theorem gap_of_pairwise (xs : List Run) (ord : xs.Pairwise Separated) {a b : Run}
    (ha : a∈xs) (hb : b∈xs) (ne : a≠b) (j : Nat)
    (alo : a.1≤j) (ahi : j<a.1+a.2) (blo : b.1≤j) (bhi : j<b.1+b.2) : False := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp ha with h|h
    · subst a
      rcases List.mem_cons.mp hb with same|rest
      · exact ne same.symm
      · have dist := head b rest; dsimp only [Separated] at dist; omega
    · rcases List.mem_cons.mp hb with same|rest
      · subst b; have dist := head a h; dsimp only [Separated] at dist; omega
      · exact ih tail h rest

private theorem parts_nodup (f : Nat → Nat) (K : Nat) (w : Scale) : (parts f K w).Nodup := by
  apply List.Pairwise.imp _ (separated (bad f K) w.1 w.1)
  intro a b sep eq
  subst b; dsimp [Separated] at sep; omega

def disjoint (ws : List Scale) := ∀a∈ws,∀b∈ws,a≠b → ∀j,a.1≤j → j<2*a.1 → b.1≤j → j<2*b.1 → False

theorem nonoverlap (f : Nat → Nat) (K : Nat) (ws : List Scale) (separate : disjoint ws)
    {x y : Entry} (hx : x∈family ws (parts f K)) (hy : y∈family ws (parts f K))
    (ne : x≠y) (j : Nat) (xl : x.2.1≤j) (xh : j<x.2.1+x.2.2) (yl : y.2.1≤j) (yh : j<y.2.1+y.2.2) : False := by
  obtain ⟨w,a⟩ := x
  obtain ⟨u,b⟩ := y
  obtain ⟨wIn,aIn⟩ := mem_family.mp hx
  obtain ⟨uIn,bIn⟩ := mem_family.mp hy
  change a.1≤j at xl; change j<a.1+a.2 at xh
  change b.1≤j at yl; change j<b.1+b.2 at yh
  by_cases same : w=u
  · subst u
    have diff : a≠b := fun eq => ne (eq ▸ rfl)
    exact gap_of_pairwise _ (separated _ _ _) aIn bIn diff j xl xh yl yh
  · obtain ⟨al,ah,_⟩ := members (bad f K) w.1 w.1 a aIn
    obtain ⟨bl,bh,_⟩ := members (bad f K) u.1 u.1 b bIn
    exact separate w wIn u uIn same j (by omega) (by omega) (by omega) (by omega)

theorem local_good (f : Nat → Nat) {d K X : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3)
    {ws : List Scale} (volume : ∀w∈ws,w.1*w.1*w.2=X) {p : Entry} (hp : p∈selected f d K ws) :
    Good f (4*K*X) (make d K p) := by
  obtain ⟨mem,long⟩ := pick_mem.mp hp
  obtain ⟨ww,rr⟩ := mem_family.mp mem
  obtain ⟨lo,hi,smooth⟩ := members (bad f K) p.1.1 p.1.1 p.2 rr
  apply SmoothStretchSizes.good f dp cap lo (by omega) long (volume _ ww)
  intro j above below
  have no := smooth j above below
  have bound : ¬K*(j+1)^2<f (j+1)-f j := of_decide_eq_false no
  omega

/-- Actual, threshold-defined runs across a family of disjoint dyadic
windows satisfy a common signed ticket budget. -/
theorem issued (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d K X : Nat} (dp : 0<d) (cap : ∀i,f i≤(d*(i+1))^3) (ws : List Scale) (nd : ws.Nodup)
    (separate : disjoint ws) (volume : ∀w∈ws,w.1*w.1*w.2=X) :
    measure (selected f d K ws) (fun p => anchors d p.2.2*middle p.2.2*p.1.2)≤4*K*X+1 := by
  let ps := selected f d K ws
  let ss := ps.map (make d K)
  have pd : ps.Nodup := pick_nodup _ (distinct_family nd (fun w _ => parts_nodup f K w))
  have mpos (p : Entry) (hp : p∈ps) : 0<p.2.2 := by
    have long := (pick_mem.mp hp).2
    change 32*p.1.2+256*d+32≤p.2.2 at long
    omega
  have sd : ss.Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ pd
    intro p q hp hq ne eq
    have base := congrArg Stretch.start eq
    change p.2.1=q.2.1 at base
    have lp := mpos p hp
    have lq := mpos q hq
    exact nonoverlap f K ws separate (pick_mem.mp hp).1 (pick_mem.mp hq).1 ne p.2.1
      (Nat.le_refl _) (by omega) (by omega) (by omega)
  have yes (s : Stretch) (hs : s∈ss) : Good f (4*K*X) s := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    exact local_good f dp cap volume hp
  have apart (s : Stretch) (hs : s∈ss) (u : Stretch) (hu : u∈ss) (ne : s≠u) (j : Nat)
      (sl : s.start≤j) (sh : j<s.start+s.middle) (ul : u.start≤j) (uh : j<u.start+u.middle) : False := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    have pe : middle p.2.2≤p.2.2 := Nat.div_le_self _ _
    have qe : middle q.2.2≤q.2.2 := Nat.div_le_self _ _
    change j<p.2.1+middle p.2.2 at sh
    change j<q.2.1+middle q.2.2 at uh
    have neq : p≠q := fun eq => ne (eq ▸ rfl)
    exact nonoverlap f K ws separate (pick_mem.mp hp).1 (pick_mem.mp hq).1 neq j sl (by omega) ul (by omega)
  have result := budget f inc valid (4*K*X) ss sd yes apart
  have convert (xs : List Entry) : measure (xs.map (make d K)) (fun s => s.anchors*s.middle*s.offsets)=
      measure xs (fun p => anchors d p.2.2*middle p.2.2*p.1.2) := by
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      change _+measure (xs.map (make d K)) _=_+measure xs _
      rw [ih]; rfl
  rwa [convert] at result

end Erdos41.StretchFamilies
#print axioms Erdos41.StretchFamilies.nonoverlap
#print axioms Erdos41.StretchFamilies.issued
