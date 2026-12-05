module
prelude
public import SlidingWindowBudget

@[expose] public section
namespace Erdos41.SlidingLocationPacking
open CrossingBoxes CrossingHorizon SmoothStretchPacking StretchPartition StretchFamilies
open SlidingStretchSize SlidingStretchLocal WideDyadicHarmonic
open CubicDeletionBox (pick_mem pick_nodup)

abbrev Site := Scale × Nat
abbrev Item := Site × Run

def rect (d P K : Nat) (x : Item) := SlidingStretchFamily.rect d P K (x.1.1,x.2)

noncomputable def entries (f : Nat → Nat) (K P : Nat) (ss : List Site) :=
  family ss (fun s => useful f K P s.1.1 s.2)

def separatedSites (d P : Nat) (ss : List Site) :=
  ∀s∈ss,∀u∈ss,s≠u → ∀i j,anchor d P s.1.1≤i → i<2*anchor d P s.1.1 →
    s.2≤j → j<s.2+s.1.1 → anchor d P u.1.1≤i → i<2*anchor d P u.1.1 →
    u.2≤j → j<u.2+u.1.1 → False

private theorem fits (f : Nat → Nat) (K P : Nat) (s : Site) (r : Run)
    (ok : r∈useful f K P s.1.1 s.2) (j : Nat)
    (lo : r.1+extent r.2≤j) (hi : j<r.1+extent r.2+extent r.2) :
    s.2≤j ∧ j<s.2+s.1.1 := by
  have smooth := members (test f K s.1.1) s.1.1 s.2 r (pick_mem.mp ok).1
  have left := smooth.1
  have right := smooth.2.1
  have div := Nat.mul_div_le r.2 32
  change 32*extent r.2≤r.2 at div
  omega

theorem apart (f : Nat → Nat) (d P K : Nat) (ss : List Site) (sep : separatedSites d P ss)
    {x y : Item} (hx : x∈entries f K P ss) (hy : y∈entries f K P ss) (ne : x≠y) (i j : Nat)
    (xa : (rect d P K x).anchors≤i) (xb : i<2*(rect d P K x).anchors)
    (xl : (rect d P K x).start≤j) (xh : j<(rect d P K x).start+(rect d P K x).middle)
    (ya : (rect d P K y).anchors≤i) (yb : i<2*(rect d P K y).anchors)
    (yl : (rect d P K y).start≤j) (yh : j<(rect d P K y).start+(rect d P K y).middle) : False := by
  obtain ⟨s,r⟩ := x; obtain ⟨u,t⟩ := y
  obtain ⟨hs,hr⟩ := mem_family.mp hx
  obtain ⟨hu,ht⟩ := mem_family.mp hy
  by_cases same : s=u
  · subst u
    have single : SlidingStretchFamily.anchor_disjoint d P [s.1] := by
      intro a ha b hb diff
      exact False.elim (diff ((List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm))
    have oldr : (s.1,r)∈SlidingStretchFamily.entries f K P (fun _ => s.2) [s.1] :=
      mem_family.mpr ⟨List.mem_singleton_self _,hr⟩
    have oldt : (s.1,t)∈SlidingStretchFamily.entries f K P (fun _ => s.2) [s.1] :=
      mem_family.mpr ⟨List.mem_singleton_self _,ht⟩
    exact SlidingStretchFamily.nonoverlap f d P K _ _ single oldr oldt
      (fun eq => ne (Prod.ext rfl (congrArg (fun z : Entry => z.2) eq))) i j xa xb xl xh ya yb yl yh
  · have a := fits f K P s r hr j xl xh
    have b := fits f K P u t ht j yl yh
    exact sep s hs u hu same i j xa xb a.1 a.2 ya yb b.1 b.2

theorem packing (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d P K X : Nat} (dp : 0<d) (pp : 0<P) (cap : ∀i,f i≤(d*(i+1))^3)
    (ss : List Site) (nd : ss.Nodup) (sep : separatedSites d P ss)
    (size : ∀s∈ss,4096*d*P≤s.1.1 ∧ 256*P*s.1.2≤s.1.1 ∧ s.1.1*s.1.1*s.1.2=X) :
    measure (entries f K P ss) (fun x => anchor d P x.1.1.1*extent x.2.2*x.1.1.2)≤K*X+1 := by
  let ps := entries f K P ss
  let rects := ps.map (rect d P K)
  have ndp : ps.Nodup := by
    apply distinct_family nd
    intro s hs; apply pick_nodup
    apply List.Pairwise.imp _ (separated _ _ _)
    intro a b ord eq; subst b; dsimp only [Separated] at ord; omega
  have good (p : Item) (hp : p∈ps) : Good f (K*X) (rect d P K p) := by
    obtain ⟨ws,ri⟩ := mem_family.mp hp
    obtain ⟨rm,len⟩ := pick_mem.mp ri
    obtain ⟨large,offsets,vol⟩ := size p.1 ws
    apply SlidingStretchSize.good f dp pp cap large offsets len vol
    intro j lo hi
    have clear := (members (test f K p.1.1.1) p.1.1.1 p.1.2 p.2 rm).2.2 j lo hi
    have bound : ¬K*p.1.1.1^2<f (j+1)-f j := of_decide_eq_false clear
    omega
  have live (p : Item) (hp : p∈ps) : 0<(rect d P K p).anchors ∧ 0<(rect d P K p).middle := by
    obtain ⟨wi,ri⟩ := mem_family.mp hp
    obtain ⟨a,b,_⟩ := size p.1 wi
    obtain ⟨ep,_,fit,_,_⟩ := stretch_bounds dp pp a b (pick_mem.mp ri).2
    exact ⟨ep,Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) dp) ep) fit⟩
  have unique : rects.Nodup := by
    apply List.pairwise_map.mpr; apply List.Pairwise.imp_of_mem _ ndp
    intro p q hp hq diff eq
    have pos := live p hp
    have an := congrArg Stretch.anchors eq
    have st := congrArg Stretch.start eq
    have le := congrArg Stretch.middle eq
    exact apart f d P K ss sep hp hq diff (rect d P K p).anchors (rect d P K p).start
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have inside (s : Stretch) (hs : s∈rects) : Good f (K*X) s := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs; exact good p hp
  have dis (s : Stretch) (hs : s∈rects) (u : Stretch) (hu : u∈rects) (diff : s≠u) (i j : Nat) :
      s.anchors≤i → i<2*s.anchors → s.start≤j → j<s.start+s.middle →
      u.anchors≤i → i<2*u.anchors → u.start≤j → j<u.start+u.middle → False := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hs; obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hu
    exact apart f d P K ss sep hp hq (fun e => diff (e ▸ rfl)) i j
  have use_ := SmoothRectanglePacking.budget f inc valid (K*X) rects unique inside dis
  change measure (ps.map (rect d P K)) _≤_ at use_
  rw [StretchSums.map] at use_
  exact use_

/-- Simultaneously charge any collection of scale/location pairs. At a
common scale, disjoint middle windows can be charged independently. -/
theorem budget (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    {d P K X : Nat} (dp : 0<d) (pp : 0<P) (xp : 0<X) (cap : ∀i,f i≤(d*(i+1))^3)
    (ss : List Site) (nd : ss.Nodup) (sep : separatedSites d P ss)
    (size : ∀s∈ss,4096*d*P≤s.1.1 ∧ 256*P*s.1.2≤s.1.1 ∧ s.1.1*s.1.1*s.1.2=X)
    (bad : ∀s∈ss,SlidingStretchLocal.count f K s.1.1 s.2<P) :
    ss.length≤524288*d*P*(K+1) := by
  let W := fun x : Item => anchor d P x.1.1.1*extent x.2.2*x.1.1.2
  let T := fun s : Site => measure (useful f K P s.1.1 s.2) (fun z => W (s,z))
  have each := StretchSums.mono ss (fun _ => X) (fun s => 524288*d*P*T s) (fun s hs =>
    pay f dp pp (size s hs).1 (size s hs).2.1 (size s hs).2.2 (bad s hs))
  have count (ls : List Site) : measure ls (fun _ => X)=X*ls.length := by
    induction ls with
    | nil => simp [WideDyadicHarmonic.measure]
    | cons s ls ih => change X+measure ls (fun _ => X)=X*(ls.length+1); rw [ih,Nat.mul_succ,Nat.add_comm]
  rw [count,measure_mul] at each
  have packed := packing (K:=K) f inc valid dp pp cap ss nd sep size
  change measure (family ss (fun s => useful f K P s.1.1 s.2)) W≤K*X+1 at packed
  rw [StretchSums.fibers] at packed
  have capX : K*X+1≤(K+1)*X := by rw [Nat.succ_mul K X]; omega
  have all_ := Nat.le_trans each (Nat.mul_le_mul_left (524288*d*P) (Nat.le_trans packed capX))
  have eq : 524288*d*P*((K+1)*X)=X*(524288*d*P*(K+1)) := by ac_rfl
  rw [eq] at all_
  exact Nat.le_of_mul_le_mul_left all_ xp

end Erdos41.SlidingLocationPacking
#print axioms Erdos41.SlidingLocationPacking.apart
#print axioms Erdos41.SlidingLocationPacking.budget
