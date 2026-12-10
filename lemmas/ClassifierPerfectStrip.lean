import ClassifierStripNode
import ClassifierStripGeometry

/-!
# Seven rungs from an all-perfect incidence geometry

Only one color must have no five-clique. A state records a center and
the opposite five-vertex rail window. The binary point/line counts
supply independence and the shift. Iterating the shift six times is
enough. No periodicity or prechosen labels are assumed.

Session sess-20261210-0059-a615.
-/

namespace Cage70.PerfectStrip
open Erdos64Cage35 Finset Cage70.Geometry Cage70.Geometry.RootDistance
open Cage70.Geometry.GlobalRoot Cage70.MaxRoot
open private near_of_walk from ClassifierRootDistance

structure Projection {α : Type*} (adj farRel : α → α → Prop)
    (F : Fin 7 → Fin 5 → α) : Prop where
  edge : ∀ i p j q, Strip.Step (i,p) (j,q) → adj (F i p) (F j q)
  distinct : ∀ i p j q k r, Strip.Step (i,p) (j,q) → Strip.Step (j,q) (k,r) →
    ((i,p) : Strip.Site) ≠ (k,r) → F i p ≠ F k r
  far : ∀ i j : Fin 7, (i.val + 2 = j.val ∨ j.val + 2 = i.val) → farRel (F i 0) (F j 4)

theorem Projection.immersed {α : Type*} {A D : α → α → Prop}
    {F : Fin 7 → Fin 5 → α} (pr : Projection A D F) :
    Strip.Immersed A (fun p => F p.1 p.2) :=
  ⟨fun i j => pr.edge i.1 i.2 j.1 j.2,
   fun i j k => pr.distinct i.1 i.2 j.1 j.2 k.1 k.2⟩

def Perfect (R : Inc) : Prop := ∀ s x z, pointCount (side R s) x z ≤ 1

def NoFive (R : Inc) : Prop :=
  ¬ ∃ S : Finset V, S.card = 5 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → distant R i j

variable {R : Inc} {x y z a b : Node}

theorem perfect_of_maximal (h : ValidInc 35 R)
    (hm : IsMaximal tailEdges R) (four : tailEdges R ≤ 4) : Perfect R := by
  intro s i j
  cases s
  · exact maximal_four h hm four i j
  · exact Balance.cap_four h.transpose (distant_card h.transpose i)
      (fun k he => (dual_bound h hm i k he).trans four) j

private theorem opp {s t : Bool} (ne : s ≠ t) : t = !s := by
  cases s <;> cases t <;> simp_all

private theorem same (xa : Adj R x a) (ya : Adj R y a) : x.1 = y.1 :=
  (opp xa.1.symm).trans (opp ya.1.symm).symm

private theorem not_far (xa : Adj R x a) (ya : Adj R y a)
    (yb : Adj R y b) (zb : Adj R z b) : ¬ Far R x z := by
  have ex := same xa ya
  have ez := same zb yb
  intro d
  refine near_of_walk (R := side R x.1) (x := x.2) (a := a.2)
    (y := y.2) (b := b.2) (u := z.2) xa.2 ?_ ?_ ?_ d.2
  · rw [ex]
    exact ya.2
  · rw [ex]
    exact yb.2
  · rw [ex, ← ez]
    exact zb.2

private theorem lift_edge (h : ValidInc 35 R) (d : Far R x z) (za : Adj R z a) :
    ∃ l, Adj R x l ∧ Far R l a := by
  have e : side R x.1 z.2 a.2 = true := by
    rw [d.1]
    exact za.2
  obtain ⟨i, hi, far⟩ := root_with_distant_line (side_valid h x.1) d.2 e
  refine ⟨(!x.1, i), ⟨by simp, hi⟩, ?_, ?_⟩
  · change (!x.1) = a.1
    rw [d.1]
    exact (opp za.1).symm
  · change distant (side R (!x.1)) i a.2
    rw [side_flip]
    exact far

theorem independent (h : ValidInc 35 R) (perfect : Perfect R)
    (d : Far R x y) (e : Far R x z) (ya : Adj R y a) (za : Adj R z a) : y = z := by
  refine Prod.ext (d.1.symm.trans e.1) ?_
  by_contra ne
  have ey : side R x.1 y.2 a.2 = true := by rw [d.1]; exact ya.2
  have ez : side R x.1 z.2 a.2 = true := by rw [e.1]; exact za.2
  obtain ⟨_,_,_,low⟩ := nonmatching_root_of_collision
    (side_valid h x.1) ne d.2 e.2 ey ez
  have high := perfect x.1 x.2 a.2
  omega

structure Window (R : Inc) where
  x : Node
  z : Node
  a : Node
  y : Node
  b : Node
  w : Node
  za : Adj R z a
  ya : Adj R y a
  yb : Adj R y b
  wb : Adj R w b
  zy : z ≠ y
  ab : a ≠ b
  yw : y ≠ w
  zw : z ≠ w
  left : Far R x z
  right : Far R x w

structure Shift (s t : Window R) : Prop where
  edge : Adj R s.x t.x
  z : t.z = s.a
  a : t.a = s.y
  y : t.y = s.b
  b : t.b = s.w

theorem shift_exists (h : ValidInc 35 R) (perfect : Perfect R) (s : Window R) :
    ∃ t, Shift s t := by
  obtain ⟨l, xl, la⟩ := lift_edge h s.left s.za
  obtain ⟨c, wc, cl⟩ := lift_edge h (far_symm s.right) xl
  have lc := far_symm cl
  have bc : s.b ≠ c := by
    intro eq
    have lb : Far R l s.b := eq.symm ▸ lc
    exact s.ab (independent h perfect la lb (adj_symm s.ya) (adj_symm s.yb))
  have ac : s.a ≠ c := by
    intro eq
    have wa : Adj R s.w s.a := eq.symm ▸ wc
    exact s.zw (independent h perfect s.left s.right s.za wa)
  exact ⟨⟨l,s.a,s.y,s.b,s.w,c,adj_symm s.ya,adj_symm s.yb,adj_symm s.wb,adj_symm wc,
    s.ab,s.yw,bc,ac,la,lc⟩, xl,rfl,rfl,rfl,rfl⟩

private theorem two_link (eq : x.1 = y.1) (l : linked (side R x.1) x.2 y.2) :
    x ≠ y ∧ ∃ a, Adj R x a ∧ Adj R y a := by
  obtain ⟨ne,i,ha,hb⟩ := l
  refine ⟨fun he => ne (congrArg Prod.snd he), (!x.1,i), ⟨by simp, ha⟩, ?_, ?_⟩
  · change y.1 ≠ !x.1
    rw [eq]
    simp
  · change side R y.1 y.2 i = true
    rw [← eq]
    exact hb

private theorem four_path (eq : x.1 = z.1) (ne : x ≠ z) (nf : ¬ Far R x z)
    (not_two : ∀ a, Adj R x a → Adj R z a → False) :
    ∃ a y b, Adj R x a ∧ Adj R y a ∧ Adj R y b ∧ Adj R z b ∧
      x ≠ y ∧ a ≠ b ∧ y ≠ z := by
  have via : ∃ m, linked (side R x.1) x.2 m ∧ linked (side R x.1) m z.2 := by
    by_contra none
    apply nf
    refine ⟨eq, fun e => ne (Prod.ext eq e), ?_, fun m hm => none ⟨m,hm⟩⟩
    intro link
    obtain ⟨_,a,xa,za⟩ := two_link eq link
    exact not_two a xa za
  obtain ⟨m,first,second⟩ := via
  obtain ⟨xy,a,xa,ya⟩ := two_link (x := x) (y := (x.1,m)) rfl first
  obtain ⟨yz,b,yb,zb⟩ := two_link (x := (x.1,m)) (y := z) eq second
  exact ⟨a,(x.1,m),b,xa,ya,yb,zb,xy,fun he => not_two b (he ▸ xa) zb,yz⟩

private theorem initial_gap (h : ValidInc 35 R) (noFive : NoFive R) :
    ∃ i j : V, distant R 0 i ∧ distant R 0 j ∧ i ≠ j ∧ ¬ distant R i j := by
  by_contra none
  let D := univ.filter (fun i => distant R 0 i)
  have zero : (0 : V) ∉ D := fun e => (mem_filter.mp e).2.1 rfl
  apply noFive
  refine ⟨insert 0 D, ?_, ?_⟩
  · rw [card_insert_of_notMem zero, show D.card = 4 from distant_card h 0]
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl | inD
  · exact (mem_filter.mp ((mem_insert.mp hj).resolve_left ne.symm)).2
  have di := (mem_filter.mp inD).2
  rcases mem_insert.mp hj with rfl | jD
  · exact (far_symm (R := R) (p := (false,0)) (q := (false,i)) ⟨rfl,di⟩).2
  by_contra nf
  exact none ⟨i,j,di,(mem_filter.mp jD).2,ne,nf⟩

theorem window_exists (h : ValidInc 35 R) (perfect : Perfect R) (noFive : NoFive R) :
    ∃ s : Window R, s.x.1 = false := by
  obtain ⟨i,j,di,dj,ne,miss⟩ := initial_gap h noFive
  let root : Node := (false,0)
  let u : Node := (false,i)
  let v : Node := (false,j)
  have du : Far R root u := ⟨rfl,di⟩
  have dv : Far R root v := ⟨rfl,dj⟩
  have diff : u ≠ v := fun he => ne (congrArg Prod.snd he)
  obtain ⟨a,y,b,ua,ya,yb,vb,uy,ab,yv⟩ :=
    four_path (R := R) (x := u) (z := v) rfl diff (fun e => miss e.2)
      (fun _ ha hb => diff (independent h perfect du dv ha hb))
  exact ⟨⟨root,u,a,y,b,v,ua,ya,yb,vb,uy,ab,yv,diff,du,dv⟩,rfl⟩

structure Rung (s : Window R) where
  l : Node
  u : Node
  r : Node
  xl : Adj R s.x l
  ul : Adj R u l
  ur : Adj R u r
  yr : Adj R s.y r
  xu : s.x ≠ u
  lr : l ≠ r
  uy : u ≠ s.y

theorem rung_exists (h : ValidInc 35 R) (perfect : Perfect R) (s : Window R) :
    Nonempty (Rung s) := by
  have eq := s.left.1.trans (same s.za s.ya)
  have diff : s.x ≠ s.y := fun he =>
    not_far (he.symm ▸ s.ya : Adj R s.x s.a) s.ya s.ya s.za s.left
  have near : ¬ Far R s.x s.y := fun d =>
    s.zy (independent h perfect s.left d s.za s.ya)
  obtain ⟨l,u,r,xl,ul,ur,yr,xu,lr,uy⟩ := four_path eq diff near
    (fun _ ha hb => not_far ha hb s.ya s.za s.left)
  exact ⟨⟨l,u,r,xl,ul,ur,yr,xu,lr,uy⟩⟩

end Cage70.PerfectStrip
#print axioms Cage70.PerfectStrip.perfect_of_maximal
#print axioms Cage70.PerfectStrip.independent
#print axioms Cage70.PerfectStrip.window_exists
#print axioms Cage70.PerfectStrip.rung_exists
#print axioms Cage70.PerfectStrip.shift_exists
