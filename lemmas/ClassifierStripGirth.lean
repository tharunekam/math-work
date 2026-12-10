import ClassifierStripGeometry
import ClassifierStripNode

/-! # The upstream incidence conditions exclude every nonbacktracking
closed walk of positive length below ten, on either color.
Session sess-20261210-0059-a615. -/
namespace Cage70.PerfectStrip
open Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance
open private exists_third_point from Geometry

variable {R : Inc} {x a y b z : Node}

lemma two_color (p : Adj R x a) (q : Adj R a y) : x.1 = y.1 := by
  have e : ∀ i j k : Bool, i ≠ j → j ≠ k → i = k := by decide
  exact e _ _ _ p.1 q.1

lemma two_link (p : Adj R x a) (q : Adj R a y) (ne : x ≠ y) :
    linked (side R x.1) x.2 y.2 := by
  have col := two_color p q
  exact ⟨fun e => ne (Prod.ext col e),a.2,p.2,by rw [col]; exact (adj_symm q).2⟩

lemma four_leg (h : ValidInc 35 R) (p : Adj R x a) (q : Adj R a y)
    (r : Adj R y b) (s : Adj R b z) (xy : x ≠ y) (ab : a ≠ b) (yz : y ≠ z) :
    x.2 ≠ z.2 ∧ ¬ linked (side R x.1) x.2 z.2 := by
  have hR := side_valid h x.1
  have cxy := two_color p q
  have cyz := two_color r s
  have nz : a.2 ≠ b.2 := fun e => ab (Prod.ext (two_color q r) e)
  have hx := two_link p q xy
  have hy := two_link r s yz
  rw [← cxy] at hy
  have ya : side R x.1 y.2 a.2 = true := by rw [cxy]; exact (adj_symm q).2
  have yb : side R x.1 y.2 b.2 = true := by rw [cxy]; exact r.2
  have zb : side R x.1 z.2 b.2 = true := by rw [cxy,cyz]; exact (adj_symm s).2
  have ne : x.2 ≠ z.2 := by
    intro e
    rw [← e] at zb
    exact nz (hR.pair _ _ _ _ hx.1 p.2 ya zb yb)
  refine ⟨ne,?_⟩
  rintro ⟨_,l,xl,zl⟩
  obtain ⟨w,wx,wz,wl⟩ := exists_third_point hR ne xl zl
  have yw : y.2 = w := hR.sq _ _ _ _ ne hx ⟨hy.1.symm,b.2,zb,yb⟩
    ⟨wx.symm,l,xl,wl⟩ ⟨wz.symm,l,zl,wl⟩
  rw [← yw] at wl
  exact nz ((hR.pair _ _ _ _ hx.1 p.2 ya xl wl).trans
    (hR.pair _ _ _ _ hy.1 yb zb wl zl).symm)

lemma eight_leg (h : ValidInc 35 R) {u v w : Node} (p : Adj R x a) (q : Adj R a y)
    (r : Adj R y b) (s : Adj R b z) (t : Adj R z u) (f : Adj R u v)
    (g : Adj R v w) (k : Adj R w x)
    (xy : x ≠ y) (ab : a ≠ b) (yz : y ≠ z) (bu : b ≠ u)
    (zv : z ≠ v) (_uw : u ≠ w) (vx : v ≠ x) : False := by
  have xz := (four_leg h p q r s xy ab yz).1
  have yv := (four_leg h r s t f yz bu zv).1
  have e := two_link p q xy
  have a1 := two_link (adj_symm s) (adj_symm r) yz.symm
  have a2 := two_link (adj_symm k) (adj_symm g) vx.symm
  have a3 := two_link t f zv
  have col := (two_color p q).trans (two_color r s)
  rw [← col] at a1 a3
  exact yv ((side_valid h x.1).sq _ _ _ _ xz e a1 a2 a3)

theorem girth (h : ValidInc 35 R) : Strip.NoShort (Adj R) := by
  intro v k pos le edge nb eq
  have step (i : ℕ) (hi : i + 1 < k) : (v i).1 = (v (i+2)).1 :=
    two_color (edge i (by omega)) (edge (i+1) hi)
  have odd (i : ℕ) (hi : i < k) (last : i+1 = k) (c : (v 0).1 = (v i).1) : False :=
    (edge i hi).1 (c.symm.trans (congrArg Prod.fst (eq.trans (congrArg v last.symm))))
  interval_cases k
  · exact odd 0 (by decide) rfl rfl
  · exact nb 0 (by decide) eq
  · exact odd 2 (by decide) rfl (step 0 (by decide))
  · exact (four_leg h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))).1 (congrArg Prod.snd eq)
  · exact odd 4 (by decide) rfl ((step 0 (by decide)).trans (step 2 (by decide)))
  · have q := (four_leg h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))).2
    have p := two_link (adj_symm (edge 5 (by decide))) (adj_symm (edge 4 (by decide))) (nb 4 (by decide)).symm
    rw [← eq] at p
    exact q p
  · exact odd 6 (by decide) rfl (((step 0 (by decide)).trans (step 2 (by decide))).trans (step 4 (by decide)))
  · have last := edge 7 (by decide)
    change Adj R (v 7) (v 8) at last
    rw [← eq] at last
    have ending := nb 6 (by decide)
    change v 6 ≠ v 8 at ending
    rw [← eq] at ending
    exact eight_leg h (edge 0 (by decide)) (edge 1 (by decide)) (edge 2 (by decide)) (edge 3 (by decide))
      (edge 4 (by decide)) (edge 5 (by decide)) (edge 6 (by decide)) last (nb 0 (by decide)) (nb 1 (by decide)) (nb 2 (by decide))
      (nb 3 (by decide)) (nb 4 (by decide)) (nb 5 (by decide)) ending
  · exact odd 8 (by decide) rfl ((((step 0 (by decide)).trans (step 2 (by decide))).trans (step 4 (by decide))).trans (step 6 (by decide)))

end Cage70.PerfectStrip
#print axioms Cage70.PerfectStrip.girth
