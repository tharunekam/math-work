import ClassifierHallFiveCycles

/-!
# Third incidences forced by reciprocal roots

This file works with the original incidence relation. The unique light
incidence of a paired point is the first step of its unique length-five
path to its paired line. At a reciprocal pair of roots these light
incidences are distant on the line side as well.

The third-incidence argument is adapted from this session's
verification/session-a615/compact/active-cycles.md.
Session sess-20261210-0059-a615.
-/
namespace Cage70.Geometry.FiveCycles
open Finset Erdos64Cage35 RootDistance Balance
open private near_of_walk from ClassifierRootDistance

/-- The incidence outside the heavy 2-factor. -/
def Third (R : Inc) (x t : V) : Prop := R x t = true ∧ ¬ Heavy R x t

variable {R : Inc} {x z y l t r : V}

private theorem link_rev (e : linked R x y) : linked R y x := by
  obtain ⟨ne,k,hx,hy⟩ := e
  exact ⟨ne.symm,k,hy,hx⟩

private theorem far_rev (e : distant R x y) : distant R y x :=
  ⟨e.1.symm, fun s => e.2.1 (link_rev s),
    fun m hm => e.2.2 m ⟨link_rev hm.2, link_rev hm.1⟩⟩

theorem third_flip (e : Third R x t) : Third (flip R) t x :=
  ⟨e.1, fun d => e.2 (heavy_flip d)⟩

theorem third_unique (h : ValidInc 35 R) (b : Bounded R) (p : Pair R x z) :
    ∃! t, Third R x t := by
  let rows := univ.filter (fun t => R x t = true)
  have sub : L R x z ⊆ rows := fun v hv =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.1⟩
  have two : (L R x z).card = 2 := (balance h x z).symm.trans p
  have one : (rows \ L R x z).card = 1 := by
    rw [card_sdiff_of_subset sub, two, show rows.card = 3 from h.rows x]
  obtain ⟨v, eq⟩ := card_eq_one.mp one
  have third_iff (k : V) : Third R x k ↔ k = v := by
    rw [← mem_singleton, ← eq, mem_sdiff, Third, heavy_of_pair h b p]
    simp [rows]
  exact ⟨v, (third_iff v).mpr rfl, fun k e => (third_iff k).mp e⟩

theorem third_distant (h : ValidInc 35 R) (b : Bounded R) (c : Crossed R)
    (a : Arc R x z y l) (tx : Third R x t) (ry : Third R y r) :
    distant (flip R) t r := by
  have rev := (reciprocal_iff h b).mp c x z y l a
  have nyr : z ≠ r := fun eq => ry.2 (eq ▸ rev.2.2)
  obtain ⟨k, ek, far⟩ := root_with_distant_line h (arc_far h b a).1 ry.1
  have light : Third R x k := by
    refine ⟨ek, ?_⟩
    intro hk
    have dkz := (mem_filter.mp ((heavy_of_pair h b a.1).mp hk)).2.2
    have sub : ({z,r} : Finset V) ⊆ L R y k := by
      intro m hm
      rw [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, rev.2.2.1, far_rev dkz⟩
      · exact mem_filter.mpr ⟨mem_univ _, ry.1, far_rev far⟩
    have low := card_le_card sub
    rw [card_insert_of_notMem (by simp [nyr] : z ∉ ({r} : Finset V)), card_singleton,
        ← balance h] at low
    have high := cap_five h (distant_card h y) (b y) k
    have pair : Pair R y k := le_antisymm high low
    exact ry.2 ((heavy_of_pair h b pair).mpr
      (mem_filter.mpr ⟨mem_univ _, ry.1, far_rev far⟩))
  have eq := (third_unique h b a.1).unique tx light
  rw [eq]
  exact far

/-- A length-five walk, with the two endpoints fixed in the parameters. -/
def FiveWalk (R : Inc) (x z t u m v : V) : Prop :=
  R x t = true ∧ R u t = true ∧ R u m = true ∧ R v m = true ∧ R v z = true

variable {u m v : V}

theorem forbid_three (p : Pair R x z)
    (xt : R x t = true) (ut : R u t = true) (uz : R u z = true) : False := by
  have pos : 0 < (P R x z).card := by
    change 0 < pointCount R x z
    unfold Pair at p
    omega
  obtain ⟨y, hy⟩ := card_pos.mp pos
  obtain ⟨far, yz⟩ := (mem_filter.mp hy).2
  exact near_of_walk xt ut uz yz far

theorem nonincident (p : Pair R x z) : R x z ≠ true :=
  fun e => forbid_three p e e e

theorem walk_third (h : ValidInc 35 R) (b : Bounded R) (p : Pair R x z)
    (w : FiveWalk R x z t u m v) : Third R x t ∧ Third R v z := by
  obtain ⟨xt,ut,um,vm,vz⟩ := w
  constructor
  · refine ⟨xt, fun heavy => ?_⟩
    have far := (mem_filter.mp ((heavy_of_pair h b p).mp heavy)).2.2
    exact near_of_walk (R := flip R) ut um vm vz far
  · refine ⟨vz, fun heavy => ?_⟩
    have far := (mem_filter.mp ((heavy_of_pair h.transpose (bounded_flip b)
      (pair_flip h p)).mp (heavy_flip heavy))).2.2
    exact near_of_walk vm um ut xt far

theorem walk_exists (h : ValidInc 35 R) (b : Bounded R) (p : Pair R x z) :
    ∃ t u m v, FiveWalk R x z t u m v := by
  obtain ⟨t, third, _⟩ := third_unique h b p
  have ne : t ≠ z := fun eq => nonincident p (eq ▸ third.1)
  have not_linked : ¬ linked (flip R) t z := by
    rintro ⟨_, u, ut, uz⟩
    exact forbid_three p third.1 ut uz
  have near : ¬ distant (flip R) t z := fun far =>
    third.2 ((heavy_of_pair h b p).mpr (mem_filter.mpr ⟨mem_univ _, third.1, far⟩))
  have middle : ∃ m, linked (flip R) t m ∧ linked (flip R) m z := by
    by_contra missing
    exact near ⟨ne, not_linked, fun m hm => missing ⟨m, hm⟩⟩
  obtain ⟨m, ⟨_,u,ut,um⟩, _, v, vm, vz⟩ := middle
  exact ⟨t, u, m, v, third.1, ut, um, vm, vz⟩

private theorem walk_middle (p : Pair R x z) (w : FiveWalk R x z t u m v) :
    linked (flip R) t m ∧ linked (flip R) z m := by
  obtain ⟨xt,ut,um,vm,vz⟩ := w
  have nt : t ≠ m := fun eq => forbid_three p (eq ▸ xt : R x m = true) vm vz
  have nz : z ≠ m := fun eq => forbid_three p xt ut (eq.symm ▸ um : R u z = true)
  exact ⟨⟨nt, u, ut, um⟩, ⟨nz, v, vz, vm⟩⟩

theorem walk_unique {t' u' m' v' : V} (h : ValidInc 35 R) (b : Bounded R)
    (p : Pair R x z) (w : FiveWalk R x z t u m v) (w' : FiveWalk R x z t' u' m' v') :
    t = t' ∧ u = u' ∧ m = m' ∧ v = v' := by
  have a := walk_third h b p w
  have a' := walk_third h b p w'
  have eq := (third_unique h b p).unique a.1 a'.1
  subst t'
  have ne : t ≠ z := fun ez => nonincident p (ez ▸ a.1.1)
  obtain ⟨ltm, lzm⟩ := walk_middle p w
  obtain ⟨ltm', lzm'⟩ := walk_middle p w'
  have eqm := h.transpose.sq t z m m' ne ltm lzm ltm' lzm'
  subst m'
  obtain ⟨_,ut,um,vm,vz⟩ := w
  obtain ⟨_,ut',um',vm',vz'⟩ := w'
  exact ⟨rfl, h.transpose.pair t m u u' ltm.1 ut um ut' um',
    rfl, h.transpose.pair z m v v' lzm.1 vz vm vz' vm'⟩

end Cage70.Geometry.FiveCycles
#print axioms Cage70.Geometry.FiveCycles.third_unique
#print axioms Cage70.Geometry.FiveCycles.third_distant
#print axioms Cage70.Geometry.FiveCycles.forbid_three
#print axioms Cage70.Geometry.FiveCycles.nonincident
#print axioms Cage70.Geometry.FiveCycles.walk_third
#print axioms Cage70.Geometry.FiveCycles.walk_exists
#print axioms Cage70.Geometry.FiveCycles.walk_unique
