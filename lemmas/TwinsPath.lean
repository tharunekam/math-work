import TwinsBranches

/-! # Existence and uniqueness of the possible central path -/
namespace Cage70.Twins

open Finset Erdos64Cage35 Cage70.Geometry Cage70.Geometry.RootDistance Cage70.PerfectStrip

def dual (R : Inc) : Inc := fun l x => R x l

variable {R : Inc} {x z : V}

theorem rev_distance {x y : V} (h : distant R x y) : distant R y x := by
  have e : Far R (false,x) (false,y) := ⟨rfl,h⟩
  exact (far_symm e).2

theorem dual_count (h : ValidInc 35 R) (x z : V) :
    pointCount (dual R) z x = pointCount R x z := by
  rw [counts_equal h]
  unfold pointCount lineCount
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun e => ⟨e.2,rev_distance e.1⟩,fun e => ⟨rev_distance e.2,e.1⟩⟩

theorem near_forbidden (e : 2 ≤ pointCount R x z) {y : V} (hy : R y z = true) :
    x ≠ y ∧ ¬ linked R x y := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < pointCount R x z by omega)
  obtain ⟨du, uz⟩ := (mem_filter.mp hu).2
  constructor
  · intro eq
    subst y
    exact du.2.1 ⟨du.1, z, hy, uz⟩
  · intro link
    by_cases same : y = u
    · subst y
      exact du.2.1 link
    · exact du.2.2 y ⟨link, same, z, hy, uz⟩

theorem all_remote (h : ValidInc 35 R) (e : 3 ≤ pointCount R x z)
    {y : V} (hy : R y z = true) : distant R x y := by
  have eq : (univ.filter fun u => distant R x u ∧ R u z = true) =
      univ.filter fun u => R u z = true := by
    apply eq_of_subset_of_card_le
    · exact fun _ hu => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2.2⟩
    · rw [h.cols]
      exact e
  exact (mem_filter.mp (show y ∈ univ.filter (fun u => distant R x u ∧ R u z = true)
    by rw [eq]; exact mem_filter.mpr ⟨mem_univ _, hy⟩)).2.1

theorem other_remote (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    {d y : V} (hd : R d z = true) (nd : ¬ distant R x d)
    (hy : R y z = true) (ne : y ≠ d) : distant R x y := by
  have eq : (univ.filter fun u => distant R x u ∧ R u z = true) =
      (univ.filter fun u => R u z = true).erase d := by
    apply eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨du, uz⟩ := (mem_filter.mp hu).2
      exact mem_erase.mpr ⟨fun he => nd (he ▸ du), mem_filter.mpr ⟨mem_univ _, uz⟩⟩
    · have dm : d ∈ univ.filter (fun u => R u z = true) := mem_filter.mpr ⟨mem_univ _,hd⟩
      rw [card_erase_of_mem dm, h.cols]
      exact e
  have mem : y ∈ (univ.filter (fun u => R u z = true)).erase d := mem_erase.mpr
    ⟨ne, mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  rw [← eq] at mem
  exact (mem_filter.mp mem).2.1

structure Bridge (R : Inc) (x z a b c d : V) : Prop where
  left : Begins R x a b c
  right : Begins (dual R) z d c b
  missX : ¬ distant R x d
  missZ : ¬ distant (dual R) z a

theorem bridge (h : ValidInc 35 R) (e : 2 ≤ pointCount R x z)
    (lt : pointCount R x z < 3) : ∃ a b c d, Bridge R x z a b c d := by
  have ex : ∃ d, R d z = true ∧ ¬ distant R x d := by
    by_contra! bad
    have sub : (univ.filter fun u => R u z = true) ⊆
        univ.filter fun u => distant R x u ∧ R u z = true := by
      intro u hu
      have uz := (mem_filter.mp hu).2
      exact mem_filter.mpr ⟨mem_univ _, bad u uz, uz⟩
    have le := card_le_card sub
    rw [h.cols] at le
    exact (not_le.mpr lt) le
  obtain ⟨d, dz, nd⟩ := ex
  obtain ⟨xd, no⟩ := near_forbidden e dz
  obtain ⟨b, ⟨xb, a, xa, ba⟩, bd, c, bc, dc⟩ :
      ∃ b, linked R x b ∧ linked R b d := by
    by_contra bad
    exact nd ⟨xd, no, fun _ pair => bad ⟨_,pair⟩⟩
  have ca : c ≠ a := by
    intro eq
    exact no ⟨xd, a, xa, eq ▸ dc⟩
  have cz : c ≠ z := by
    intro eq
    exact (near_forbidden e (y := b) (eq ▸ bc)).2 ⟨xb,a,xa,ba⟩
  refine ⟨a,b,c,d,⟨xa,ba,xb.symm,bc,ca⟩,⟨dz,dc,cz,bc,bd⟩,nd,?_⟩
  intro far
  exact far.2.2 c ⟨⟨cz.symm,d,dz,dc⟩,ca,b,bc,ba⟩

structure Pair (R : Inc) (x z : V) (short : Bool)
    (t : Branches R x) (u : Branches (dual R) z) : Prop where
  remoteX : ∀ i, short = false ∨ i ≠ 0 → distant R x (u.a i)
  remoteZ : ∀ i, short = false ∨ i ≠ 0 → distant (dual R) z (t.a i)
  overlapX : short = true → t.b 0 = u.c 0
  overlapZ : short = true → u.b 0 = t.c 0

theorem choose_pair (h : ValidInc 35 R) (x z : V) (e : 2 ≤ pointCount R x z) :
    ∃ (short : Bool) (t : Branches R x) (u : Branches (dual R) z), Pair R x z short t u := by
  have ed : 2 ≤ pointCount (dual R) z x := by rw [dual_count h]; exact e
  by_cases big : 3 ≤ pointCount R x z
  · obtain ⟨t, _⟩ := grow h x 0 0 0 False (fun bad => bad.elim)
    obtain ⟨u, _⟩ := grow (R := dual R) h.transpose z 0 0 0 False (fun bad => bad.elim)
    have big' : 3 ≤ pointCount (dual R) z x := by rw [dual_count h]; exact big
    exact ⟨false,t,u,fun i _ => all_remote h big (u.first i),
      fun i _ => all_remote h.transpose big' (t.first i), by simp, by simp⟩
  obtain ⟨a,b,c,d,p⟩ := bridge h e (lt_of_not_ge big)
  obtain ⟨t, ta⟩ := grow h x a b c True (fun _ => p.left)
  obtain ⟨u, ud⟩ := grow (R := dual R) h.transpose z d c b True (fun _ => p.right)
  obtain ⟨t0,t1,t2⟩ := ta trivial
  obtain ⟨u0,u1,u2⟩ := ud trivial
  refine ⟨true,t,u,?_,?_,fun _ => t1.trans u2.symm,fun _ => u1.trans t2.symm⟩
  · intro i hi
    apply other_remote h e p.right.1 p.missX (u.first i)
    rw [← u0]
    exact u.ai.ne (hi.resolve_left (by decide))
  · intro i hi
    apply other_remote (R := dual R) h.transpose ed p.left.1 p.missZ (t.first i)
    rw [← t0]
    exact t.ai.ne (hi.resolve_left (by decide))

end Cage70.Twins

#print axioms Cage70.Twins.near_forbidden
#print axioms Cage70.Twins.bridge
#print axioms Cage70.Twins.choose_pair
