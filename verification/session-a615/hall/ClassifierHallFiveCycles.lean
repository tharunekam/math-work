import ClassifierGlobalRoot

/-!
# The matching of repeated distance witnesses at maximal score five

A repeated point-line pair has exactly two outgoing and two incoming
five-edge roots. Contract the partial bijection of repeated pairs; an arc
between two contracted vertices reverses exactly when the two heavy
entries of the corresponding tail meet. No symmetry is assumed.

Session sess-20261210-0059-a615.
-/

namespace Cage70.Geometry.FiveCycles
open Finset Erdos64Cage35 RootDistance Balance GlobalRoot Cage70.MaxRoot

abbrev flip (R : Inc) : Inc := fun a b => R b a
def Bounded (R : Inc) : Prop :=
  ∀ x l, R x l = true → rootEdges R x l ≤ 5
def Pair (R : Inc) (x z : V) : Prop := pointCount R x z = 2
def Heavy (R : Inc) (x l : V) : Prop := R x l = true ∧ rootEdges R x l = 5
def Arc (R : Inc) (x z y l : V) : Prop := Pair R x z ∧ Pair R y l ∧ Heavy R x l

variable {R : Inc} {x z y l u w : V}

theorem bounded_of_maximal (h : ValidInc 35 R)
    (hm : Cage70.MaxRoot.IsMaximal tailEdges R) (five : tailEdges R ≤ 5) :
    Bounded R := fun x l he => (global_bound h hm x l he).trans five

theorem bounded_flip (b : Bounded R) : Bounded (flip R) := by
  intro l x edge
  exact (rootEdges_dual R x l).le.trans (b x l edge)

private theorem far_symm (d : distant R x y) : distant R y x := by
  have rev {a b : V} (s : linked R a b) : linked R b a := by
    obtain ⟨hne,k,ha,hb⟩ := s
    exact ⟨hne.symm,k,hb,ha⟩
  exact ⟨d.1.symm, fun e => d.2.1 (rev e),
    fun a ha => d.2.2 a ⟨rev ha.2, rev ha.1⟩⟩

theorem pair_flip (h : ValidInc 35 R) (p : Pair R x z) : Pair (flip R) z x := by
  have he : P (flip R) z x = L R x z := by
    ext k
    simp only [P, L, mem_filter, mem_univ, true_and]
    exact ⟨fun hk => ⟨hk.2, far_symm hk.1⟩, fun hk => ⟨far_symm hk.2, hk.1⟩⟩
  change (P (flip R) z x).card = 2
  rw [he, ← balance h]
  exact p

theorem heavy_flip (e : Heavy R x l) : Heavy (flip R) l x :=
  ⟨e.1, (rootEdges_dual R x l).trans e.2⟩

theorem pair_unique (h : ValidInc 35 R) (b : Bounded R)
    (p : Pair R x z) (q : Pair R x l) : z = l := by
  by_contra ne
  let f := fun a => pointCount R x a * (pointCount R x a - 1)
  have low : (∑ a ∈ ({z, l} : Finset V), f a) ≤ collisionCost R x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  unfold Pair at p q
  rw [sum_insert (by simp [ne] : z ∉ ({l} : Finset V)), sum_singleton] at low
  dsimp only [f] at low
  rw [p, q] at low
  have high := collision_budget h (distant_card h x) (b x)
  omega

theorem pair_injective (h : ValidInc 35 R) (b : Bounded R)
    (p : Pair R x z) (q : Pair R y z) : x = y :=
  pair_unique h.transpose (bounded_flip b) (pair_flip h p) (pair_flip h q)

theorem heavy_iff (h : ValidInc 35 R) (b : Bounded R) :
    Heavy R x l ↔ ∃ z, Pair R x z ∧ l ∈ L R x z := by
  let D := univ.filter (fun z => distant (flip R) l z)
  have four : D.card = 4 := distant_card h.transpose l
  have units : (∑ _z ∈ D, (1 : ℕ)) = 4 := by
    rw [sum_const, smul_eq_mul, four]
  constructor
  · rintro ⟨e, score⟩
    by_contra miss
    have low : rootEdges R x l ≤ ∑ _z ∈ D, (1 : ℕ) := by
      change (∑ u ∈ D, pointCount R x u) ≤ ∑ _u ∈ D, (1 : ℕ)
      refine sum_le_sum ?_
      intro z hz
      have cap : pointCount R x z ≤ 2 := cap_five h (distant_card h x) (b x) z
      have ne : pointCount R x z ≠ 2 := fun he =>
        miss ⟨z, he, mem_filter.mpr ⟨mem_univ _, e, (mem_filter.mp hz).2⟩⟩
      omega
    omega
  · rintro ⟨z, p, hz⟩
    obtain ⟨e, hd⟩ := (mem_filter.mp hz).2
    have large : (∑ _z ∈ D, (1 : ℕ)) < rootEdges R x l := by
      change (∑ _u ∈ D, (1 : ℕ)) < ∑ u ∈ D, pointCount R x u
      refine sum_lt_sum ?_ ⟨z, mem_filter.mpr ⟨mem_univ _, hd⟩, ?_⟩
      · intro u hu
        change 0 < pointCount R x u
        rw [counts_equal h]
        exact card_pos.mpr ⟨l, mem_filter.mpr ⟨mem_univ _, e, (mem_filter.mp hu).2⟩⟩
      · change 1 < pointCount R x z
        unfold Pair at p
        omega
    exact ⟨e, le_antisymm (b x l e) (by omega)⟩

theorem heavy_of_pair (h : ValidInc 35 R) (b : Bounded R) (p : Pair R x z) :
    Heavy R x l ↔ l ∈ L R x z := by
  rw [heavy_iff h b]
  constructor
  · rintro ⟨w, q, hw⟩
    rw [pair_unique h b p q]
    exact hw
  · exact fun hl => ⟨z, p, hl⟩

theorem mate_of_heavy (h : ValidInc 35 R) (b : Bounded R) (e : Heavy R x l) :
    ∃ y, Pair R y l ∧ distant R x y := by
  obtain ⟨y, q, hy⟩ := (heavy_iff h.transpose (bounded_flip b)).mp (heavy_flip e)
  exact ⟨y, pair_flip h.transpose q, (mem_filter.mp hy).2.2⟩

theorem arc_flip (h : ValidInc 35 R) (a : Arc R x z y l) : Arc (flip R) l y z x :=
  ⟨pair_flip h a.2.1, pair_flip h a.1, heavy_flip a.2.2⟩

theorem arc_far (h : ValidInc 35 R) (b : Bounded R) (a : Arc R x z y l) :
    distant R x y ∧ distant (flip R) l z := by
  obtain ⟨v, q, far⟩ := mate_of_heavy h b a.2.2
  have eq := pair_injective h b q a.2.1
  subst v
  exact ⟨far, (mem_filter.mp ((heavy_of_pair h b a.1).mp a.2.2)).2.2⟩

/-- A reverse arc exists precisely at the heavy row/column crossing. -/
theorem reverse_iff (h : ValidInc 35 R) (b : Bounded R) (a : Arc R x z y l) :
    Arc R y l x z ↔ R y z = true := by
  refine ⟨fun q => q.2.2.1, fun e => ⟨a.2.1, a.1, ?_⟩⟩
  exact (heavy_of_pair h b a.2.1).mpr
    (mem_filter.mpr ⟨mem_univ _, e, far_symm (arc_far h b a).2⟩)

theorem two_out (h : ValidInc 35 R) (b : Bounded R) (p : Pair R x z) :
    ∃ y l u w, y ≠ u ∧ l ≠ w ∧ Arc R x z y l ∧ Arc R x z u w ∧
      ∀ v k, Arc R x z v k → (v = y ∧ k = l) ∨ (v = u ∧ k = w) := by
  have size : (L R x z).card = 2 := (balance h x z).symm.trans p
  obtain ⟨l, w, ne, eq⟩ := Finset.card_eq_two.mp size
  have el : Heavy R x l := (heavy_of_pair h b p).mpr (by simp [eq])
  have ew : Heavy R x w := (heavy_of_pair h b p).mpr (by simp [eq])
  obtain ⟨y, py, _⟩ := mate_of_heavy h b el
  obtain ⟨u, pu, _⟩ := mate_of_heavy h b ew
  have ny : y ≠ u := fun he => ne (pair_unique h b (he ▸ py : Pair R u l) pu)
  refine ⟨y, l, u, w, ny, ne, ⟨p, py, el⟩, ⟨p, pu, ew⟩, ?_⟩
  intro v k av
  have hk := (heavy_of_pair h b p).mp av.2.2
  rw [eq, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact Or.inl ⟨pair_injective h b av.2.1 py, rfl⟩
  · exact Or.inr ⟨pair_injective h b av.2.1 pu, rfl⟩

theorem two_in (h : ValidInc 35 R) (b : Bounded R) (p : Pair R x z) :
    ∃ y l u w, y ≠ u ∧ l ≠ w ∧ Arc R y l x z ∧ Arc R u w x z ∧
      ∀ v k, Arc R v k x z → (v = y ∧ k = l) ∨ (v = u ∧ k = w) := by
  obtain ⟨l, y, w, u, nl, ny, al, aw, all⟩ :=
    two_out h.transpose (bounded_flip b) (pair_flip h p)
  refine ⟨y, l, u, w, ny, nl, arc_flip h.transpose al, arc_flip h.transpose aw, ?_⟩
  intro v k av
  exact (all k v (arc_flip h av)).imp And.symm And.symm

/-- Conditional hypothesis exactly identifying the remaining asymmetry:
every five-edge tail has its heavy row incident to its heavy column. -/
def Crossed (R : Inc) : Prop :=
  ∀ x z y l, Arc R x z y l → R y z = true

theorem reciprocal_iff (h : ValidInc 35 R) (b : Bounded R) :
    Crossed R ↔ ∀ x z y l, Arc R x z y l → Arc R y l x z :=
  ⟨fun c x z y l a => (reverse_iff h b a).mpr (c x z y l a),
    fun c x z y l a => (c x z y l a).2.2.1⟩

theorem two_step (c : Crossed R) (a : Arc R x z y l) (d : Arc R y l u w)
    (ne : x ≠ u) : linked R x u :=
  ⟨ne, l, a.2.2.1, c y l u w d⟩

theorem no_triangle (h : ValidInc 35 R) (b : Bounded R) (c : Crossed R)
    (a : Arc R x z y l) (d : Arc R y l u w) (e : Arc R u w x z) : False := by
  have far := far_symm (arc_far h b e).1
  exact far.2.1 (two_step c a d far.1)

theorem no_square {v k : V} (h : ValidInc 35 R) (b : Bounded R) (c : Crossed R)
    (a : Arc R x z y l) (d : Arc R y l u w)
    (e : Arc R u w v k) (f : Arc R v k x z)
    (nx : x ≠ u) (ny : y ≠ v) : False := by
  have eq := h.pair x u l k nx a.2.2.1 (c y l u w d) (c v k x z f) e.2.2.1
  exact ny (pair_injective h b (eq ▸ a.2.1 : Pair R y k) e.2.1)

theorem no_pentagon {v k s t : V} (h : ValidInc 35 R) (b : Bounded R) (c : Crossed R)
    (a : Arc R x z y l) (d : Arc R y l u w)
    (e : Arc R u w v k) (f : Arc R v k s t) (g : Arc R s t x z)
    (nx : x ≠ u) (nu : u ≠ s) : False := by
  have far := far_symm (arc_far h b g).1
  exact far.2.2 u ⟨two_step c a d nx, two_step c e f nu⟩

theorem no_hexagon {v k s t p q : V} (h : ValidInc 35 R) (b : Bounded R) (c : Crossed R)
    (a : Arc R x z y l) (d : Arc R y l u w)
    (e : Arc R u w v k) (f : Arc R v k s t)
    (g : Arc R s t p q) (i : Arc R p q x z)
    (nx : x ≠ u) (xs : x ≠ s) (nu : u ≠ s) (ny : y ≠ v) : False := by
  have ne : l ≠ k := fun eq =>
    ny (pair_injective h b (eq ▸ a.2.1 : Pair R y k) e.2.1)
  exact h.no_6cycle nx xs nu ne a.2.2.1 (c y l u w d) e.2.2.1 (c v k s t f)
    g.2.2.1 (c p q x z i)

theorem no_octagon {v k s t p q i j m n : V} (h : ValidInc 35 R) (c : Crossed R)
    (a : Arc R x z y l) (d : Arc R y l u w)
    (e : Arc R u w v k) (f : Arc R v k s t)
    (g : Arc R s t p q) (r : Arc R p q i j)
    (o : Arc R i j m n) (k' : Arc R m n x z)
    (nx : x ≠ u) (xs : x ≠ s) (nu : u ≠ s)
    (ns : s ≠ i) (xi : x ≠ i) (ui : u ≠ i) : False := by
  have us : linked R s u := ⟨nu.symm, k, c v k s t f, e.2.2.1⟩
  have ix : linked R x i := ⟨xi, n, c m n x z k', o.2.2.1⟩
  exact ui (h.sq x s u i xs (two_step c a d nx) us ix (two_step c g r ns))

end Cage70.Geometry.FiveCycles
#print axioms Cage70.Geometry.FiveCycles.bounded_of_maximal
#print axioms Cage70.Geometry.FiveCycles.pair_unique
#print axioms Cage70.Geometry.FiveCycles.pair_injective
#print axioms Cage70.Geometry.FiveCycles.heavy_iff
#print axioms Cage70.Geometry.FiveCycles.arc_far
#print axioms Cage70.Geometry.FiveCycles.reverse_iff
#print axioms Cage70.Geometry.FiveCycles.two_out
#print axioms Cage70.Geometry.FiveCycles.two_in
#print axioms Cage70.Geometry.FiveCycles.reciprocal_iff
#print axioms Cage70.Geometry.FiveCycles.no_triangle
#print axioms Cage70.Geometry.FiveCycles.no_square
#print axioms Cage70.Geometry.FiveCycles.no_pentagon
#print axioms Cage70.Geometry.FiveCycles.no_hexagon
#print axioms Cage70.Geometry.FiveCycles.no_octagon
