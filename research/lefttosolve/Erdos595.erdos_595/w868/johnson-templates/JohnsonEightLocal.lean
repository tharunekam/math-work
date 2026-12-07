import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.JohnsonEight
open SimpleGraph
universe u
variable {V : Type u}

def add (a b : V → Bool) : V → Bool := fun z => xor (a z) (b z)

noncomputable def atom (x : V) : V → Bool := by
  classical
  exact fun z => decide (z = x)

noncomputable def edgePair (x y : V) : V → Bool := add (atom x) (atom y)

def EdgeVec (G : SimpleGraph V) (a : V → Bool) : Prop :=
  ∃ x y, G.Adj x y ∧ a = edgePair x y

private theorem self_add (a : V → Bool) : add a a = fun _ => false := by
  funext z
  exact (show ∀ v : Bool, xor v v = false by decide) (a z)

private theorem pair_comm (x y : V) : edgePair x y = edgePair y x := by
  funext z
  exact (show ∀ a b : Bool, xor a b = xor b a by decide) (atom x z) (atom y z)

private theorem cancel_fork (p q r : V) :
    add (edgePair p q) (edgePair p r) = edgePair q r := by
  funext z
  exact (show ∀ a b c : Bool, xor (xor a b) (xor a c) = xor b c by decide)
    (atom p z) (atom q z) (atom r z)

private theorem marks {x y : V} (ne : x ≠ y) (z : V) :
    edgePair x y z = true ↔ z = x ∨ z = y := by
  classical
  by_cases hx : z = x
  · subst z
    simp [edgePair, atom, add, ne]
  · by_cases hy : z = y
    · subst z
      simp [edgePair, atom, add, hx]
    · simp [edgePair, atom, add, hx, hy]

private theorem blank {x y z : V} (hx : z ≠ x) (hy : z ≠ y) :
    edgePair x y z = false := by
  classical
  simp [edgePair, atom, add, hx, hy]

private theorem sum_left {a b : V → Bool} {z : V} (ha : a z = true) (hb : b z = false) :
    add a b z = true := by simp [add, ha, hb]

private theorem sum_right {a b : V → Bool} {z : V} (ha : a z = false) (hb : b z = true) :
    add a b z = true := by simp [add, ha, hb]

private theorem nonzero {G : SimpleGraph V} {a : V → Bool} (edge : EdgeVec G a) :
    a ≠ fun _ => false := by
  rintro zero
  obtain ⟨x, y, xy, eq⟩ := edge
  have t := (marks xy.ne x).2 (Or.inl rfl)
  have h : false = true := (congrFun (zero.symm.trans eq) x).trans t
  contradiction

private theorem read_pair {G : SimpleGraph V} {a b : V} (edge : EdgeVec G (edgePair a b)) :
    G.Adj a b := by
  have ne : a ≠ b := by
    rintro rfl
    exact nonzero edge (self_add (atom a))
  obtain ⟨x,y,xy,eq⟩ := edge
  have at_end (z : V) (h : edgePair a b z = true) : z = x ∨ z = y :=
    (marks xy.ne z).1 ((congrFun eq z).symm.trans h)
  rcases at_end a ((marks ne a).2 (Or.inl rfl)) with ha | ha <;>
    rcases at_end b ((marks ne b).2 (Or.inr rfl)) with hb | hb
  · exact (ne (ha.trans hb.symm)).elim
  · rw [ha, hb]
    exact xy
  · rw [ha, hb]
    exact xy.symm
  · exact (ne (ha.trans hb.symm)).elim

private theorem intersect_of_sum {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (cd : G.Adj c d)
    (sum : EdgeVec G (add (edgePair a b) (edgePair c d))) :
    a = c ∨ a = d ∨ b = c ∨ b = d := by
  by_contra no
  have ac : a ≠ c := fun h => no (Or.inl h)
  have ad : a ≠ d := fun h => no (Or.inr (Or.inl h))
  have bc : b ≠ c := fun h => no (Or.inr (Or.inr (Or.inl h)))
  have bd : b ≠ d := fun h => no (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨x, y, xy, eq⟩ := sum
  have endpt (z : V) (h : add (edgePair a b) (edgePair c d) z = true) : z = x ∨ z = y :=
    (marks xy.ne z).1 ((congrFun eq z).symm.trans h)
  have hA := endpt a (sum_left ((marks ab.ne a).2 (Or.inl rfl)) (blank ac ad))
  have hB := endpt b (sum_left ((marks ab.ne b).2 (Or.inr rfl)) (blank bc bd))
  have hC := endpt c (sum_right (blank (Ne.symm ac) (Ne.symm bc)) ((marks cd.ne c).2 (Or.inl rfl)))
  have an := ab.ne
  rcases hA with h | h <;> rcases hB with j | j <;> rcases hC with k | k <;> grind

private theorem align {G : SimpleGraph V} {a b : V → Bool}
    (ea : EdgeVec G a) (eb : EdgeVec G b) (es : EdgeVec G (add a b)) :
    ∃ p q r, G.Adj p q ∧ G.Adj p r ∧ a = edgePair p q ∧ b = edgePair p r := by
  obtain ⟨u, v, uv, rfl⟩ := ea
  obtain ⟨x, y, xy, rfl⟩ := eb
  rcases intersect_of_sum uv xy es with h | h | h | h
  · subst x
    exact ⟨u, v, y, uv, xy, rfl, rfl⟩
  · subst y
    exact ⟨u, v, x, uv, xy.symm, rfl, pair_comm _ _⟩
  · subst x
    exact ⟨v, u, y, uv.symm, xy, pair_comm _ _, rfl⟩
  · subst y
    exact ⟨v, u, x, uv.symm, xy.symm, pair_comm _ _, pair_comm _ _⟩

private theorem no_star {G : SimpleGraph V} (free : G.CliqueFree 4) {p q r s : V}
    (pq : G.Adj p q) (pr : G.Adj p r) (ps : G.Adj p s)
    (qr : G.Adj q r) (qs : G.Adj q s) (rs : G.Adj r s) : False := by
  classical
  have t : G.IsNClique 3 {q, r, s} := is3Clique_triple_iff.2 ⟨qr,qs,rs⟩
  have cone : ∀ x ∈ ({q,r,s} : Finset V), G.Adj p x := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with eq | eq | eq
    · exact eq.symm ▸ pq
    · exact eq.symm ▸ pr
    · exact eq.symm ▸ ps
  exact (t.insert cone).not_cliqueFree free

private theorem fork_adj {G : SimpleGraph V} {p q r : V}
    (e : EdgeVec G (add (edgePair p q) (edgePair p r))) : G.Adj q r :=
  read_pair (cancel_fork p q r ▸ e)

/-- Three edges whose three binary sums are all edges must be the sides of one triangle.
The competing star configuration would make its four endpoints a K4. -/
theorem star_collapse {G : SimpleGraph V} (free : G.CliqueFree 4) {a b c : V → Bool}
    (ea : EdgeVec G a) (eb : EdgeVec G b) (ec : EdgeVec G c)
    (eab : EdgeVec G (add a b)) (eac : EdgeVec G (add a c)) (ebc : EdgeVec G (add b c)) :
    add (add a b) c = fun _ => false := by
  obtain ⟨p,q,r,pq,pr,ha,hb⟩ := align ea eb eab
  subst a
  subst b
  obtain ⟨u,v,uv,rfl⟩ := ec
  have qr := fork_adj eab
  have s1 := intersect_of_sum pq uv eac
  have s2 := intersect_of_sum pr uv ebc
  by_cases punct : p = u ∨ p = v
  · rcases punct with h | h
    · subst u
      exact (no_star free pq pr uv qr (fork_adj eac) (fork_adj ebc)).elim
    · subst v
      rw [pair_comm u p] at eac ebc
      exact (no_star free pq pr uv.symm qr (fork_adj eac) (fork_adj ebc)).elim
  · have bothq : q = u ∨ q = v := by tauto
    have bothr : r = u ∨ r = v := by tauto
    have same : edgePair u v = edgePair q r := by
      rcases bothq with hq | hq <;> rcases bothr with hr | hr
      · exact (qr.ne (hq.trans hr.symm)).elim
      · rw [hq, hr]
      · rw [hq, hr]
        exact pair_comm _ _
      · exact (qr.ne (hq.trans hr.symm)).elim
    rw [cancel_fork, same]
    exact self_add (edgePair q r)

end W868.JohnsonEight

#print axioms W868.JohnsonEight.star_collapse

namespace W868.JohnsonEight

variable {V : Type*}

/-- Public form of the local incidence test: a two-endpoint xor which is
still an edge forces the two generating edges to intersect. -/
theorem intersect_edgevec_sum {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (cd : G.Adj c d)
    (sum : EdgeVec G (add (edgePair a b) (edgePair c d))) :
    a = c ∨ a = d ∨ b = c ∨ b = d :=
  intersect_of_sum ab cd sum

theorem align_edgevec {G : SimpleGraph V} {a b : V → Bool}
    (ea : EdgeVec G a) (eb : EdgeVec G b) (es : EdgeVec G (add a b)) :
    ∃ p q r, G.Adj p q ∧ G.Adj p r ∧ a = edgePair p q ∧ b = edgePair p r :=
  align ea eb es

theorem fork_edgevec_adj {G : SimpleGraph V} {p q r : V}
    (e : EdgeVec G (add (edgePair p q) (edgePair p r))) : G.Adj q r :=
  fork_adj e

end W868.JohnsonEight

#print axioms W868.JohnsonEight.intersect_edgevec_sum
#print axioms W868.JohnsonEight.align_edgevec
#print axioms W868.JohnsonEight.fork_edgevec_adj
