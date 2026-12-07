import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Tactic.Choose

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000

namespace W868.MutualBaseLower
open Filter SimpleGraph
variable {B I : Type*}

def trace (H : SimpleGraph B) (U : Ultrafilter B) : Set B :=
  {t | ∀ᶠ x in (U : Filter B), H.Adj t x}

def forward (H : SimpleGraph B) (U V : Ultrafilter B) : Prop :=
  ∀ᶠ t in (U : Filter B), t ∈ trace H V

private theorem noFour (H : SimpleGraph B) (free : H.CliqueFree 4) (a b c d : B)
    (ab : H.Adj a b) (ac : H.Adj a c) (ad : H.Adj a d)
    (bc : H.Adj b c) (bd : H.Adj b d) (cd : H.Adj c d) : False := by
  classical
  have one : H.IsNClique 1 {d} := by simp
  have two : H.IsNClique 2 {c,d} := one.insert (by simpa using cd)
  have three : H.IsNClique 3 {b,c,d} := two.insert (by simp [bc,bd])
  exact (three.insert (a := a) (by simp [ab,ac,ad])).not_cliqueFree free

/-- No base point can see the traces of a forward triangle in a K4-free base. -/
theorem no_common_triangle_trace (H : SimpleGraph B) (free : H.CliqueFree 4)
    (U V W : Ultrafilter B) (uv : forward H U V) (uw : forward H U W)
    (vw : forward H V W) (t : B) (ut : t ∈ trace H U) (vt : t ∈ trace H V)
    (wt : t ∈ trace H W) : False := by
  have first : ∀ᶠ a in (U : Filter B), H.Adj t a ∧ a ∈ trace H V ∧ a ∈ trace H W :=
    Filter.Eventually.and ut (Filter.Eventually.and uv uw)
  obtain ⟨a,ta,aV,aW⟩ := first.exists
  have second : ∀ᶠ b in (V : Filter B), H.Adj t b ∧ H.Adj a b ∧ b ∈ trace H W :=
    Filter.Eventually.and vt (Filter.Eventually.and aV vw)
  obtain ⟨b,tb,ab,bW⟩ := second.exists
  have third : ∀ᶠ c in (W : Filter B), H.Adj t c ∧ H.Adj a c ∧ H.Adj b c :=
    Filter.Eventually.and wt (Filter.Eventually.and aW bW)
  obtain ⟨c,tc,ac,bc⟩ := third.exists
  exact noFour H free t a b c ta tb tc ab ac bc

/-- A common-neighbour demand for each index forces that many distinct base points.
Only directed incidences needed in the argument are assumed. -/
theorem injection_of_demands (H : SimpleGraph B) (free : H.CliqueFree 4)
    (C : Ultrafilter B) (A Z Y : I → Ultrafilter B)
    (yc : ∀ i, forward H (Y i) C)
    (ya : ∀ i, forward H (Y i) (A i))
    (yz : ∀ i, forward H (Y i) (Z i))
    (ca : ∀ i, forward H C (A i))
    (cz : ∀ i, forward H C (Z i))
    (az : ∀ i j, i ≠ j → forward H (A i) (Z j)) :
    Nonempty (I ↪ B) := by
  classical
  have existsPoint (i : I) : ∃ t, t ∈ trace H C ∧ t ∈ trace H (A i) ∧ t ∈ trace H (Z i) := by
    have large : ∀ᶠ t in (Y i : Filter B),
        t ∈ trace H C ∧ t ∈ trace H (A i) ∧ t ∈ trace H (Z i) :=
      Filter.Eventually.and (yc i) (Filter.Eventually.and (ya i) (yz i))
    exact large.exists
  choose t inC inA inZ using existsPoint
  refine ⟨⟨t, ?_⟩⟩
  intro i j eq
  by_contra ne
  have z : t i ∈ trace H (Z j) := by rw [eq]; exact inZ j
  exact no_common_triangle_trace H free C (A i) (Z j) (ca i) (cz j)
    (az i j ne) (t i) (inC i) (inA i) z

/-- An induced matching injects into pairs of base traces, without clique assumptions. -/
theorem matching_trace_injection (H : SimpleGraph B) (U V : I → Ultrafilter B)
    (diag : ∀ i, forward H (U i) (V i) ∧ forward H (V i) (U i))
    (off : ∀ i j, i ≠ j → ¬ (forward H (U i) (V j) ∧ forward H (V j) (U i))) :
    Nonempty (I ↪ (Set B × Set B)) := by
  classical
  refine ⟨⟨fun i => (trace H (U i),trace H (V i)), ?_⟩⟩
  intro i j eq
  by_contra ne
  have a : trace H (U i) = trace H (U j) := congrArg Prod.fst eq
  have b : trace H (V i) = trace H (V j) := congrArg Prod.snd eq
  apply off i j ne
  constructor
  · change ∀ᶠ t in (U i : Filter B), t ∈ trace H (V j)
    rw [← b]
    exact (diag i).1
  · change ∀ᶠ t in (V j : Filter B), t ∈ trace H (U i)
    rw [a]
    exact (diag j).2

inductive Rim (I : Type*) where
  | a (i : I)
  | b (i : I)
  | page (i : I)

abbrev Vertex (I : Type*) := Option (Rim I)

def rimAdj : Rim I → Rim I → Prop
  | .a i, .b j => i ≠ j
  | .b j, .a i => i ≠ j
  | .a i, .page j => i = j
  | .page j, .a i => i = j
  | .b i, .page j => i = j
  | .page j, .b i => i = j
  | _, _ => False

def probeAdj : Vertex I → Vertex I → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => True
  | some u, some v => rimAdj u v

def probe (I : Type*) : SimpleGraph (Vertex I) where
  Adj := probeAdj
  symm := ⟨by
    intro u v h
    cases u with
    | none => cases v <;> exact h
    | some u =>
      cases v with
      | none => exact h
      | some v => cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some u => cases u <;> exact h⟩

private theorem rim_no_triangle (u v w : Rim I) (uv : rimAdj u v)
    (uw : rimAdj u w) (vw : rimAdj v w) : False := by
  cases u <;> cases v <;> cases w <;> simp_all [rimAdj]

theorem probe_free (I : Type*) : (probe I).CliqueFree 4 := by
  classical
  by_contra fail
  let f := SimpleGraph.topEmbeddingOfNotCliqueFree fail
  have e (i j : Fin 4) (ne : i ≠ j) : (probe I).Adj (f i) (f j) := f.map_rel_iff.mpr ne
  have bad (p q r s : Vertex I) (pq : probeAdj p q) (pr : probeAdj p r)
      (ps : probeAdj p s) (qr : probeAdj q r) (qs : probeAdj q s)
      (rs : probeAdj r s) : False := by
    cases p <;> cases q <;> cases r <;> cases s <;>
      first | exact False.elim pq | exact False.elim pr | exact False.elim ps
            | exact False.elim qr | exact False.elim qs | exact False.elim rs
            | exact rim_no_triangle _ _ _ pq pr qr | exact rim_no_triangle _ _ _ pq ps qs
            | exact rim_no_triangle _ _ _ pr ps rs
            | exact rim_no_triangle _ _ _ qr qs rs
  exact bad (f 0) (f 1) (f 2) (f 3) (e 0 1 (by decide)) (e 0 2 (by decide))
    (e 0 3 (by decide)) (e 1 2 (by decide)) (e 1 3 (by decide)) (e 2 3 (by decide))

def paint : Vertex I → Fin 4
  | none => 0
  | some (.a _) => 1
  | some (.b _) => 2
  | some (.page _) => 3

theorem probe_four_colourable (I : Type*) : (probe I).Colorable 4 := by
  refine ⟨SimpleGraph.Coloring.mk (paint : Vertex I → Fin 4) ?_⟩
  intro u v h
  cases u with
  | none => cases v with
    | none => exact False.elim h
    | some v => cases v <;> (dsimp only [paint]; decide)
  | some u => cases v with
    | none => cases u <;> (dsimp only [paint]; decide)
    | some v => cases u <;> cases v <;> first | exact False.elim h | (dsimp only [paint]; decide)

private theorem wheel_obstruction :
    ∀ c a b d e f : Fin 3,
      c ≠ a → c ≠ b → c ≠ d → c ≠ e → c ≠ f →
      a ≠ b → b ≠ d → d ≠ e → e ≠ f → f ≠ a → False := by
  intro c a b d e f ca cb cd ce cf ab bd de ef fa
  omega

/-- Three distinct indices already give a five-cycle below the common cone. -/
theorem probe_not_three_colourable (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ¬ (probe I).Colorable 3 := by
  rintro ⟨col⟩
  have proper (u v : Vertex I) (edge : (probe I).Adj u v) : col u ≠ col v := col.map_rel' edge
  have cone (u : Rim I) : col none ≠ col (some u) := proper none (some u) trivial
  exact wheel_obstruction (col none) (col (some (.a i))) (col (some (.page i)))
    (col (some (.b i))) (col (some (.a j))) (col (some (.b k)))
    (cone _) (cone _) (cone _) (cone _) (cone _)
    (proper _ _ (show rimAdj (.a i) (.page i) from rfl))
    (proper _ _ (show rimAdj (.page i) (.b i) from rfl))
    (proper _ _ (show rimAdj (.b i) (.a j) from Ne.symm ij))
    (proper _ _ (show rimAdj (.a j) (.b k) from jk))
    (proper _ _ (show rimAdj (.b k) (.a i) from ik))

/-- Even an edge-preserving representation of this concrete four-colourable
K4-free graph into uncoordinated forward adjacency forces the full base size. -/
theorem full_base_of_representation (H : SimpleGraph B) (free : H.CliqueFree 4)
    (U : Vertex I → Ultrafilter B)
    (map_edges : ∀ u v, (probe I).Adj u v → forward H (U u) (U v)) :
    Nonempty (I ↪ B) := by
  let a (i : I) : Vertex I := some (.a i)
  let b (i : I) : Vertex I := some (.b i)
  let y (i : I) : Vertex I := some (.page i)
  apply injection_of_demands H free (U none) (fun i => U (a i))
    (fun i => U (b i)) (fun i => U (y i))
  · exact fun i => map_edges (y i) none trivial
  · exact fun i => map_edges (y i) (a i) rfl
  · exact fun i => map_edges (y i) (b i) rfl
  · exact fun i => map_edges none (a i) trivial
  · exact fun i => map_edges none (b i) trivial
  · exact fun i j ne => map_edges (a i) (b j) ne

end W868.MutualBaseLower

#print axioms W868.MutualBaseLower.no_common_triangle_trace
#print axioms W868.MutualBaseLower.injection_of_demands
#print axioms W868.MutualBaseLower.matching_trace_injection
#print axioms W868.MutualBaseLower.probe_free
#print axioms W868.MutualBaseLower.probe_four_colourable
#print axioms W868.MutualBaseLower.probe_not_three_colourable
#print axioms W868.MutualBaseLower.full_base_of_representation
