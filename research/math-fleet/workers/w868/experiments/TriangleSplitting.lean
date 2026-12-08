import Mathlib
import W868Draft.TracePrecolouring

/-! The backward-neighbourhood colouring argument appears in the proof of Theorem 4 of
Komjáth and Shelah, *Forcing constructions for uncountably chromatic graphs* (1988).
Here each triangle may use either its earlier or its later endpoint. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace W868.TriangleSplitting
open SimpleGraph W868.TracePrecolouring

variable {I : Type*} [LinearOrder I]

private def orderedGraph (p : I → I → Prop) : SimpleGraph I where
  Adj x y := (x < y ∧ p x y) ∨ (y < x ∧ p y x)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.1.false) (fun e => e.1.false)⟩

/-- The two graphs at v have all indices as vertices; unused indices are isolated. -/
def leftLink (G : SimpleGraph I) (d : I → I → I → Bool) (v : I) : SimpleGraph I :=
  orderedGraph (fun x y => v < x ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ d v x y = true)

def rightLink (G : SimpleGraph I) (d : I → I → I → Bool) (v : I) : SimpleGraph I :=
  orderedGraph (fun x y => y < v ∧ G.Adj x y ∧ G.Adj x v ∧ G.Adj y v ∧ d x y v = false)

/-- A countable triangle-free edge cover is equivalent to partitioning the triangles
into just two classes with countably colourable links at their designated endpoints.
The equivalence holds for every linear order, with no restriction on the graph. -/
theorem covered_iff_binary_links (G : SimpleGraph I) :
    Covered G ↔ ∃ d : I → I → I → Bool, ∀ v,
      Nonempty ((leftLink G d v).Coloring ℕ) ∧
      Nonempty ((rightLink G d v).Coloring ℕ) := by
  constructor
  · rintro ⟨c,safe⟩
    let d (x y z : I) := decide (c x y ≠ c x z)
    refine ⟨d,fun v => ⟨?_,?_⟩⟩
    · have left {x y : I} (e : x < y ∧ v < x ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ d v x y = true) :
          c v x ≠ c v y := of_decide_eq_true e.2.2.2.2.2
      exact ⟨⟨c v,fun e => e.elim left (fun q => Ne.symm (left q))⟩⟩
    · have right {x y : I} (e : x < y ∧ y < v ∧ G.Adj x y ∧ G.Adj x v ∧ G.Adj y v ∧ d x y v = false) :
          c x v ≠ c y v := by
        obtain ⟨_,_,xy,xv,yv,mark⟩ := e
        have same : c x y = c x v := by simpa [d] using mark
        exact fun collide => safe.noTri x y v (c x v) xy xv yv same rfl collide.symm
      exact ⟨⟨fun x => c x v,fun e => e.elim right (fun q => Ne.symm (right q))⟩⟩
  · rintro ⟨d,localColour⟩
    choose l r using localColour
    let L (v : I) := (l v).some
    let R (v : I) := (r v).some
    let code (x y : I) := Encodable.encode ((L x) y,(R y) x)
    let col (x y : I) := if x < y then code x y else if y < x then code y x else 0
    have sym (x y : I) : col x y = col y x := by
      rcases lt_trichotomy x y with h|h|h
      · simp [col,h,h.not_gt]
      · subst y
        rfl
      · simp [col,h,h.not_gt]
    refine ⟨col,sym,?_⟩
    intro x y z k xy xz yz p q s
    have inc {a b c : I} (ab : a < b) (bc : b < c) (e : G.Adj a b) (f : G.Adj a c)
        (g : G.Adj b c) (p : col a b = k) (q : col a c = k) (s : col b c = k) : False := by
      have cab {i j : I} (lt : i < j) : col i j = code i j := by simp [col,lt]
      cases mark : d a b c with
      | true =>
        have edge : (leftLink G d a).Adj b c := Or.inl ⟨bc,ab,e,f,g,mark⟩
        have eq : ((L a) b,(R b) a) = ((L a) c,(R c) a) :=
          Encodable.encode_injective (((cab ab).symm.trans p).trans (((cab (ab.trans bc)).symm.trans q).symm))
        exact (L a).map_rel' edge (congrArg Prod.fst eq)
      | false =>
        have edge : (rightLink G d c).Adj a b := Or.inl ⟨ab,bc,e,f,g,mark⟩
        have eq : ((L a) c,(R c) a) = ((L b) c,(R c) b) :=
          Encodable.encode_injective (((cab (ab.trans bc)).symm.trans q).trans (((cab bc).symm.trans s).symm))
        exact (R c).map_rel' edge (congrArg Prod.snd eq)
    have p' := (sym y x).trans p
    have q' := (sym z x).trans q
    have s' := (sym z y).trans s
    rcases lt_or_gt_of_ne xy.ne with a|a <;> rcases lt_or_gt_of_ne xz.ne with b|b <;>
      rcases lt_or_gt_of_ne yz.ne with c|c <;> first
      | exact inc a c xy xz yz p q s
      | exact inc b c xz xy yz.symm q p s'
      | exact inc a b xy.symm yz xz p' s q
      | exact inc c b yz xy.symm xz.symm s p' q'
      | exact inc b a xz.symm yz.symm xy q' s' p
      | exact inc c a yz.symm xz.symm xy.symm s' q' p'

/-- Simultaneous agreement of two arbitrary countable tests at the left and
right endpoints, restricted to genuine increasing triangles of G. -/
def agreement (G : SimpleGraph I) (p q : I → I → ℕ) : Set (I × I × I) :=
  {t | t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧
    G.Adj t.2.1 t.2.2 ∧ p t.1 t.2.1 = p t.1 t.2.2 ∧ q t.2.2 t.1 = q t.2.2 t.2.1}

private theorem blocked_test (G : SimpleGraph I) (p q : I → I → ℕ)
    (none : ¬ (agreement G p q).Nonempty) : Covered G := by
  apply (covered_iff_binary_links G).2
  let d (x y z : I) := decide (p x y ≠ p x z)
  refine ⟨d,fun v => ⟨?_,?_⟩⟩
  · have left {x y : I} (e : x < y ∧ v < x ∧ G.Adj v x ∧ G.Adj v y ∧ G.Adj x y ∧ d v x y = true) :
        p v x ≠ p v y := of_decide_eq_true e.2.2.2.2.2
    exact ⟨⟨p v,fun e => e.elim left (fun a => Ne.symm (left a))⟩⟩
  · have right {x y : I} (e : x < y ∧ y < v ∧ G.Adj x y ∧ G.Adj x v ∧ G.Adj y v ∧ d x y v = false) :
        q v x ≠ q v y := by
      obtain ⟨lt₁,lt₂,xy,xv,yv,mark⟩ := e
      have equal : p x y = p x v := by simpa [d] using mark
      exact fun h => none ⟨(x,y,v),lt₁,lt₂,xy,xv,yv,equal,h⟩
    exact ⟨⟨q v,fun e => e.elim right (fun a => Ne.symm (right a))⟩⟩

private def tests (G : SimpleGraph I) : FilterBasis (I × I × I) where
  sets := {s | ∃ p q, s = agreement G p q}
  nonempty := ⟨_,fun _ _ => 0,fun _ _ => 0,rfl⟩
  inter_sets := by
    rintro _ _ ⟨p,q,rfl⟩ ⟨p',q',rfl⟩
    let merge (f g : I → I → ℕ) (x y : I) := Encodable.encode (f x y,g x y)
    refine ⟨_,⟨merge p p',merge q q',rfl⟩,?_⟩
    rintro ⟨x,y,z⟩ ⟨xy,yz,e,f,g,left,right⟩
    have l : (p x y,p' x y) = (p x z,p' x z) := Encodable.encode_injective left
    have r : (q z x,q' z x) = (q z y,q' z y) := Encodable.encode_injective right
    exact ⟨⟨xy,yz,e,f,g,congrArg Prod.fst l,congrArg Prod.fst r⟩,
      ⟨xy,yz,e,f,g,congrArg Prod.snd l,congrArg Prod.snd r⟩⟩

/-- One ordinary ultrafilter on actual triangles witnesses all countable
endpoint tests simultaneously. No completeness beyond finite intersections is assumed. -/
theorem noncover_iff_one_ultrafilter (G : SimpleGraph I) :
    ¬ Covered G ↔ ∃ U : Ultrafilter (I × I × I),
      ∀ p q : I → I → ℕ, agreement G p q ∈ U := by
  classical
  constructor
  · intro bad
    have proper : (tests G).filter.NeBot := (tests G).hasBasis.neBot_iff.mpr (by
      rintro _ ⟨p,q,rfl⟩
      by_contra no
      exact bad (blocked_test G p q no))
    let : (tests G).filter.NeBot := proper
    refine ⟨Ultrafilter.of (tests G).filter,fun p q => Ultrafilter.of_le _ ?_⟩
    exact (tests G).mem_filter_iff.mpr ⟨_,⟨p,q,rfl⟩,Set.Subset.rfl⟩
  · rintro ⟨U,all⟩ ⟨c,safe⟩
    have member := all c (fun z x => c x z)
    obtain ⟨⟨x,y,z⟩,_,_,xy,xz,yz,left,right⟩ := Filter.nonempty_of_mem member
    exact safe.noTri x y z (c x z) xy xz yz left rfl right.symm

end W868.TriangleSplitting

#print axioms W868.TriangleSplitting.covered_iff_binary_links

#print axioms W868.TriangleSplitting.noncover_iff_one_ultrafilter
