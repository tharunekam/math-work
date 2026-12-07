import AnchoredReconstruction
import AnchorStrictOrder
import AnchoredDeck

namespace Erdos132.FiveColourAnchor

def Increasing {m : Nat} {X : Type} (g : X → X → Fin 5) (v : Frame X) (o : Fin m → X) : Prop :=
  ∀ i j, i.val < j.val → signature g v (o i) < signature g v (o j)

structure Describes {m : Nat} {X : Type} (w : Nat) (g : X → X → Fin 5)
    (v : Frame X) (o : Fin m → X) : Prop where
  keys : ∀ i, Erdos132.AnchoredDeck.signature w i.val = signature g v (o i)
  rims : ∀ i j, i.val<j.val → Erdos132.AnchoredDeck.edge w i.val j.val =
    digit (palette g v) (g (o i) (o j))

/-- Every perfect identification of off-diagonal labelled edges preserves an entire
packed anchor card, including the normalized exterior-to-exterior hues. -/
theorem describes_map {m : Nat} {X Y : Type} {s : X → X → Fin 5} {t : Y → Y → Fin 5}
    (e : Relabelling s t) (v : Frame X) (distinct : v.Distinct) (o : Fin m → X)
    (outside : ∀ i, v.Avoids (o i)) (inc : Increasing s v o)
    (w : Nat) (data : Describes w s v o) :
    Describes w t (v.map e.site) (fun i => e.site (o i)) := by
  constructor
  · intro i
    exact (data.keys i).trans
      (signature_transport s t e.site e.hue e.hue_inj e.edges v distinct _ (outside i)).symm
  · intro i j ij
    have ne : o i ≠ o j := by
      intro eq
      have less := inc i j ij
      rw [eq] at less
      exact Nat.lt_irrefl _ less
    rw [palette_transport s t e.site e.hue e.edges v distinct, e.edges _ _ ne,
      digit_map e.hue e.hue_inj]
    exact data.rims i j ij

/-- The stored ordered card agrees with *any* physical enumeration of the same
exterior vertices sorted by their four anchor distances. -/
theorem describes_sorted {m : Nat} {X Y : Type} {s : X → X → Fin 5} {t : Y → Y → Fin 5}
    (e : Relabelling s t) (v : Frame X) (distinct : v.Distinct) (o : Fin m → X)
    (outside : ∀ i, v.Avoids (o i)) (incS : Increasing s v o)
    (q : Fin m → Y) (incT : Increasing t (v.map e.site) q)
    (cover : ∀ i, ∃ j, q i = e.site (o j)) (w : Nat) (data : Describes w s v o) :
    Describes w t (v.map e.site) q := by
  let image := fun i => e.site (o i)
  have transfer (i : Fin m) : signature t (v.map e.site) (image i) = signature s v (o i) :=
    signature_transport s t e.site e.hue e.hue_inj e.edges v distinct _ (outside i)
  have incI : Increasing t (v.map e.site) image := by
    intro i j ij
    rw [transfer i,transfer j]
    exact incS i j ij
  have same := Erdos132.AnchorStrictOrder.matching (signature t (v.map e.site)) q image incT incI cover
  have eq : q=image := funext same
  rw [eq]
  exact describes_map e v distinct o outside incS w data

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.describes_map
#print axioms Erdos132.FiveColourAnchor.describes_sorted
