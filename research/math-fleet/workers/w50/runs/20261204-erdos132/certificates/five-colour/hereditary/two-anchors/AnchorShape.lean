module
prelude
public import AnchorFrame
@[expose] public section

namespace Erdos132.FiveColourAnchor

def shape {V H : Type} [DecidableEq H] (g : V → V → H) (v : Frame V) : List Nat :=
  let s := palette g v
  [digit s (g v.a v.b), digit s (g v.a v.c), digit s (g v.a v.d),
   digit s (g v.b v.c), digit s (g v.b v.d), digit s (g v.c v.d)]

def admissible (s : List Nat) : Prop := s = [0,1,2,3,2,3] ∨ s = [0,1,2,3,2,4]

instance (s : List Nat) : Decidable (admissible s) := inferInstanceAs
  (Decidable (s = [0,1,2,3,2,3] ∨ s = [0,1,2,3,2,4]))

theorem shape_transport {V W H J : Type} [DecidableEq H] [DecidableEq J]
    (g : V → V → H) (h : W → W → J) (site : V → W) (hue : H → J)
    (hue_inj : ∀ {x y}, hue x = hue y → x = y)
    (edges : ∀ i j, i ≠ j → h (site i) (site j) = hue (g i j))
    (v : Frame V) (distinct : v.Distinct) :
    shape h (v.map site) = shape g v := by
  have step (x y : V) (xy : x ≠ y) :
      digit ((palette g v).map hue) (h (site x) (site y)) = digit (palette g v) (g x y) := by
    rw [edges x y xy, digit_map hue hue_inj]
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct
  unfold shape
  rw [palette_transport g h site hue edges v ⟨ab,ac,ad,bc,bd,cd⟩]
  change [digit _ (h (site v.a) (site v.b)), digit _ (h (site v.a) (site v.c)),
    digit _ (h (site v.a) (site v.d)), digit _ (h (site v.b) (site v.c)),
    digit _ (h (site v.b) (site v.d)), digit _ (h (site v.c) (site v.d))] = _
  rw [step _ _ ab, step _ _ ac, step _ _ ad, step _ _ bc, step _ _ bd, step _ _ cd]

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.shape_transport
