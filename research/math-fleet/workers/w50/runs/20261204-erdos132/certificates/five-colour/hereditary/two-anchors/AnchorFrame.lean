module
prelude
public import Init.Data.Nat.Basic
public import Init.Data.List.Lemmas
@[expose] public section

namespace Erdos132.FiveColourAnchor

structure Frame (V : Type) where
  a : V
  b : V
  c : V
  d : V

def Frame.map {X Y : Type} (f : X → Y) (v : Frame X) : Frame Y :=
  ⟨f v.a, f v.b, f v.c, f v.d⟩

def Frame.Distinct {V : Type} (v : Frame V) : Prop :=
  v.a ≠ v.b ∧ v.a ≠ v.c ∧ v.a ≠ v.d ∧ v.b ≠ v.c ∧ v.b ≠ v.d ∧ v.c ≠ v.d

def Frame.Avoids {V : Type} (v : Frame V) (x : V) : Prop :=
  x ≠ v.a ∧ x ≠ v.b ∧ x ≠ v.c ∧ x ≠ v.d

/-- The first four labelled anchor edges fix the names of four hues. -/
def palette {V H : Type} (colour : V → V → H) (v : Frame V) : Frame H :=
  ⟨colour v.a v.b, colour v.a v.c, colour v.a v.d, colour v.b v.c⟩

def digit {H : Type} [DecidableEq H] (s : Frame H) (x : H) : Nat :=
  if x = s.a then 0 else if x = s.b then 1 else if x = s.c then 2 else if x = s.d then 3 else 4

theorem digit_map {H J : Type} [DecidableEq H] [DecidableEq J] (f : H → J)
    (hf : ∀ {x y}, f x = f y → x = y) (s : Frame H) (x : H) :
    digit (s.map f) (f x) = digit s x := by
  have eq (x y : H) : f x = f y ↔ x = y := ⟨hf, congrArg f⟩
  simp only [digit, Frame.map, eq]

/-- The four edge hues give an integer in [0,625), with the first anchor the most significant. -/
def signature {H V : Type} [DecidableEq H] (colour : V → V → H) (v : Frame V) (x : V) : Nat :=
  let s := palette colour v
  ((digit s (colour x v.a) * 5 + digit s (colour x v.b)) * 5 +
    digit s (colour x v.c)) * 5 + digit s (colour x v.d)

theorem palette_transport {V W H J : Type} (g : V → V → H) (h : W → W → J)
    (site : V → W) (hue : H → J)
    (edges : ∀ i j, i ≠ j → h (site i) (site j) = hue (g i j))
    (v : Frame V) (distinct : v.Distinct) :
    palette h (v.map site) = (palette g v).map hue := by
  obtain ⟨ab,ac,ad,bc,_,_⟩ := distinct
  unfold palette Frame.map
  rw [edges _ _ ab, edges _ _ ac, edges _ _ ad, edges _ _ bc]

theorem signature_transport {V W H J : Type} [DecidableEq H] [DecidableEq J]
    (g : V → V → H) (h : W → W → J) (site : V → W) (hue : H → J)
    (hue_inj : ∀ {x y}, hue x = hue y → x = y)
    (edges : ∀ i j, i ≠ j → h (site i) (site j) = hue (g i j))
    (v : Frame V) (distinct : v.Distinct) (x : V) (outside : v.Avoids x) :
    signature h (v.map site) (site x) = signature g v x := by
  obtain ⟨xa,xb,xc,xd⟩ := outside
  have step (z : V) (xz : x ≠ z) :
      digit ((palette g v).map hue) (h (site x) (site z)) = digit (palette g v) (g x z) := by
    rw [edges x z xz, digit_map hue hue_inj]
  unfold signature
  rw [palette_transport g h site hue edges v distinct]
  change ((digit ((palette g v).map hue) (h (site x) (site v.a)) * 5 +
    digit ((palette g v).map hue) (h (site x) (site v.b))) * 5 +
    digit ((palette g v).map hue) (h (site x) (site v.c))) * 5 +
    digit ((palette g v).map hue) (h (site x) (site v.d)) = _
  rw [step _ xa, step _ xb, step _ xc, step _ xd]

end Erdos132.FiveColourAnchor

#print axioms Erdos132.FiveColourAnchor.digit_map
#print axioms Erdos132.FiveColourAnchor.palette_transport
#print axioms Erdos132.FiveColourAnchor.signature_transport
