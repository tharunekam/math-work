module
prelude
public import AnchorShape
public import Init.Data.Nat.Lemmas
public import Init.Data.Fin.Lemmas
@[expose] public section

namespace Erdos132.FiveColourAnchor

/-- The first four anchor edges distinguish four target hues. -/
def Named (s : Frame (Fin 5)) : Prop :=
  digit s s.a = 0 ∧ digit s s.b = 1 ∧ digit s s.c = 2 ∧ digit s s.d = 3

instance (s : Frame (Fin 5)) : Decidable (Named s) := by
  unfold Named
  infer_instance

def encodeHue (s : Frame (Fin 5)) (u : Fin 5) : Fin 5 := Fin.ofNat 5 (digit s u)

/-- Explicit inverse to the relabelling determined by four pairwise different hues. -/
def decodeHue (s : Frame (Fin 5)) (u : Fin 5) : Fin 5 :=
  if encodeHue s 0 = u then 0 else if encodeHue s 1 = u then 1
  else if encodeHue s 2 = u then 2 else if encodeHue s 3 = u then 3 else 4

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem finite_codec : ∀ a b c d u : Fin 5, let s : Frame (Fin 5) := ⟨a,b,c,d⟩
    Named s → decodeHue s (encodeHue s u) = u ∧ encodeHue s (decodeHue s u) = u := by
  decide +kernel

theorem inverse_hues (s : Frame (Fin 5)) (h : Named s) (u : Fin 5) :
    decodeHue s (encodeHue s u) = u ∧ encodeHue s (decodeHue s u) = u := by
  obtain ⟨a,b,c,d⟩ := s
  exact finite_codec a b c d u h

theorem decode_injective (s : Frame (Fin 5)) (h : Named s) {x y : Fin 5}
    (eq : decodeHue s x = decodeHue s y) : x=y := by
  have e := congrArg (encodeHue s) eq
  rw [(inverse_hues s h x).2, (inverse_hues s h y).2] at e
  exact e

def atCorner {V : Type} (v : Frame V) (i : Fin 4) : V :=
  match i.val with
  | 0 => v.a
  | 1 => v.b
  | 2 => v.c
  | _ => v.d

def packFour (c : Frame (Fin 5)) : Nat :=
  ((c.a.val * 5 + c.b.val) * 5 + c.c.val) * 5 + c.d.val

def readFour (code : Nat) (corner : Fin 4) : Fin 5 :=
  Fin.ofNat 5 (code / 5^(3-corner.val))

private theorem finite_four : ∀ a b c d : Fin 5, ∀ i : Fin 4,
    readFour (packFour ⟨a,b,c,d⟩) i = atCorner ⟨a,b,c,d⟩ i := by decide +kernel

theorem read_packFour (v : Frame (Fin 5)) (i : Fin 4) :
    readFour (packFour v) i = atCorner v i := by
  obtain ⟨a,b,c,d⟩ := v
  exact finite_four a b c d i

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.inverse_hues
#print axioms Erdos132.FiveColourAnchor.decode_injective
#print axioms Erdos132.FiveColourAnchor.read_packFour
