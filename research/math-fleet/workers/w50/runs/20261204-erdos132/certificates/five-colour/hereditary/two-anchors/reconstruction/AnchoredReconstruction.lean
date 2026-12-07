module
prelude
public import FiveHueCodec
public import Init.Data.List.Lemmas
@[expose] public section

namespace Erdos132.FiveColourAnchor

inductive Role (U : Type) where
  | corner (i : Fin 4)
  | outside (i : U)
  deriving DecidableEq

def locate {U V : Type} (v : Frame V) (o : U → V) : Role U → V
  | .corner i => atCorner v i
  | .outside i => o i

def shapeWord (alternate : Bool) : List Nat := [0,1,2,3,2,if alternate then 4 else 3]

def cornerHue (w : List Nat) (i j : Fin 4) : Fin 5 :=
  let a := min i.val j.val
  let b := max i.val j.val
  Fin.ofNat 5 (w.getD (a*(7-a)/2 + (b-a-1)) 0)

def view {U : Type} (alt : Bool) (key : U → Nat) (rim : U → U → Fin 5) :
    Role U → Role U → Fin 5
  | .corner i, .corner j => cornerHue (shapeWord alt) i j
  | .corner i, .outside x => readFour (key x) i
  | .outside x, .corner i => readFour (key x) i
  | .outside x, .outside y => rim x y

theorem named_of_shape {V : Type} (g : V → V → Fin 5) (v : Frame V) (alt : Bool)
    (good : shape g v = shapeWord alt) : Named (palette g v) :=
  ⟨congrArg (fun l : List Nat => l.getD 0 5) good,
   congrArg (fun l : List Nat => l.getD 1 5) good,
   congrArg (fun l : List Nat => l.getD 2 5) good,
   congrArg (fun l : List Nat => l.getD 3 5) good⟩

private theorem corner_symm (w : List Nat) (i j : Fin 4) : cornerHue w i j = cornerHue w j i := by
  simp only [cornerHue,Nat.min_comm i.val j.val,Nat.max_comm i.val j.val]

private theorem four_cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide +kernel

private theorem geometric_corner {V : Type} (g : V → V → Fin 5)
    (symm : ∀ x y, g x y = g y x) (v : Frame V) (i j : Fin 4) (ne : i ≠ j) :
    cornerHue (shape g v) i j = encodeHue (palette g v) (g (atCorner v i) (atCorner v j)) := by
  have back (a b : Fin 4) (forward : cornerHue (shape g v) b a =
      encodeHue (palette g v) (g (atCorner v b) (atCorner v a))) :
      cornerHue (shape g v) a b = encodeHue (palette g v) (g (atCorner v a) (atCorner v b)) := by
    exact (corner_symm _ a b).trans (forward.trans (congrArg _ (symm _ _)))
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rcases four_cases j with rfl|rfl|rfl|rfl
  all_goals first | exact False.elim (ne rfl) | rfl | exact back _ _ rfl

theorem digit_bounded {H : Type} [DecidableEq H] (s : Frame H) (h : H) : digit s h < 5 := by
  unfold digit
  split
  · decide
  split
  · decide
  split
  · decide
  split <;> decide

theorem encode_val (s : Frame (Fin 5)) (h : Fin 5) :
    (encodeHue s h).val = digit s h := Nat.mod_eq_of_lt (digit_bounded s h)

theorem geometric_key {V : Type} (g : V → V → Fin 5) (v : Frame V) (x : V) (i : Fin 4) :
    readFour (signature g v x) i = encodeHue (palette g v) (g x (atCorner v i)) := by
  let s := palette g v
  let c : Frame (Fin 5) :=
    ⟨encodeHue s (g x v.a),encodeHue s (g x v.b),encodeHue s (g x v.c),encodeHue s (g x v.d)⟩
  have eq : packFour c = signature g v x := by
    simp only [packFour,c,encode_val,signature,s]
  rw [← eq, read_packFour]
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rfl

private theorem equal_corner_hues {V : Type} (g : V → V → Fin 5) (v : Frame V) (alt : Bool)
    (ok : shape g v = shapeWord alt) (x y : V) (eq : signature g v x = signature g v y)
    (i : Fin 4) : g x (atCorner v i) = g y (atCorner v i) := by
  let s := palette g v
  have named : Named s := named_of_shape g v alt ok
  have equal := (geometric_key g v x i).symm.trans
    ((congrArg (fun n => readFour n i) eq).trans (geometric_key g v y i))
  exact (inverse_hues s named _).1.symm.trans
    ((congrArg (decodeHue s) equal).trans (inverse_hues s named _).1)

theorem signature_colours {V : Type} (g : V → V → Fin 5) (v : Frame V)
    (ok : admissible (shape g v)) (x y : V) (eq : signature g v x = signature g v y) :
    g x v.a = g y v.a ∧ g x v.b = g y v.b ∧ g x v.c = g y v.c ∧ g x v.d = g y v.d := by
  have corners (i : Fin 4) : g x (atCorner v i) = g y (atCorner v i) := by
    rcases ok with h|h
    · exact equal_corner_hues g v false h x y eq i
    · exact equal_corner_hues g v true h x y eq i
  exact ⟨corners 0,corners 1,corners 2,corners 3⟩

/-- A word's six anchor labels, its four-digit spoke keys, and its outside edges
suffice to identify every normalized edge. -/
theorem view_normalizes {V U : Type} (g : V → V → Fin 5) (symm : ∀ x y, g x y = g y x)
    (v : Frame V) (o : U → V) (alt : Bool) (key : U → Nat) (rim : U → U → Fin 5)
    (anchors : shape g v = shapeWord alt) (spokes : ∀ x, key x = signature g v (o x))
    (outside : ∀ x y, x ≠ y → rim x y = encodeHue (palette g v) (g (o x) (o y)))
    (p q : Role U) (ne : p ≠ q) :
    view alt key rim p q = encodeHue (palette g v) (g (locate v o p) (locate v o q)) := by
  cases p with
  | corner i =>
    cases q with
    | corner j =>
      change cornerHue (shapeWord alt) i j = _
      rw [← anchors]
      exact geometric_corner g symm v i j (fun e => ne (congrArg Role.corner e))
    | outside j =>
      change readFour (key j) i = encodeHue (palette g v) (g (atCorner v i) (o j))
      exact (congrArg (fun t => readFour t i) (spokes j)).trans
        ((geometric_key g v (o j) i).trans (congrArg _ (symm _ _)))
  | outside i =>
    cases q with
    | corner j =>
      change readFour (key i) j = _
      exact (congrArg (fun t => readFour t j) (spokes i)).trans (geometric_key g v (o i) j)
    | outside j => exact outside i j (fun e => ne (congrArg Role.outside e))

structure Relabelling {X Y : Type} (source : X → X → Fin 5) (target : Y → Y → Fin 5) where
  site : X → Y
  hue : Fin 5 → Fin 5
  site_inj : ∀ {i j}, site i = site j → i = j
  hue_inj : ∀ {i j}, hue i = hue j → i = j
  edges : ∀ i j, i ≠ j → target (site i) (site j) = hue (source i j)

/-- Lift a finite chart's checked site and hue witness to the original physical table.
The resulting colour map explicitly inverts the anchor normalization. -/
def reconstruct {X V U : Type} (model : X → X → Fin 5) (g : V → V → Fin 5)
    (symm : ∀ x y, g x y = g y x) (v : Frame V) (o : U → V)
    (loc_inj : ∀ {a b}, locate v o a = locate v o b → a=b) (alt : Bool)
    (key : U → Nat) (rim : U → U → Fin 5) (anchors : shape g v = shapeWord alt)
    (spokes : ∀ x, key x = signature g v (o x))
    (outer : ∀ x y, x ≠ y → rim x y = encodeHue (palette g v) (g (o x) (o y)))
    (repr : Relabelling model (view alt key rim)) : Relabelling model g where
  site i := locate v o (repr.site i)
  hue x := decodeHue (palette g v) (repr.hue x)
  site_inj h := repr.site_inj (loc_inj h)
  hue_inj h := repr.hue_inj (decode_injective _ (named_of_shape g v alt anchors) h)
  edges := by
    intro i j hij
    have neq : repr.site i ≠ repr.site j := fun e => hij (repr.site_inj e)
    have norm := view_normalizes g symm v o alt key rim anchors spokes outer _ _ neq
    have inverse := (inverse_hues (palette g v) (named_of_shape g v alt anchors)
      (g (locate v o (repr.site i)) (locate v o (repr.site j)))).1
    exact inverse.symm.trans (congrArg (decodeHue (palette g v)) (norm.symm.trans (repr.edges i j hij)))

end Erdos132.FiveColourAnchor
#print axioms Erdos132.FiveColourAnchor.signature_colours
#print axioms Erdos132.FiveColourAnchor.view_normalizes
#print axioms Erdos132.FiveColourAnchor.reconstruct
